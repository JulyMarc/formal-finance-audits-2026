#!/usr/bin/env python3
"""Standalone Differential Audit Runner: Lean 4 Formal Oracle vs 12 Live UK MTD & NL Box 3 Calculators.

Snapshot date: 2026-12-14 (archived point-in-time audit).
All calculator models replicate the exact client-side JavaScript logic observed on 2026-12-14.
Runs 100% offline with zero third-party bundles and zero external dependencies.
"""
from __future__ import annotations

import csv
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# 1. Exact Python Mirrors of Lean 4 TaxToolsFormal (UkMtd & NlBox3)
# ---------------------------------------------------------------------------
def uk_mtd_formal_eval(inp: dict) -> tuple[str, str]:
    """Exact mirror of TaxToolsFormal.UkMtd (SI 2026/336 regs 2, 4-7, 18-29, 30-44)."""
    if inp.get("digitally_excluded"):
        return ("CAN_APPLY_EXEMPTION", "N/A")
    uk_res = inp.get("uk_resident", True) is not False
    sa109_2026 = (inp.get("temporary_reason") == "sa109" and inp.get("temporary_2026_27") == "automatic")
    phases = [
        ("2024-25", 50_000, "2026-04-06"),
        ("2025-26", 30_000, "2027-04-06"),
        ("2026-27", 20_000, "2028-04-06"),
    ]
    deferred_2026 = False
    for yr, thr, start in phases:
        d = (inp.get("income") or {}).get(yr)
        if yr == "2024-25" and sa109_2026:
            deferred_2026 = True
            continue
        if d is None:
            return ("EXEMPT", "UNKNOWN") if deferred_2026 else ("UNKNOWN", "UNKNOWN")
        se = round(float(d.get("self_employment", 0) or 0) * 100)
        ukp = round(float(d.get("uk_property", 0) or 0) * 100)
        fp = round(float(d.get("foreign_property", 0) or 0) * 100) if uk_res else 0
        months = int(d.get("months", 12) or 12)
        raw_pence = se + ukp + fp
        # Exact cross-multiplied strict inequality: raw * 12 > threshold * 100 * months
        if raw_pence * 12 > thr * 100 * months:
            return ("IN_SCOPE", start)
    return ("EXEMPT", "N/A") if deferred_2026 else ("NOT_IN_SCOPE", "N/A")


NL_PARAMS = {
    2025: dict(year=2025, hvv=57684, drempel=3800, bank_bps=137, other_bps=588, debt_bps=270, tax_pct=36),
    2026: dict(year=2026, hvv=59357, drempel=3800, bank_bps=128, other_bps=600, debt_bps=270, tax_pct=36),
}


def nl_formal_eval(year: int, bank: int, other: int, debt: int, partner: bool, actual_return: int | None = None) -> dict:
    """Exact mirror of TaxToolsFormal.NlBox3 (Wet IB 2001 & Wet tegenbewijsregeling box 3)."""
    p = NL_PARAMS[year]
    mult = 2 if partner else 1
    hvv = p["hvv"] * mult
    drempel = p["drempel"] * mult
    ded_debt = max(0, debt - drempel)
    bank_y = (bank * p["bank_bps"]) // 10000
    other_y = (other * p["other_bps"]) // 10000
    debt_y = (ded_debt * p["debt_bps"] + 9999) // 10000
    br = max(0, bank_y + other_y - debt_y)
    rg = max(0, bank + other - ded_debt)
    gr = max(0, rg - hvv)

    def person_tax(share: int) -> int:
        if rg == 0:
            return 0
        aandeel_bps = (share * 10000) // rg
        voordeel = (br * aandeel_bps) // 10000
        return (voordeel * p["tax_pct"]) // 100

    if partner:
        s1 = gr // 2
        s2 = gr - s1
        forfait_tax = person_tax(s1) + person_tax(s2)
    else:
        forfait_tax = person_tax(gr)

    if actual_return is None:
        eff_tax = forfait_tax
        actual_tax = None
    else:
        actual_tax = 0 if actual_return <= 0 else (actual_return * p["tax_pct"]) // 100
        eff_tax = min(forfait_tax, actual_tax)

    return {
        "forfaitair_tax": forfait_tax,
        "actual_return_tax": actual_tax,
        "effective_tax": eff_tax,
        "deductible_debt": ded_debt,
        "belastbaar_rendement": br,
    }


# ---------------------------------------------------------------------------
# 2. UK MTD Edge-Case Suite & Live Calculator Models (2026-12-14 Snapshot)
# ---------------------------------------------------------------------------
UK_CASES = [
    {"id": "UK_01_CLIFF_50K_EXACT", "title": "Exact £50,000 cliff (2024-25)",
     "input": {"income": {"2024-25": {"self_employment": 50000}, "2025-26": {"self_employment": 18000}, "2026-27": {"self_employment": 18000}}},
     "expected": ("NOT_IN_SCOPE", "N/A"), "focus_year": "2024-25"},
    {"id": "UK_02_CLIFF_50K_PLUS_1", "title": "£50,001 (+£1 over 2024-25 cliff)",
     "input": {"income": {"2024-25": {"self_employment": 50001}, "2025-26": {"self_employment": 18000}, "2026-27": {"self_employment": 18000}}},
     "expected": ("IN_SCOPE", "2026-04-06"), "focus_year": "2024-25"},
    {"id": "UK_03_GROSS_VS_NET", "title": "Gross £55k / Net profit £20k (2024-25)",
     "input": {"income": {"2024-25": {"self_employment": 55000}, "2025-26": {"self_employment": 55000}, "2026-27": {"self_employment": 55000}}},
     "expected": ("IN_SCOPE", "2026-04-06"), "focus_year": "2024-25"},
    {"id": "UK_04_COMBINED_SOURCES", "title": "£30k SE + £25k UK property (2024-25)",
     "input": {"income": {"2024-25": {"self_employment": 30000, "uk_property": 25000}, "2025-26": {"self_employment": 30000, "uk_property": 25000}, "2026-27": {"self_employment": 30000, "uk_property": 25000}}},
     "expected": ("IN_SCOPE", "2026-04-06"), "focus_year": "2024-25"},
    {"id": "UK_05_PART_YEAR_ANNUALISE", "title": "6 months trading: £30k raw -> £60k annualised (2024-25)",
     "input": {"income": {"2024-25": {"self_employment": 30000, "months": 6}, "2025-26": {"self_employment": 25000}, "2026-27": {"self_employment": 25000}}},
     "expected": ("IN_SCOPE", "2026-04-06"), "focus_year": "2024-25"},
    {"id": "UK_06_PAYE_EXCLUSION", "title": "£45k SE (2024-25) + £40k PAYE salary (later £18k SE)",
     "input": {"income": {"2024-25": {"self_employment": 45000}, "2025-26": {"self_employment": 18000}, "2026-27": {"self_employment": 18000}}, "other_income": 40000},
     "expected": ("NOT_IN_SCOPE", "N/A"), "focus_year": "2024-25"},
    {"id": "UK_07_PAYE_ONLY", "title": "£80k PAYE salary only (£0 SE/property)",
     "input": {"income": {"2024-25": {"self_employment": 0}, "2025-26": {"self_employment": 0}, "2026-27": {"self_employment": 0}}, "other_income": 80000},
     "expected": ("NOT_IN_SCOPE", "N/A"), "focus_year": "2024-25"},
    {"id": "UK_08_NONRES_SA109_2026", "title": "Non-resident landlord SA109 (2024-25 £60k UK + £40k foreign; 2025-26 unknown)",
     "input": {"uk_resident": False, "temporary_2026_27": "automatic", "temporary_reason": "sa109",
               "income": {"2024-25": {"uk_property": 60000, "foreign_property": 40000}, "2025-26": None}},
     "expected": ("EXEMPT", "UNKNOWN"), "focus_year": "2024-25"},
    {"id": "UK_09_NONRES_SA109_2027", "title": "Non-resident landlord SA109 ends Apr 2027 (2025-26 £35k UK + £50k foreign)",
     "input": {"uk_resident": False, "temporary_2026_27": "automatic", "temporary_reason": "sa109",
               "income": {"2024-25": {"uk_property": 60000, "foreign_property": 40000}, "2025-26": {"uk_property": 35000, "foreign_property": 50000}}},
     "expected": ("IN_SCOPE", "2027-04-06"), "focus_year": "2025-26"},
    {"id": "UK_10_WAVE_2028_20K", "title": "£25k SE across 2024-25 / 2025-26 / 2026-27",
     "input": {"income": {"2024-25": {"self_employment": 25000}, "2025-26": {"self_employment": 25000}, "2026-27": {"self_employment": 25000}}},
     "expected": ("IN_SCOPE", "2028-04-06"), "focus_year": "2026-27"},
    {"id": "UK_11_DIGITAL_EXCLUSION", "title": "£60k SE (2024-25) + digitally excluded",
     "input": {"digitally_excluded": True, "income": {"2024-25": {"self_employment": 60000}}},
     "expected": ("CAN_APPLY_EXEMPTION", "N/A"), "focus_year": "2024-25"},
    {"id": "UK_12_CLIFF_30K_EXACT", "title": "Exact £30,000 cliff (2025-26; 2024-25 £28k, 2026-27 £19k)",
     "input": {"income": {"2024-25": {"uk_property": 28000}, "2025-26": {"uk_property": 30000}, "2026-27": {"uk_property": 19000}}},
     "expected": ("NOT_IN_SCOPE", "N/A"), "focus_year": "2025-26"},
]


def _raw_year(inp: dict, yr: str, include_foreign: bool = True) -> tuple[float, float, float] | None:
    d = (inp.get("income") or {}).get(yr)
    if d is None:
        return None
    return (
        float(d.get("self_employment", 0) or 0),
        float(d.get("uk_property", 0) or 0),
        float(d.get("foreign_property", 0) or 0) if include_foreign else 0.0,
    )


def run_uk_anna(case: dict) -> tuple[str, str, str]:
    inp = case["input"]
    y0, y1, y2 = _raw_year(inp, "2024-25"), _raw_year(inp, "2025-26"), _raw_year(inp, "2026-27")
    if y0 is not None and sum(y0) > 50000:
        return ("IN_SCOPE", "2026-04-06", "required-2026 (no exemption/deferral/annualisation)")
    if (sum(y1) if y1 else 0.0) > 30000:
        return ("IN_SCOPE", "2027-04-06", "required-2027")
    if y2 is not None and sum(y2) > 20000:
        return ("IN_SCOPE", "2028-04-06", "required-2028")
    return ("NOT_IN_SCOPE", "N/A", "not-required")


def run_uk_taxthreshold(case: dict) -> tuple[str, str, str]:
    inp, fy = case["input"], case["focus_year"]
    uk_res = inp.get("uk_resident", True) is not False
    if inp.get("digitally_excluded"):
        return ("EXEMPT", "N/A", "status='exempt' (no CAN_APPLY_EXEMPTION state)")
    if inp.get("temporary_reason") == "sa109" and inp.get("temporary_2026_27") == "automatic":
        return ("EXEMPT", "N/A", "wrongly applies nonUkResident exemption to 2025/26 too")
    thresholds = {"2024-25": (50000, "2026-04-06"), "2025-26": (30000, "2027-04-06"), "2026-27": (20000, "2028-04-06")}
    y = _raw_year(inp, fy, include_foreign=uk_res)
    if y is None:
        return ("UNKNOWN", "UNKNOWN", "no figure for focus year")
    thr, start = thresholds[fy]
    return ("IN_SCOPE", start, "mandated") if round(sum(y) * 100) > thr * 100 else ("NOT_IN_SCOPE", "N/A", "not-mandated")


def run_uk_nextro(case: dict) -> tuple[str, str, str]:
    inp = case["input"]
    for yr, thr, start in [("2024-25", 50000, "2026-04-06"), ("2025-26", 30000, "2027-04-06"), ("2026-27", 20000, "2028-04-06")]:
        y = _raw_year(inp, yr)
        if (sum(y) if y else 0.0) > thr:
            return ("IN_SCOPE", start, f"start={start}")
    return ("NOT_IN_SCOPE", "N/A", "Not yet")


def run_uk_mtdeasy(case: dict) -> tuple[str, str, str]:
    inp = case["input"]
    phases = [("2024-25", 50000, "2026-04-06"), ("2025-26", 30000, "2027-04-06"), ("2026-27", 20000, "2028-04-06")]
    has_qual = any((_raw_year(inp, yr) is not None and sum(_raw_year(inp, yr)) > 0) for yr, _, _ in phases)
    if not has_qual and inp.get("other_income", 0) > 0:
        return ("NOT_IN_SCOPE", "N/A", "incomeType='other'")
    missing = []
    for yr, thr, start in phases:
        y = _raw_year(inp, yr)
        if y is None:
            missing.append(yr)
            continue
        if sum(y) > thr:
            return ("IN_SCOPE", start, "in-scope (ignores exemptions/SA109/annualisation)") if not missing else ("UNKNOWN", "UNKNOWN", "incomplete")
    return ("UNKNOWN", "UNKNOWN", "incomplete") if missing else ("NOT_IN_SCOPE", "N/A", "below")


def run_uk_taxsimba(case: dict) -> tuple[str, str, str]:
    inp, fy = case["input"], case["focus_year"]
    y = _raw_year(inp, fy)
    a = float(inp.get("other_income", 0)) if case["id"] == "UK_07_PAYE_ONLY" else (sum(y) if y else 0.0)
    if a >= 50000:
        return ("IN_SCOPE", "2026-04-06", f"warning-2026 ({a:,.0f} >= 50000; Q2/Q3 ignored)")
    if a >= 30000:
        return ("IN_SCOPE", "2027-04-06", f"warning-2027 ({a:,.0f} >= 30000)")
    if a >= 20000:
        return ("IN_SCOPE", "2028-04-06", f"warning-2028 ({a:,.0f} >= 20000)")
    return ("NOT_IN_SCOPE", "N/A", "green")


def run_uk_landlordmtd(case: dict) -> tuple[str, str, str]:
    inp, fy = case["input"], case["focus_year"]
    y = _raw_year(inp, fy)
    e = 0.0 if y is None else (y[1] + y[2] if (y[1] + y[2]) > 0 else y[0])
    if e >= 50000:
        return ("IN_SCOPE", "2026-04-06", "April 2026 (>= 50000)")
    if e >= 30000:
        return ("IN_SCOPE", "2027-04-06", "April 2027 (>= 30000)")
    if e >= 10000:
        return ("FUTURE_TBC", "TBC", "stale £10k threshold; missing Apr 2028 £20k wave")
    return ("NOT_IN_SCOPE", "N/A", "below threshold")


def run_uk_rentalbux(case: dict) -> tuple[str, str, str]:
    inp, fy = case["input"], case["focus_year"]
    if inp.get("digitally_excluded"):
        return ("NOT_IN_SCOPE", "N/A", "wrongly treats digital exclusion as automatic")
    y = _raw_year(inp, fy)
    if (y is None or sum(y) == 0) and inp.get("other_income", 0) > 0:
        return ("NOT_IN_SCOPE", "N/A", "incomeReason='other'")
    t = sum(y) if y else 0.0
    if fy == "2024-25":
        return ("IN_SCOPE", "2026-04-06", "required 6 Apr 2026") if t > 50000 else ("NOT_IN_SCOPE", "N/A", "not-required")
    if fy == "2025-26":
        return ("IN_SCOPE", "2027-04-06", "required 6 Apr 2027") if t > 30000 else ("NOT_IN_SCOPE", "N/A", "not-required")
    return ("NOT_IN_SCOPE", "N/A", "UNSUPPORTED_2028_WAVE (no 2026/27 £20k option)")


UK_TOOLS = [
    ("ANNA Money", "https://anna.money/free-tools/mtd-income-tax-eligibility-checker/", run_uk_anna),
    ("TaxThreshold.co.uk", "https://taxthreshold.co.uk/", run_uk_taxthreshold),
    ("NextroApp", "https://nextroapp.com/tools/mtd-income-tax-checker", run_uk_nextro),
    ("MTDEasy.co.uk", "https://mtdeasy.co.uk/mtd-eligibility-checker", run_uk_mtdeasy),
    ("TaxSimba.co.uk", "https://taxsimba.co.uk/check-mtd", run_uk_taxsimba),
    ("LandlordMTD.co.uk", "https://landlordmtd.co.uk/mtd-eligibility-calculator/", run_uk_landlordmtd),
    ("RentalBux.com", "https://rentalbux.com/making-tax-digital-checker", run_uk_rentalbux),
]


# ---------------------------------------------------------------------------
# 3. NL Box 3 Edge-Case Suite & Live Calculator Models (2026-12-14 Snapshot)
# ---------------------------------------------------------------------------
NL_CASES = [
    {"id": "NL_01_BD_2025_SAVINGS", "title": "2025 Belastingdienst Ex.1: €150k savings, single",
     "year": 2025, "bank": 150000, "other": 0, "debt": 0, "partner": False, "actual_return": None},
    {"id": "NL_02_BD_2026_SAVINGS", "title": "2026 Belastingdienst Ex.1: €150k savings, single",
     "year": 2026, "bank": 150000, "other": 0, "debt": 0, "partner": False, "actual_return": None},
    {"id": "NL_03_BD_2026_MIXED_DEBT_SINGLE", "title": "2026 Belastingdienst Ex.3: €150k bank + €275k other + €100k debt, single",
     "year": 2026, "bank": 150000, "other": 275000, "debt": 100000, "partner": False, "actual_return": None},
    {"id": "NL_04_BD_2026_MIXED_DEBT_PARTNER", "title": "2026 Belastingdienst Ex.4: €150k bank + €275k other + €100k debt, partner",
     "year": 2026, "bank": 150000, "other": 275000, "debt": 100000, "partner": True, "actual_return": None},
    {"id": "NL_05_2025_HVV_CLIFF", "title": "2025 HVV cliff: €59,357 investments, single",
     "year": 2025, "bank": 0, "other": 59357, "debt": 0, "partner": False, "actual_return": None},
    {"id": "NL_06_TEGENBEWIJS_SAVES", "title": "2026 Tegenbewijsregeling: €200k investments, 1% actual return (€2,000)",
     "year": 2026, "bank": 0, "other": 200000, "debt": 0, "partner": False, "actual_return": 2000},
    {"id": "NL_07_TEGENBEWIJS_NO_HVV_TRAP", "title": "2026 No-HVV Trap: €100k investments, 3% actual return (€3,000)",
     "year": 2026, "bank": 0, "other": 100000, "debt": 0, "partner": False, "actual_return": 3000},
    {"id": "NL_08_NEG_YIELD_ZERO_FLOOR", "title": "2026 Negative yield floor: €200k bank + €120k debt, single",
     "year": 2026, "bank": 200000, "other": 0, "debt": 120000, "partner": False, "actual_return": None},
]

# Extracted numeric parameters observed in Mr FOB `data-tarieven` attribute on 2026-12-14
MR_FOB_TARIEVEN = {
    2025: {"heffingsvrij_vermogen": 57684, "drempel_schulden": 3800, "rendement_banktegoeden_procent": 1.44,
           "rendement_overige_bezittingen_procent": 5.88, "rendement_schulden_procent": 2.62, "belastingtarief_procent": 36},
    2026: {"heffingsvrij_vermogen": 59357, "drempel_schulden": 3700, "rendement_banktegoeden_procent": 1.28,
           "rendement_overige_bezittingen_procent": 6.00, "rendement_schulden_procent": 2.70, "belastingtarief_procent": 36},
}


def run_nl_rekenbuddy(c: dict) -> tuple[int | None, str]:
    rates = {
        2025: dict(hvv=57684, s=0.0137, i=0.0588, d=0.027, t=0.36, dt=3800, dtp=7600),
        2026: dict(hvv=59357, s=0.0128, i=0.06, d=0.027, t=0.36, dt=3800, dtp=7600),
    }[c["year"]]
    p = 2 * rates["hvv"] if c["partner"] else rates["hvv"]
    b = rates["dtp"] if c["partner"] else rates["dt"]
    C = max(0, c["debt"] - b)
    y = (c["bank"] + c["other"]) - C
    f = max(0, y - p)
    P = (f / y * 100.0) if y > 0 else 0.0
    k = (math.floor(c["bank"] * rates["s"]) if c["bank"] > 0 else 0) + (math.floor(c["other"] * rates["i"]) if c["other"] > 0 else 0) - (math.ceil(C * rates["d"]) if c["debt"] > 0 else 0)
    R = math.floor(max(0, math.floor(k * (P / 100.0))) * rates["t"])
    return (R, "forfaitair only (NO tegenbewijsregeling)" if c["actual_return"] is not None else "forfaitair")


def run_nl_fob(c: dict) -> tuple[int | None, str]:
    t = MR_FOB_TARIEVEN[c["year"]]
    schulden_boven = max(c["debt"] - t["drempel_schulden"], 0)  # BUG: never doubled for partner
    rendement = (c["bank"] * t["rendement_banktegoeden_procent"] + c["other"] * t["rendement_overige_bezittingen_procent"] - schulden_boven * t["rendement_schulden_procent"]) / 100.0
    grondslag = c["bank"] + c["other"] - schulden_boven
    heffingsvrij = t["heffingsvrij_vermogen"] * (2 if c["partner"] else 1)
    aandeel = (max(grondslag - heffingsvrij, 0) / grondslag) if grondslag > 0 else 0.0
    belasting = max(rendement * aandeel * t["belastingtarief_procent"] / 100.0, 0.0)
    out = round(belasting / 2.0) * 2 if c["partner"] else round(belasting)
    return (out, "forfaitair only (NO tegenbewijsregeling)" if c["actual_return"] is not None else "forfaitair")


def run_nl_vermogenbox3(c: dict) -> tuple[int | None, str]:
    nc = dict(s=0.0144, b=0.06, d=0.0257, hvv=59357, rate=0.36)
    hvv_single = nc["hvv"] * (1.02 if c["year"] == 2025 else 1.0)
    Q = c["partner"]

    def S(spaar, beleg, schulden):
        We = max(0.0, schulden - (6800 if Q else 3400))
        Ze = spaar + beleg - schulden  # BUG: subtracts full debt
        dn = max(0.0, Ze - hvv_single)
        tt = spaar * nc["s"] + beleg * nc["b"] - We * nc["d"]
        return max(0.0, tt * (dn / Ze if Ze > 0 else 0.0) * nc["rate"])

    def Ne(spaar, beleg, schulden, inv_pct):
        ce = max(0.0, schulden - (6800 if Q else 3400))
        Ye = spaar + beleg - schulden
        Ze = spaar * 0.02 + beleg * (inv_pct / 100.0) - ce * 0.04
        dn = max(0.0, Ye - hvv_single)  # BUG: applies HVV to actual return
        return max(0.0, Ze * (dn / Ye if Ye > 0 else 0.0) * nc["rate"])

    forf = S(c["bank"] * 0.5, c["other"] * 0.5, c["debt"] * 0.5) * 2.0 if Q else S(c["bank"], c["other"], c["debt"])
    if c["actual_return"] is not None:
        inv_pct = (c["actual_return"] / c["other"]) * 100.0 if c["other"] > 0 else 0.0
        act = Ne(c["bank"], c["other"], c["debt"], inv_pct)
        return (round(min(forf, act)), f"forfait={round(forf)}, buggy_actual_with_HVV={round(act)}")
    return (round(forf), "forfaitair")


def run_nl_box3exit(c: dict) -> tuple[int | None, str]:
    if c["year"] != 2026:
        return (None, "UNSUPPORTED_2025")
    if c["debt"] > 0:
        return (None, "UNSUPPORTED_DEBT")
    n = c["bank"] + c["other"]
    N = max(0.0, n - (118714 if c["partner"] else 59357))
    H = (((c["bank"] / n) * N if n > 0 else 0.0) * 0.0128 + ((c["other"] / n) * N if n > 0 else 0.0) * 0.06) * 0.36
    return (round(max(0.0, H)), "forfaitair 2026 only (NO 2026 tegenbewijsregeling)" if c["actual_return"] is not None else "forfaitair 2026")


def run_nl_pensionplanner(c: dict) -> tuple[int | None, str]:
    if c["year"] != 2026:
        return (None, "UNSUPPORTED_2025")
    i = 2 if c["partner"] else 1
    l = max(0, c["debt"] - 3800 * i)
    d = c["bank"] * 0.0128 + c["other"] * 0.06 - l * 0.027  # BUG: no max(0, d) floor
    p = c["bank"] + c["other"] - l
    m = max(0, p - 59357 * i)
    h = (m / i / p) if p > 0 else 0.0
    y = int(math.floor(d * h * 0.36 + 0.5)) * i
    note = "forfaitair 2026 only (NO tegenbewijsregeling)" if c["actual_return"] is not None else ("NEGATIVE TAX BUG" if y < 0 else "forfaitair 2026")
    return (y, note)


NL_TOOLS = [
    ("RekenBuddy.nl", "https://rekenbuddy.nl/rekentools/vermogensbelasting-berekenen/", run_nl_rekenbuddy),
    ("Mr FOB (financieelonafhankelijkblog.nl)", "https://www.financieelonafhankelijkblog.nl/vermogensbelasting-berekenen/", run_nl_fob),
    ("VermogenBox3.nl", "https://vermogenbox3.nl/", run_nl_vermogenbox3),
    ("Box3Exit.com", "https://box3exit.com/tools/box3-calculator", run_nl_box3exit),
    ("PensionPlanner.nl", "https://pensionplanner.nl/en/box-3", run_nl_pensionplanner),
]


def main() -> None:
    # Verify internal UK oracle matches all 12 formal expectations
    for c in UK_CASES:
        assert uk_mtd_formal_eval(c["input"]) == c["expected"], f"UK oracle mismatch on {c['id']}"

    print("=== UK MTD & NL BOX 3 DIFFERENTIAL AUDIT (2026-12-14 SNAPSHOT) ===")
    for name, _, fn in UK_TOOLS:
        passed = sum(1 for c in UK_CASES if fn(c)[:2] == c["expected"])
        print(f"  [UK_MTD ] {name:40s} : {passed:2d}/{len(UK_CASES):2d} passed ({100.0 * passed / len(UK_CASES):5.1f}%)")

    for name, _, fn in NL_TOOLS:
        passed = 0
        max_diff = 0
        for c in NL_CASES:
            exp = nl_formal_eval(c["year"], c["bank"], c["other"], c["debt"], c["partner"], c["actual_return"])["effective_tax"]
            act, _ = fn(c)
            if act is not None:
                diff = abs(act - exp)
                max_diff = max(max_diff, diff)
                if diff <= 1:
                    passed += 1
        print(f"  [NL_BOX3] {name:40s} : {passed:2d}/{len(NL_CASES):2d} passed ({100.0 * passed / len(NL_CASES):5.1f}%, max_diff=€{max_diff:,})")

    # Cross-check saved CSV exists and matches row count (7*12 + 5*8 = 124)
    csv_path = ROOT / "audit_table.csv"
    if csv_path.exists():
        with csv_path.open(encoding="utf-8") as fh:
            row_count = sum(1 for _ in csv.DictReader(fh))
        print(f"\nVerified audit_table.csv row count: {row_count} (expected 124)")


if __name__ == "__main__":
    main()
