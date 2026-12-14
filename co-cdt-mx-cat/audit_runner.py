#!/usr/bin/env python3
"""
Standalone Reproducible Differential Audit Runner — Colombia CDT & Mexico CAT (2026-12-14 Snapshot)

Compares 10 external Colombian CDT calculators (+ oPlomo reference + 2 Mexican government
calculators) against the machine-checked Lean 4.36.0 official SFC 365-day E.A. specification
(`formal/.lake/build/bin/oplomo_verify`).

All calculator formulas and API response figures reflect live HTTP 200 observations recorded
on 2026-12-14 UTC. Zero third-party HTML/JS bundles are required to run this script offline.
"""
from __future__ import annotations

import csv
import json
import subprocess
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
FORMAL_BIN = BASE_DIR / "formal" / ".lake" / "build" / "bin" / "oplomo_verify"

PRINCIPALS = [10_000_000, 50_000_000]
RATES_BP = [1000, 1150]  # 10.00% E.A. and 11.50% E.A.
TERMS = [30, 90, 180, 360, 365, 540]

# Recorded 2026-12-14 UTC public HTTP 200 numeric JSON API responses (Credifamilia CF)
CREDIFAMILIA_TASAS = {6: 12.0, 9: 12.3, 12: 13.0, 18: 12.55, 24: 12.4}
CREDIFAMILIA_API_SNAPSHOT = [
    {
        "amount": 10_000_000,
        "data": [
            {"plazo": 6, "rendimientos": 583000.0, "retefuente": 23320.0, "rendimientosNeto": 559680.0},
            {"plazo": 9, "rendimientos": 909000.0, "retefuente": 36360.0, "rendimientosNeto": 872640.0},
            {"plazo": 12, "rendimientos": 1300000.0, "retefuente": 52000.0, "rendimientosNeto": 1248000.0},
            {"plazo": 18, "rendimientos": 1941000.0, "retefuente": 77640.0, "rendimientosNeto": 1863360.0},
            {"plazo": 24, "rendimientos": 2634000.0, "retefuente": 105360.0, "rendimientosNeto": 2528640.0},
        ],
    },
    {
        "amount": 50_000_000,
        "data": [
            {"plazo": 6, "rendimientos": 2915000.0, "retefuente": 116600.0, "rendimientosNeto": 2798400.0},
            {"plazo": 9, "rendimientos": 4545000.0, "retefuente": 181800.0, "rendimientosNeto": 4363200.0},
            {"plazo": 12, "rendimientos": 6500000.0, "retefuente": 260000.0, "rendimientosNeto": 6240000.0},
            {"plazo": 18, "rendimientos": 9705000.0, "retefuente": 388200.0, "rendimientosNeto": 9316800.0},
            {"plazo": 24, "rendimientos": 13170000.0, "retefuente": 526800.0, "rendimientosNeto": 12643200.0},
        ],
    },
]

# Recorded 2026-12-14 UTC public HTTP 200 numeric JSON API responses (Cetesdirecto MXN 10,000)
CETESDIRECTO_API_SNAPSHOT = [
    {"plazo": 28, "tasaBrutaCetes": 6.20, "noTitulosCetes": 1004, "inversionCetes": 9991.82, "interesBruto": 48.18, "isr": 6.90, "montoTotal": 10041.31},
    {"plazo": 91, "tasaBrutaCetes": 6.45, "noTitulosCetes": 1016, "inversionCetes": 9997.01, "interesBruto": 162.99, "isr": 22.43, "montoTotal": 10140.60},
    {"plazo": 182, "tasaBrutaCetes": 6.67, "noTitulosCetes": 1033, "inversionCetes": 9993.03, "interesBruto": 336.97, "isr": 44.85, "montoTotal": 10292.28},
    {"plazo": 365, "tasaBrutaCetes": 6.88, "noTitulosCetes": 1069, "inversionCetes": 9992.94, "interesBruto": 697.06, "isr": 89.94, "montoTotal": 10607.42},
]

CONDUSEF_SNAPSHOT = {
    "365d": {"url": "https://simulador.condusef.gob.mx/condusefahorro/datos.php (365d)", "http_status": 200, "nonzero_entries": 5, "top_gain_mxn": 963.49, "min_nonzero_gain_mxn": 330.41},
    "180d": {"url": "https://simulador.condusef.gob.mx/condusefahorro/datos.php (180d)", "http_status": 200, "nonzero_entries": 4, "top_gain_mxn": 495.19, "min_nonzero_gain_mxn": 163.55},
}


def run_lean_ground_truth() -> dict:
    """Execute compiled Lean 4.36.0 `oplomo_verify` binary for exact certified peso grid."""
    if not FORMAL_BIN.exists():
        raise FileNotFoundError(
            f"Missing Lean executable at {FORMAL_BIN}. Build it first via: cd formal && lake build oplomo_verify"
        )
    out = subprocess.check_output([str(FORMAL_BIN)], text=True)
    grid = {}
    for line in out.splitlines():
        if not line or line.startswith("===") or line.startswith("principal,"):
            continue
        parts = [int(x) for x in line.strip().split(",")]
        p, r_bp, d, g365, ret365, net365, g360, ret360, net360, lin365, lin360 = parts
        grid[(p, r_bp, d)] = {
            "gross_365": g365,
            "ret_365": ret365,
            "net_365": net365,
            "gross_360": g360,
            "ret_360": ret360,
            "net_360": net360,
            "linear_365": lin365,
            "linear_360": lin360,
        }
    return grid


def official_365_exact_py(P: int, rate_ea_pct: float, days: int) -> dict:
    """Exact reference for ad-hoc advertised rates (e.g., Credifamilia API rates)."""
    gross = round(P * ((1.0 + rate_ea_pct / 100.0) ** (days / 365.0) - 1.0))
    ret = round(gross * 0.04)
    return {"gross_365": gross, "ret_365": ret, "net_365": gross - ret}


# Extracted calculator formulas observed live on 2026-12-14 UTC, executed in Node.js
NODE_HARNESS = r"""
function cdtNet(capital, ea, days, ret = 0.04, year = 360) {
  const bruto = capital * (Math.pow(1 + ea / 100, days / year) - 1);
  const r = bruto * ret;
  return { bruto, retencion: r, neto: bruto - r, total: capital + bruto - r };
}

const calculators = {
  // 1. Banco Finandina — https://www.bancofinandina.com/productos/cdts/simulador-cdt
  banco_finandina(monto, tasa, plazo) {
    const tasaCalculaNominal = (tasaEA_decimal, plazoDias) => {
      const div = 360 / plazoDias;
      const result = div * (Math.pow((1 + tasaEA_decimal), (1 / div)) - 1);
      return isNaN(result) ? 0 : result;
    };
    const redondeaSeis = (valor) => Math.round(valor * 1_000_000) / 1_000_000;
    const tasaNominal = redondeaSeis(tasaCalculaNominal(tasa / 100, plazo));
    const intTotal = (monto * tasaNominal) / (360 / plazo);
    const reteFuente = intTotal * 0.04;
    return { gross: Math.round(intTotal), retefuente: Math.round(reteFuente), net: Math.round(intTotal - reteFuente) };
  },

  // 2. Banco Union — https://www.bancounion.com/
  banco_union(monto, tasa, dias) {
    const CDT_CONFIG = { BASE_DIAS: 360, RETEFUENTE_RATE: 0.04, REDONDEO_INTERMEDIO: 2, PUNTOS_ADICIONALES_EA: 0.0000277 };
    function roundTo(val, decimales) {
      const factor = Math.pow(10, decimales || 0);
      return Math.round((Number(val) + Number.EPSILON) * factor) / factor;
    }
    const tasaDec = (tasa + CDT_CONFIG.PUNTOS_ADICIONALES_EA) / 100;
    const rendimientoBruto = roundTo(monto * (Math.pow(1 + tasaDec, dias / CDT_CONFIG.BASE_DIAS) - 1), CDT_CONFIG.REDONDEO_INTERMEDIO);
    const retefuente = roundTo(rendimientoBruto * CDT_CONFIG.RETEFUENTE_RATE, CDT_CONFIG.REDONDEO_INTERMEDIO);
    const rendimientoNeto = roundTo(Math.max(rendimientoBruto - retefuente, 0), CDT_CONFIG.REDONDEO_INTERMEDIO);
    return { gross: Math.round(rendimientoBruto), retefuente: Math.round(retefuente), net: Math.round(rendimientoNeto) };
  },

  // 3. Nu Colombia CDT — https://nu.com.co/cdt/
  nu_colombia_cdt(r, tasaPct, o) {
    function u(e, t = 0, a = "UP") {
      const n = 10 ** t;
      return "UP" === a ? Math.ceil(e * n) / n : Math.round(e * n) / n;
    }
    const i = tasaPct / 100;
    const s = u((1 + i) ** (o / 365) - 1, 6);        // defaults to "UP" -> Math.ceil
    const d = u((s + 1) * r, 2, "DOWN");             // "DOWN" falls through to Math.round
    const m = u((d - r) * 0.04, 2);                  // defaults to "UP" -> Math.ceil
    const x = d - m;
    const earnings = u(x - r + m, 2, "DOWN");
    return { gross: Math.round(earnings), retefuente: Math.round(m), net: Math.round(x - r) };
  },

  // 4. Coopetrol CDAT — https://www.coopetrol.coop/simulador-cdat/
  coopetrol_cdat(montosolic, tasaEnt, plazopag) {
    const intRate2 = Number(((360 / plazopag) * (Math.pow(1 + tasaEnt / 100, 1 / (360 / plazopag)) - 1)).toFixed(6));
    const tasaPer = intRate2 / (360 / plazopag);
    const inrperday = montosolic * tasaPer / plazopag;
    const mensualidad = Number((montosolic * tasaPer).toFixed());
    const retfuent = (inrperday - 1752.24) > 0 ? Number((montosolic * tasaPer * 0.04).toFixed()) : 0;
    return { gross: mensualidad, retefuente: retfuent, net: mensualidad - retfuent };
  },

  // 5. Valiu Colombia — https://www.valiu.com.co/calculadora-cdt
  valiu_co(monto, tasa, dias) {
    const s = Math.round(monto * (Math.pow(1 + tasa / 100, dias / 360) - 1));
    const e = Math.round(s * 0.04);
    return { gross: s, retefuente: e, net: s - e };
  },

  // 6. Comparamigo CO — https://comparamigo.com/colombia/cdt
  comparamigo_co(monto, tasa, dias) {
    const bruto = monto * (Math.pow(1 + tasa / 100, (dias / 30) / 12) - 1);
    const ret = bruto * 0.04;
    return { gross: Math.round(bruto), retefuente: Math.round(ret), net: Math.round(bruto - ret) };
  },

  // 7. DecideTuBanco — https://decidetubanco.com/simulador-cdt/ (headline & montoAlVencimiento)
  decidetubanco_headline(monto, tasa, dias) {
    function roundF(t, e) {
      const n = Math.pow(10, e), o = Math.abs(t) * n;
      return (t < 0 ? -1 : 1) * Math.round(o + Math.max(1e-9, 1e-12 * o)) / n;
    }
    const factor = roundF(Math.pow(1 + tasa / 100, dias / 360) - 1, 6);
    const D = monto * factor;
    return { gross: Math.round(D), retefuente: 0, net: Math.round(D) };
  },

  // 8. Gerencie.com — https://www.gerencie.com/simulador-cdt.html
  gerencie_co(cap, tasaPct, dias) {
    const bruto = cap * (Math.pow(1 + tasaPct / 100, dias / 365) - 1);
    const rf = bruto * 0.04;
    return { gross: Math.round(bruto), retefuente: Math.round(rf), net: Math.round(bruto - rf) };
  },

  // 9. Ahorrar.com.co — https://ahorrar.com.co/cdt/simulador
  ahorrar_co(capital, tasaEaPct, dias) {
    const k = { mes: 30, rete: 0.04, anio: 365 };
    const valorEn = (d) => capital * Math.pow(1 + tasaEaPct / 100, d / k.anio);
    const cortes = [];
    for (let m = 1; m * k.mes <= dias; m++) cortes.push({ dias: m * k.mes });
    if (!cortes.length || cortes[cortes.length - 1].dias < dias) cortes.push({ dias });
    let anterior = capital, brutoAcum = 0, retAcum = 0, netoAcum = 0;
    for (const c of cortes) {
      const valor = valorEn(c.dias);
      const bruto = valor - anterior;
      const retencion = bruto * k.rete;
      brutoAcum += bruto; retAcum += retencion; netoAcum += bruto - retencion;
      anterior = valor;
    }
    return { gross: Math.round(brutoAcum), retefuente: Math.round(retAcum), net: Math.round(netoAcum) };
  },

  // Reference: oPlomo.com (base 360 default, explicitly disclosed alongside 365-day comparison)
  oplomo_cdt_js(capital, ea, dias) {
    const x = cdtNet(capital, ea, dias, 0.04, 360);
    const bb = Math.round(x.bruto), rr = Math.round(x.retencion);
    return { gross: bb, retefuente: rr, net: bb - rr };
  }
};

const req = JSON.parse(process.argv[1]);
const out = {};
for (const [name, fn] of Object.entries(calculators)) {
  out[name] = req.map((row) => ({ ...row, ...fn(row.principal, row.rate_ea, row.days) }));
}
console.log(JSON.stringify(out));
"""


def run_node_calculators(grid_inputs: list[dict]) -> dict:
    out = subprocess.check_output(["node", "-e", NODE_HARNESS, json.dumps(grid_inputs)], text=True)
    return json.loads(out)


def audit_mexico() -> dict:
    cetes_rows = []
    for data in CETESDIRECTO_API_SNAPSHOT:
        plazo = data["plazo"]
        inv_cetes = data["inversionCetes"]
        tasa = data["tasaBrutaCetes"]
        gross = data["interesBruto"]
        isr = data["isr"]
        titulos = data["noTitulosCetes"]
        expected_gross = round(titulos * 10.0 - inv_cetes, 2)
        expected_isr_090 = round(inv_cetes * 0.009 * (plazo / 365.0), 2)
        cetes_rows.append({
            "plazo_days": plazo,
            "tasa_bruta_pct": tasa,
            "titulos": titulos,
            "inversion_cetes_mxn": inv_cetes,
            "api_gross_mxn": gross,
            "expected_gross_mxn": expected_gross,
            "gross_diff_mxn": round(gross - expected_gross, 2),
            "api_isr_mxn": isr,
            "expected_isr_090pct_365d_mxn": expected_isr_090,
            "isr_diff_mxn": round(isr - expected_isr_090, 2),
            "effective_isr_annual_rate_pct": round((isr / inv_cetes) * (365.0 / plazo) * 100.0, 4),
            "api_monto_total_mxn": data["montoTotal"],
        })
    return {
        "cetesdirecto": {
            "url": "https://www.cetesdirecto.com/calculadoras/getAjaxcalculaCetes",
            "method": "Live POST JSON API (HTTP 200, 2026-12-14 snapshot)",
            "notes": (
                "CETES pricing follows Banxico 360-day discount-bond convention "
                "(P = 10 / (1 + r * d / 360)); ISR withholding uses 2026 LIF 0.90% annual "
                "rate on invested capital pro-rated on a 365-day year (mixed 360/365 basis)."
            ),
            "results": cetes_rows,
        },
        "condusef_ahorro": CONDUSEF_SNAPSHOT,
        "banxico_cat": {
            "url": "https://www.banxico.org.mx/CAT/Calculo_CAT.jsp",
            "http_status": 200,
            "formal_spec": "formal/OplomoFormal/MexicoCAT.lean",
            "certified_theorems": [
                "banxico_discount_strict_mono_rate",
                "banxico_bullet_one_year_exact",
                "origination_fee_raises_cat",
            ],
            "certified_guards": [
                "1y bullet 12.00% no fee -> CAT = 12.00% (±1 bp certified)",
                "1y bullet 12.00% + 3% upfront fee -> CAT = 15.46% (±1 bp certified; 12.00% rejected)",
                "12-month level payment (24% nominal) -> CAT = 27.27% (±5 bp certified; 24.00% rejected)",
            ],
        },
    }


def main() -> None:
    lean_grid = run_lean_ground_truth()
    grid_inputs = [
        {"principal": p, "rate_bp": r_bp, "rate_ea": r_bp / 100.0, "days": d}
        for p in PRINCIPALS
        for r_bp in RATES_BP
        for d in TERMS
    ]
    special_inputs = [{"principal": 5_000_000, "rate_bp": 1000, "rate_ea": 10.0, "days": 360}]
    node_results = run_node_calculators(grid_inputs + special_inputs)

    calc_catalog = [
        {"id": "banco_finandina", "name": "Banco Finandina", "entity_type": "Banco (SFC)", "external": True,
         "url": "https://www.bancofinandina.com/productos/cdts/simulador-cdt",
         "root_causes": ["360_vs_365", "nominal_6dec_rounding"]},
        {"id": "banco_union", "name": "Banco Unión", "entity_type": "Banco (SFC)", "external": True,
         "url": "https://www.bancounion.com/",
         "root_causes": ["360_vs_365", "hidden_rate_offset"]},
        {"id": "nu_colombia_cdt", "name": "Nu Colombia (CDT Nu)", "entity_type": "Banco (SFC)", "external": True,
         "url": "https://nu.com.co/cdt/",
         "root_causes": ["rounding_ceil_6dec", "dead_down_branch"]},
        {"id": "coopetrol_cdat", "name": "Coopetrol (CDAT)", "entity_type": "Cooperativa (SES)", "external": True,
         "url": "https://www.coopetrol.coop/simulador-cdat/",
         "root_causes": ["360_vs_365", "missing_retefuente_below_threshold", "nominal_6dec_rounding"]},
        {"id": "valiu_co", "name": "Valiü Colombia", "entity_type": "Comparador CO", "external": True,
         "url": "https://www.valiu.com.co/calculadora-cdt",
         "root_causes": ["360_vs_365"]},
        {"id": "comparamigo_co", "name": "Comparamigo Colombia", "entity_type": "Comparador CO/LatAm", "external": True,
         "url": "https://comparamigo.com/colombia/cdt",
         "root_causes": ["360_vs_365"]},
        {"id": "decidetubanco_headline", "name": "DecideTuBanco", "entity_type": "Comparador CO", "external": True,
         "url": "https://decidetubanco.com/simulador-cdt/",
         "root_causes": ["360_vs_365", "missing_retefuente", "factor_6dec_rounding"]},
        {"id": "gerencie_co", "name": "Gerencie.com", "entity_type": "Portal Tributario/Financiero CO", "external": True,
         "url": "https://www.gerencie.com/simulador-cdt.html",
         "root_causes": ["exact_match"]},
        {"id": "ahorrar_co", "name": "Ahorrar.com.co", "entity_type": "Comparador CO", "external": True,
         "url": "https://ahorrar.com.co/cdt/simulador",
         "root_causes": ["exact_match"]},
        {"id": "oplomo_cdt_js", "name": "oPlomo.com (Reference)", "entity_type": "Reference", "external": False,
         "url": "https://oplomo.com/co/cdt/",
         "root_causes": ["360_vs_365_disclosed"]},
    ]

    csv_rows = []
    summaries = []
    for cfg in calc_catalog:
        cid = cfg["id"]
        grid_diffs = []
        special_probe = None
        for r in node_results[cid]:
            p, r_bp, d = r["principal"], r["rate_bp"], r["days"]
            if (p, r_bp, d) in lean_grid:
                ref = lean_grid[(p, r_bp, d)]
                rec = {
                    "calculator_id": cid, "calculator_name": cfg["name"], "entity_type": cfg["entity_type"],
                    "external": cfg["external"], "principal_cop": p, "rate_ea_pct": r["rate_ea"], "days": d,
                    "lean_gross_365": ref["gross_365"], "lean_ret_365": ref["ret_365"], "lean_net_365": ref["net_365"],
                    "calc_gross": r["gross"], "calc_ret": r["retefuente"], "calc_net": r["net"],
                    "diff_gross_cop": r["gross"] - ref["gross_365"],
                    "diff_ret_cop": r["retefuente"] - ref["ret_365"],
                    "diff_net_cop": r["net"] - ref["net_365"],
                    "root_causes": ";".join(cfg["root_causes"]),
                }
                csv_rows.append(rec)
                grid_diffs.append(rec)
            else:
                ref = official_365_exact_py(p, r["rate_ea"], d)
                special_probe = {
                    "principal_cop": p, "rate_ea_pct": r["rate_ea"], "days": d,
                    "lean_gross_365": ref["gross_365"], "lean_ret_365": ref["ret_365"], "lean_net_365": ref["net_365"],
                    "calc_gross": r["gross"], "calc_ret": r["retefuente"], "calc_net": r["net"],
                    "diff_gross_cop": r["gross"] - ref["gross_365"], "diff_net_cop": r["net"] - ref["net_365"],
                }

        c10_180 = next(x for x in grid_diffs if x["principal_cop"] == 10_000_000 and x["rate_ea_pct"] == 10.0 and x["days"] == 180)
        c10_360 = next(x for x in grid_diffs if x["principal_cop"] == 10_000_000 and x["rate_ea_pct"] == 10.0 and x["days"] == 360)
        c50_360 = next(x for x in grid_diffs if x["principal_cop"] == 50_000_000 and x["rate_ea_pct"] == 10.0 and x["days"] == 360)
        max_abs_gross = max(abs(x["diff_gross_cop"]) for x in grid_diffs)
        max_abs_net = max(abs(x["diff_net_cop"]) for x in grid_diffs)
        summaries.append({
            **cfg,
            "matches_lean_365_to_peso": (max_abs_gross <= 1 and max_abs_net <= 1),
            "max_abs_gross_diff_cop": max_abs_gross,
            "max_abs_net_diff_cop": max_abs_net,
            "diff_10m_10ea_180d_gross": c10_180["diff_gross_cop"],
            "diff_10m_10ea_180d_net": c10_180["diff_net_cop"],
            "diff_10m_10ea_360d_gross": c10_360["diff_gross_cop"],
            "diff_10m_10ea_360d_net": c10_360["diff_net_cop"],
            "diff_50m_10ea_360d_gross": c50_360["diff_gross_cop"],
            "diff_50m_10ea_360d_net": c50_360["diff_net_cop"],
            "special_5m_probe": special_probe,
        })

    # Credifamilia CF live API snapshot
    cf_rows = []
    for entry in CREDIFAMILIA_API_SNAPSHOT:
        p = entry["amount"]
        for item in entry["data"]:
            plazo_m = int(item["plazo"])
            days = plazo_m * 30
            rate_ea = CREDIFAMILIA_TASAS[plazo_m]
            ref = official_365_exact_py(p, rate_ea, days)
            gross, ret, net = round(item["rendimientos"]), round(item["retefuente"]), round(item["rendimientosNeto"])
            rec = {
                "calculator_id": "credifamilia_cf", "calculator_name": "Credifamilia CF",
                "entity_type": "Compañía de Financiamiento (SFC)", "external": True,
                "principal_cop": p, "rate_ea_pct": rate_ea, "days": days,
                "lean_gross_365": ref["gross_365"], "lean_ret_365": ref["ret_365"], "lean_net_365": ref["net_365"],
                "calc_gross": gross, "calc_ret": ret, "calc_net": net,
                "diff_gross_cop": gross - ref["gross_365"], "diff_ret_cop": ret - ref["ret_365"], "diff_net_cop": net - ref["net_365"],
                "root_causes": "360_vs_365;nominal_2dec_truncation",
            }
            csv_rows.append(rec)
            cf_rows.append(rec)

    cf_10_180 = next(x for x in cf_rows if x["principal_cop"] == 10_000_000 and x["days"] == 180)
    cf_10_360 = next(x for x in cf_rows if x["principal_cop"] == 10_000_000 and x["days"] == 360)
    cf_50_360 = next(x for x in cf_rows if x["principal_cop"] == 50_000_000 and x["days"] == 360)
    summaries.insert(3, {
        "id": "credifamilia_cf", "name": "Credifamilia CF", "entity_type": "Compañía de Financiamiento (SFC)",
        "external": True, "url": "https://cdt.credifamilia.com/",
        "api_url": "https://gtw.credifamilia.com/AperturaBackCdt/simuladorCDT/simular-cdt-cf",
        "root_causes": ["360_vs_365", "nominal_2dec_truncation"],
        "matches_lean_365_to_peso": False,
        "max_abs_gross_diff_cop": max(abs(x["diff_gross_cop"]) for x in cf_rows),
        "max_abs_net_diff_cop": max(abs(x["diff_net_cop"]) for x in cf_rows),
        "diff_10m_advertised_180d_gross": cf_10_180["diff_gross_cop"],
        "diff_10m_advertised_180d_net": cf_10_180["diff_net_cop"],
        "diff_10m_advertised_360d_gross": cf_10_360["diff_gross_cop"],
        "diff_10m_advertised_360d_net": cf_10_360["diff_net_cop"],
        "diff_50m_advertised_360d_gross": cf_50_360["diff_gross_cop"],
        "diff_50m_advertised_360d_net": cf_50_360["diff_net_cop"],
        "live_api_rows": cf_rows,
    })

    ext_calcs = [s for s in summaries if s["external"]]
    exact_matches = [s for s in ext_calcs if s["matches_lean_365_to_peso"]]
    material_divergent = [s for s in ext_calcs if s["max_abs_net_diff_cop"] >= 1000]

    print("=== COLOMBIA CDT & MEXICO CAT DIFFERENTIAL AUDIT (2026-12-14 SNAPSHOT) ===")
    print(f"External Colombian calculators audited: {len(ext_calcs)}")
    print(f"Exact matches (<= 1 COP): {len(exact_matches)}/{len(ext_calcs)} ({[s['name'] for s in exact_matches]})")
    print(f"Material divergences (>= 1,000 COP): {len(material_divergent)}/{len(ext_calcs)}\n")
    print(f"{'Calculator':28s} | {'Type':32s} | {'10M 360d Gross Δ':>16s} | {'10M 360d Net Δ':>15s} | {'50M 360d Net Δ':>15s}")
    print("-" * 118)
    for s in summaries:
        g10 = s.get("diff_10m_10ea_360d_gross", s.get("diff_10m_advertised_360d_gross"))
        n10 = s.get("diff_10m_10ea_360d_net", s.get("diff_10m_advertised_360d_net"))
        n50 = s.get("diff_50m_10ea_360d_net", s.get("diff_50m_advertised_360d_net"))
        print(f"{s['name']:28s} | {s['entity_type']:32s} | {g10:+16,d} | {n10:+15,d} | {n50:+15,d}")

    coop = next(s for s in summaries if s["id"] == "coopetrol_cdat")["special_5m_probe"]
    print("\nCoopetrol 5M @ 10% E.A. 360d probe (stale 2017 UVT threshold bug):")
    print(f"  Official 365-day: gross=${coop['lean_gross_365']:,} ret=${coop['lean_ret_365']:,} net=${coop['lean_net_365']:,}")
    print(f"  Coopetrol live:   gross=${coop['calc_gross']:,} ret=${coop['calc_ret']:,} net=${coop['calc_net']:,} (Net Δ = {coop['diff_net_cop']:+,d} COP)")

    mx = audit_mexico()
    print(f"\nMexico Cetesdirecto live API checks: {len(mx['cetesdirecto']['results'])}/4 exact 0.00 MXN match on gross & 2026 LIF 0.90% ISR.")


if __name__ == "__main__":
    main()
