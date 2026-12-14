# Formal Specification & Live Differential Audit of UK MTD and NL Box 3 Calculators

**Snapshot date:** 2026-12-14 (archived point-in-time research study)  
**Formal verifier:** Lean 4.36.0 (`lake build` exit `0`, **zero Mathlib**, **zero `sorry`**, **zero warnings**)  
**Companion Study:** <https://naliev.com/audits/uk-mtd-nl-box3-2026-12/>  
**Primary statutory sources:**
- **UK MTD for Income Tax:** *The Income Tax (Digital Obligations) Regulations 2026* (`SI 2026/336`, regs 2, 4–7, 18–29, 30–44) and GOV.UK HMRC guidance.
- **NL Box 3 (2025 & 2026):** *Wet IB 2001* (Overbruggingswet box 3) & *Wet tegenbewijsregeling box 3* (Hoge Raad 6 June 2024), verified directly on 2026-12-14 against `belastingdienst.nl` (`berekening-box-3-inkomen-2025`, `berekening-box-3-inkomen-2026`, `heffingsvrij-vermogen`).

---

## 1. Executive Summary

Across **12 real live public calculators** (7 UK MTD + 5 NL Box 3) fetched on **14 December 2026** and audited directly from their live client-side JavaScript logic against our machine-checked Lean 4 specification:

- **12 out of 12 (100%)** exhibit material statutory errors or omit mandatory statutory rules.
- **7 out of 12 (58.3%)** contain outright *affirmative calculation bugs* (wrong `>=` operators, ignored form inputs, stale/wrong statutory rates or thresholds, un-doubled partner debt thresholds, negative Box 3 tax, or applying `heffingsvrij vermogen` to `werkelijk rendement`).

| Jurisdiction | Live Tools Audited | Tools with Hard Calculation Bugs | Tools Missing Mandatory Statutory Rules | Worst Quantified Impact |
|---|---:|---:|---:|---|
| **UK MTD (SI 2026/336)** | **7** | **4 / 7** (`>=` cliff bug, ignored PAYE answers, stale £10k threshold, auto-granting digital exclusion, over-broad SA109) | **7 / 7** (100% miss reg 26(d) part-year annualization; 6/7 omit reg 39 SA109 2026-27 deferral; 2/7 miss Apr 2028 £20k wave) | False mandation at exact £50,000 / £30,000 cliffs, £80k PAYE-only workers told to join MTD Apr 2026, 6-month £30k starters wrongly told not mandated in Apr 2026 |
| **NL Box 3 (2025–2026)** | **5** | **3 / 5** (stale 2024/2025 rates, 2023/2024 debt thresholds, un-doubled partner drempel, inverted 2025 HVV €60,544, HVV wrongly applied to actual return, negative `-€61` tax) | **5 / 5** (4/5 completely omit *Wet tegenbewijsregeling box 3*; 1/5 implements it with inverted HVV logic; 2/5 omit 2025; 1/5 omits debt) | **+€2,318** overstatement when actual return is 1%; **-€438** understatement & inverted filing advice on No-HVV trap; **-€61** negative Box 3 tax; **-€46** partner debt error; **+€93** mixed-portfolio error |
| **Total** | **12** | **7 / 12 (58.3%)** | **12 / 12 (100.0%)** | Reproducible offline via `python3 audit_runner.py` |

*(An additional **7** candidate tools were checked and honestly logged as `SERVER_ONLY_WIZARD`, `SERVER_ONLY_FORM`, `AUTH_PAYWALL`, `HTTP_404_NEXTJS`, or `SERVER_ONLY_UNREACHABLE`; zero anti-bot/CAPTCHA gates were bypassed.)*

---

## 2. Lean 4.36.0 Formal Specification & Proof Summary

Location: `formal/` (`leanprover/lean4:v4.36.0`, **0 external dependencies**, **0 Mathlib**, **0 `sorry`**, **0 custom axioms**, **0 warnings**).

### Module 1: `formal/TaxToolsFormal/UkMtd.lean`
- **Arithmetic:** Exact whole-pence `Nat`/`Int` arithmetic (`raw * 12 > threshold * 100 * months`) plus exact half-up `tenthsOfPennyToPence` rounding.
- **Compile-time `#guard` Parity:** **47 / 47 (100%)** compile-time `#guard` checks (`TC01`–`TC25` + `E01`–`E22`, including validation errors and fractional-month rounding).
- **11 Machine-Checked Theorems:**
  1. `exceeds_strict_boundary` — universal strict `>` boundary theorem across all thresholds and valid month counts (`raw * 12 = threshold * 100 * m → exceeds = false ∧ exceeds (raw + 1) = true`).
  2. `cliff_50k_exact` — £50,000.00 is NOT in Apr 2026 wave; £50,000.01 and £50,001.00 ARE.
  3. `cliff_30k_and_20k_exact` — exact strict `>` cliffs at £30,000 and £20,000.
  4. `exceeds_monotone` — monotonicity of threshold crossing in gross qualifying income.
  5. `paye_and_partnership_irrelevant` — universal invariance theorem: changing `partnershipShare` or `otherIncome` (PAYE/pensions/dividends) never alters `evaluate`.
  6. `non_resident_foreign_property_irrelevant` — universal theorem: for `ukResident = false`, changing valid foreign property never alters `evalYear`.
  7. `net_profit_trap_witness` — constructive witness: £55,000 gross / £35,000 expenses / £20,000 net profit (`< £50k`) is `IN_SCOPE` from `2026-04-06`.
  8. `combined_sources_witness` — £30k SE + £25k UK property (each `< £50k`) mandates `2026-04-06`.
  9. `part_year_annualization_witness` — 6 months × £30k raw (`< £50k`) annualises to £60k → `2026-04-06`.
  10. `sa109_defers_2026_only` — automatic SA109 defers 2026-27 even with £60k UK rent in 2024-25, but expires so £35k UK rent in 2025-26 mandates `2027-04-06`.
  11. `wave_2028_20k_witness` — £25k across all three years mandates `2028-04-06`.

### Module 2: `formal/TaxToolsFormal/NlBox3.lean`
- **Arithmetic:** Exact integer & basis-point arithmetic (`100 bps = 1.00%`), zero floats.
- **Official Parameters (verified directly from `belastingdienst.nl` on 2026-12-14):**
  - **2025 (final):** HVV €57,684 (partner €115,368), schuldendrempel €3,800 (€7,600), bank 1.37%, other 5.88%, debt 2.70%, tax 36%.
  - **2026 (other 6.00% final; bank/debt provisional):** HVV €59,357 (partner €118,714), schuldendrempel €3,800 (€7,600), bank 1.28%, other 6.00%, debt 2.70%, tax 36%.
  - **Wet tegenbewijsregeling box 3:** `actualReturnTax` taxes actual return at 36% with **no HVV** and **no schuldendrempel** (floored at €0); `effectiveTax = min(forfaitairTax, actualReturnTax)`.
- **Compile-time `#guard` Parity:** **26 `#guard` checks across 20 scenarios (`B01`–`B20`)**, matching **7/7 official Belastingdienst 2025 & 2026 worked examples to the exact euro** (€455, €85/€170, €4,638, €417, €72/€144, €4,667, €1,842/€3,684).
- **10 Machine-Checked Theorems:**
  1. `tegenbewijs_never_increases_tax` (`effectiveTax ≤ forfaitairTax`)
  2. `tegenbewijs_bounded_by_actual` (`effectiveTax ≤ actualReturnTax`)
  3. `tegenbewijs_strictly_saves_iff` (exact saving iff `actualReturnTax < forfaitairTax`)
  4. `negative_actual_return_zero_tax` (`r ≤ 0 → effectiveTax = 0`)
  5. `debt_below_drempel_zero` (`d ≤ drempelTotal → deductibleDebt = 0`)
  6. `below_hvv_zero_tax` (`rendementsgrondslag ≤ hvvTotal → forfaitairTax = 0 ∧ effectiveTax = 0`)
  7. `tegenbewijs_savings_witness_2026` (€200k investments @ 1% actual = €2,000 → €720 vs €3,037 forfaitair, saving **€2,317**)
  8. `tegenbewijs_no_hvv_trap_witness_2026` (€100k investments @ 3% actual = €3,000 → forfaitair **€877 < €1,080** actual because HVV does not apply to actual return)
  9. `negative_yield_floors_zero_witness_2026` (€200k bank + €120k debt → `belastbaarRendement = 0`, `forfaitairTax = 0`)
  10. `partner_doubles_drempel_witness_2026` (Belastingdienst 2026 Ex. 4: deductible debt €92,400 using €7,600 partner drempel, €1,842 each / €3,684 total).

---

## 3. UK MTD Live Differential Audit (7 Live Calculators × 12 Edge Cases)

All 7 calculators were fetched on 2026-12-14 and verified directly against their public client-side JS bundles.

### Summary Scorecard (UK MTD)

| Live Public Calculator | URL | Pass / 12 | Exact Live JS Code Defects & Omissions |
|---|---|---:|---|
| **ANNA Money** | `https://anna.money/free-tools/mtd-income-tax-eligibility-checker/` | **8 / 12** (66.7%) | Strict `>` & 3 waves OK, but 2024-25 is only a manual checkbox; **no part-year annualization** (`UK_05` → Apr 2028 instead of Apr 2026), **no SA109 deferral** (`UK_08`, `UK_09`), **no digital exclusion / other exemptions** (`UK_11`), **no non-resident foreign-property exclusion**. |
| **TaxThreshold.co.uk** | `https://taxthreshold.co.uk/` | **8 / 12** (66.7%) | Exact pence strict `>`, gross/PAYE/foreign residence rules well modeled. **3 bugs:** (1) **no part-year annualization** (`UK_05` → NOT_IN_SCOPE); (2) **SA109 bug**: classifies `nonUkResident` as apply-only and exempts *any* selected tax year including 2025-26 (`UK_09` → wrongly `EXEMPT` after reg 39 expires); (3) single-year isolation & no `CAN_APPLY_EXEMPTION` state (`UK_11`). |
| **NextroApp** | `https://nextroapp.com/tools/mtd-income-tax-checker` | **8 / 12** (66.7%) | Clean 3-year strict `>` waterfall. **Missing:** part-year annualization (`UK_05`), all exemptions/SA109 deferrals (`UK_08`, `UK_09`, `UK_11`), and non-resident foreign-property exclusion. |
| **MTDEasy.co.uk** | `https://mtdeasy.co.uk/mtd-eligibility-checker` | **8 / 12** (66.7%) | Multi-year strict `>` waterfall + incomplete-year detection + PAYE `'other'` path. **Bugs/gaps:** (1) **no part-year annualization** (`UK_05`); (2) **`exemption==='yes'` still returns `status:'in-scope'`** with only an informational footnote; (3) FAQ states overseas property counts without the non-resident exception. |
| **RentalBux.com** | `https://rentalbux.com/making-tax-digital-checker` | **8 / 12** (66.7%) | Strict `>` on 2024/25 & 2025/26, checks NINO. **3 hard bugs:** (1) **COMPLETELY OMITS the April 2028 (£20,000) wave** (Q4 only offers `2024/25` and `2025/26` → `UK_10` £25k wrongly told `not-required`); (2) **Digital exclusion bug**: treats digital exclusion as automatic without HMRC application (`UK_11`); (3) no annualization (`UK_05`) or SA109 (`UK_08`). |
| **TaxSimba.co.uk** | `https://taxsimba.co.uk/check-mtd` | **4 / 12** (33.3%) | **4 hard bugs:** (1) **Uses `>=` instead of strict `>` on ALL THREE cliffs** (`UK_01` £50,000 → wrongly Apr 2026; `UK_12` £30,000 → wrongly Apr 2027); (2) **COMPLETELY IGNORES Q2 (self-employed Yes/No) and Q3 (rental Yes/No)** in its click handler (`UK_07` £80k PAYE-only clicking No/No is still told Apr 2026); (3) single-figure input conflates 2024/25 with 2025/26 (`UK_06` £45k in 2024-25 → wrongly Apr 2027); (4) no annualization or exemptions. |
| **LandlordMTD.co.uk** | `https://landlordmtd.co.uk/mtd-eligibility-calculator/` | **3 / 12** (25.0%) | **4 hard bugs:** (1) **`>=` cliff bug** on £50,000 (`UK_01`) and £30,000 (`UK_12`); (2) **STALE £10,000 threshold** — missing the statutory SI 2026/336 £20,000 April 2028 wave (`UK_10` → `"date to be confirmed"`); (3) **rental-only input** misses self-employment aggregation (`UK_04` £30k SE + £25k property → `"future phases TBC"` instead of Apr 2026); (4) no annualization or exemptions. |

---

## 4. NL Box 3 Live Differential Audit (5 Live Calculators × 8 Edge Cases)

All 5 calculators were fetched on 2026-12-14 and verified directly against their public client-side JS logic. A ±€1 rounding tolerance is allowed for unrounded `aandeel` floats vs Belastingdienst's 2-decimal truncation; anything beyond ±€1 or unsupported statutory rules is flagged.

### Summary Scorecard (NL Box 3)

| Live Public Calculator | URL | Pass / 8 | Max Discrepancy | Exact Live JS Code Defects & Omissions |
|---|---|---:|---:|---|
| **RekenBuddy.nl** | `https://rekenbuddy.nl/rekentools/vermogensbelasting-berekenen/` | **6 / 8** (75.0%) | **+€2,317** | Accurate 2025 & 2026 forfaitaire parameters (HVV, schuldendrempel €3,800/€7,600, rates 1.37%/5.88%/2.70% & 1.28%/6.00%/2.70%). Benign +€2 unrounded-float difference on `NL_04` partner split (€3,686 vs €3,684). **Major statutory omission:** **ZERO *Wet tegenbewijsregeling box 3* (`werkelijk rendement`)** → overstates `NL_06` (€200k @ 1% actual) by **+€2,317** (€3,037 vs €720). |
| **Mr FOB** *(financieelonafhankelijkblog.nl)* | `https://www.financieelonafhankelijkblog.nl/vermogensbelasting-berekenen/` | **5 / 8** (62.5%) | **+€2,318** (forfaitair bugs: **-€46**, **+€24**) | **5 concrete statutory bugs:** (1) **2026 `drempel_schulden: 3700`** (wrong — 2024 value; official 2026 is **€3,800**); (2) **2025 `rendement_banktegoeden_procent: 1.44`** (stale provisional — final 2025 is **1.37%** → `NL_01` **+€24** overcharge: €479 vs €455); (3) **2025 `rendement_schulden_procent: 2.62`** (stale provisional — final 2025 is **2.70%**); (4) **Partner debt threshold NEVER doubled** (`Math.max(schulden - t.drempel_schulden, 0)` subtracts €3,700 instead of €7,600 → `NL_04` **-€46** error: €3,638 vs €3,684); (5) **ZERO tegenbewijsregeling** (`NL_06` **+€2,318**). |
| **PensionPlanner.nl** | `https://pensionplanner.nl/en/box-3` | **3 / 8** (37.5%) | **+€2,318** (forfaitair bug: **-€61** negative tax) | Accurate 2026 parameters, but **3 statutory bugs/gaps:** (1) **NEGATIVE TAX BUG** — omits `Math.max(0, d)` on `belastbaarRendement`, returning **`-€61` negative Box 3 tax** on `NL_08` (€200k bank + €120k debt; official **€0**); (2) **2026-only** (`NL_01`, `NL_05` unsupported); (3) **ZERO tegenbewijsregeling** (`NL_06` **+€2,318**). *(Benign +€2 float rounding on `NL_04`.)* |
| **Box3Exit.com** | `https://box3exit.com/tools/box3-calculator` | **2 / 8** (25.0%) | **+€2,318** | Accurate on debt-free 2026 forfaitair (`NL_02` €418 vs €417). **3 structural statutory omissions:** (1) **ZERO debt / `schuldendrempel` support** (`NL_03`, `NL_04`, `NL_08` unsupported); (2) **no 2025 selector** (`NL_01`, `NL_05` unsupported); (3) **ZERO 2025/2026 *tegenbewijsregeling*** (compares 2026 forfaitair only against the *proposed 2029 Wet Werkelijk Rendement*, overstating `NL_06` by **+€2,318**). |
| **VermogenBox3.nl** | `https://vermogenbox3.nl/` | **1 / 8** (12.5%) | **-€438** (7/8 cases wrong) | **8 concrete statutory bugs:** (1) **2026 `rendementSpaargeld: 0.0144`** (wrong — 2024 rate; official 2026 is **1.28%** → `NL_02` **+€53**); (2) **2025 `rendementBeleggingen: 0.06`** (wrong — official 2025 is **5.88%**); (3) **`rendementSchulden: 0.0257`** (wrong — 2024 provisional; official is **2.70%**); (4) **2023 `schuldendrempel` €3,400/€6,800** instead of €3,800/€7,600; (5) **Subtracts FULL `schulden`** instead of deductible debt (`NL_03` **+€93**); (6) **Inverted 2025 HVV**: computes 2025 HVV as `59357 × 1.02 = €60,544.14` (HIGHER than 2026; official 2025 is €57,684 → `NL_05` **-€35**); (7) **Double-applies partner €6,800 drempel** to *each* partner's 50% share (`NL_04` **+€72**); (8) **CRITICAL TEGENBEWIJS BUG:** applies `heffingsvrij vermogen` and `schuldendrempel` to `werkelijk rendement`, violating Hoge Raad 6 June 2024 (`NL_06` **-€214**: €506 vs €720; `NL_07` **-€438**: €439 vs €877 — **falsely advising tegenbewijs when forfaitair is actually €203 cheaper**). |

### Detailed NL Box 3 Euro Discrepancy Matrix

| Case ID | Scenario | Lean 4 Ground Truth | RekenBuddy | Mr FOB | VermogenBox3 | Box3Exit | PensionPlanner |
|---|---|---:|---:|---:|---:|---:|---:|
| `NL_01` | 2025 €150k savings, single (BD Ex.1) | **€455** | €455 (OK) | **€479 (+€24)** | **€464 (+€9)** | UNSUPP | UNSUPP |
| `NL_02` | 2026 €150k savings, single (BD Ex.1) | **€417** | €417 (OK) | €418 (+€1) | **€470 (+€53)** | €418 (+€1) | €418 (+€1) |
| `NL_03` | 2026 €150k/€275k/€100k debt, single (BD Ex.3) | **€4,667** | €4,667 (OK) | €4,667 (OK*) | **€4,760 (+€93)** | UNSUPP | €4,668 (+€1) |
| `NL_04` | 2026 €150k/€275k/€100k debt, partner (BD Ex.4) | **€3,684** | €3,686 (+€2†) | **€3,638 (-€46)** | **€3,756 (+€72)** | UNSUPP | €3,686 (+€2†) |
| `NL_05` | 2025 €59,357 investments, single (HVV cliff) | **€35** | €35 (OK) | €35 (OK) | **€0 (-€35)** | UNSUPP | UNSUPP |
| `NL_06` | 2026 €200k inv, 1% actual (€2k) (Tegenbewijs) | **€720** | **€3,037 (+€2,317)** | **€3,038 (+€2,318)** | **€506 (-€214)** | **€3,038 (+€2,318)** | **€3,038 (+€2,318)** |
| `NL_07` | 2026 €100k inv, 3% actual (€3k) (No-HVV trap) | **€877** | €877 (no OWR) | €878 (+€1, no OWR) | **€439 (-€438)** | €878 (+€1, no OWR) | €878 (+€1, no OWR) |
| `NL_08` | 2026 €200k bank + €120k debt (Neg yield floor) | **€0** | €0 (OK) | €0 (OK) | €0 (OK) | UNSUPP | **-€61 (-€61)** |

*\*Mr FOB's €4,667 on `NL_03` is coincidental cancellation between wrong €3,700 drempel and unrounded float `aandeel`.*  
*†RekenBuddy & PensionPlanner's +€2 on `NL_04` reflects unrounded household `aandeel` vs Belastingdienst's per-partner 2-decimal truncation (benign rounding convention, not a statutory bug).*

---

## 5. Honestly Logged Skipped / Server-Only / Unreachable Candidates (7)

Per audit policy, zero CAPTCHAs, Cloudflare gates, paywalls, or session controls were bypassed:

| Domain | Candidate | URL | Classification | Reason |
|---|---|---|---|---|
| UK MTD | HMRC Official Interactive Checker | `https://tax.service.gov.uk/guidance/check-if-you-need-to-use-making-tax-digital-for-income-tax` | `SERVER_ONLY_WIZARD` | Server-side stateful GDS journey; no public client-side JS rule bundle |
| UK MTD | TapTax MTD Check | `https://taptax.co.uk/mtd-check` | `HTTP_404_NEXTJS` | Returned Next.js `not-found` route on 2026-12-14 |
| UK MTD | Gorilla Accounting MTD Checker | `https://gorillaaccounting.com/making-tax-digital-deadline-checker/` | `SERVER_ONLY_UNREACHABLE` | HTTP 302 empty response on automated curl fetch |
| UK MTD | PickUK MTD Checker | `https://pickuk.com/tools/mtd-itsa-checker` | `SERVER_ONLY_UNREACHABLE` | HTTP 302 empty response on automated curl fetch |
| NL Box 3 | BerekenHet.nl Box 3 & Tegenbewijs | `https://www.berekenhet.nl/sparen-en-beleggen/box3-vermogensbelasting.html` | `SERVER_ONLY_FORM` | Server-side PHP `tkm-form` with per-session `tkmsid`; no client-side JS |
| NL Box 3 | Knab Box 3 Tool | `https://www.knab.nl/financiele-tools/vermogensbelasting` | `SERVER_ONLY_FORM` | Embeds `rekentools.webbridge.nl/knab/belastingbox3verschil` server-side `tkm-form` |
| NL Box 3 | FiscAlert Box 3 Rekenhulp | `https://fiscalert.nl/belastingen/rekenhulpen/bereken-het-zelf-box-3/` | `AUTH_PAYWALL` | Member-gated calculator; no unauthenticated JS logic |

---

## 6. Reproducibility

```bash
# 1. Re-verify Lean 4.36.0 formal specification (0 errors, 0 warnings, 0 sorry)
cd formal && lake build && cd ..

# 2. Re-run standalone differential audit
python3 audit_runner.py
```

**Files:**
- `formal/` (`lakefile.toml`, `lean-toolchain`, `TaxToolsFormal.lean`, `TaxToolsFormal/UkMtd.lean`, `TaxToolsFormal/NlBox3.lean`)
- `audit_runner.py`
- `findings.json`
- `audit_table.csv`
- `REPORT.md`
