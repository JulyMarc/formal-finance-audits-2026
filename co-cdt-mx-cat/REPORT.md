# Independent Lean 4 Formal Specification & Live Differential Audit of Colombian CDT & Mexican CAT/Investment Calculators

**Snapshot Date (UTC):** 2026-12-14 (archived point-in-time audit)  
**Formal Verifier:** Lean 4.36.0 (pure Lean 4, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, `lake build` exit `0`)  
**Companion Study:** <https://oplomo.com/co/estudios/auditoria-calculadoras-cdt-diciembre-2026/>  
**Methodology:** Primary regulatory sources (Colombian SFC Circular Básica Jurídica / Formato 441, Estatuto Tributario Arts. 395 & 871–879, Decreto 2418 de 2013 / Decreto 1625 de 2016; Mexican Banxico Circular 21/2009) + live HTTP 200 verification of bank/comparator client-side formulas and public JSON APIs on 2026-12-14.

---

## 1. Executive Summary

Out of **10 independent external live Colombian CDT calculators** audited via live HTTP 200 fetches on **14 December 2026**:

- Only **2 / 10** (`Gerencie.com` and `Ahorrar.com.co`) match the machine-checked Lean 4 official SFC 365-day E.A. + 4% Retefuente specification to the peso (`0 COP` error).
- **8 / 10** diverge from the official 365-day E.A. + 4% Retefuente specification.
- **7 / 10** (including **3 of 4** audited SFC/SES-supervised financial institutions: Banco Finandina, Banco Unión, Credifamilia CF, and Coopetrol, plus Valiü, Comparamigo, and DecideTuBanco) produce **material peso discrepancies** ranging from **+$6,844 to +$53,778 COP** on a COP 10M CDT and **+$34,222 to +$268,892 COP** on a COP 50M CDT.
- Even the single supervised bank using a 365-day calendar basis (**Nu Colombia**) exhibits a live ceiling-rounding bug (`u(rate, 6)` defaults to `Math.ceil` while its `"DOWN"` branch silently runs `Math.round`), adding up to **+$50 COP** on COP 50M, and its sibling Cuenta Nu calculator still hardcodes the stale **2025 UVT (`49,799`)** instead of 2026 UVT (`52,374`).
- **18** additional bank/cooperative portals or backend endpoints were blocked by WAF/CAPTCHA/reCAPTCHA (including Bancolombia's reCAPTCHA-gated API, Davivienda's Incapsula WAF, BBVA's Akamai WAF, and Bancamía's Radware Captcha) and were **never bypassed** — each is logged honestly as `SKIPPED_ANTIBOT`.

---

## 2. Lean 4.36.0 Formal Specification (`formal/`)

Built in pure **Lean 4.36.0** with **zero Mathlib** and **zero `sorry`** (`formal/lakefile.toml`, `formal/lean-toolchain`). All compounding bounds are proved in exact integer (`Nat`/`Int`) arithmetic via the cross-multiplied algebraic identity:

$$(P + g)^b \cdot 10000^a \le P^b \cdot (10000 + r_{\text{bp}})^a < (P + g + 1)^b \cdot 10000^a \quad \left(\frac{a}{b} = \frac{d}{\gcd(d, B)} \Big/ \frac{B}{\gcd(d, B)}\right)$$

### Modules & Machine-Checked Theorems

| Module | Key Definitions & Certified Theorems (all verified, 0 `sorry`) |
|---|---|
| `formal/OplomoFormal/FixedPoint.lean` | Exact integer $k$-th root bisection (`rootBisect`, `rootBisect_spec`), `pow_le_pow_left_nat`, `pow_lt_pow_left_nat`, `bernoulli_nat_strict`, `amgm_step_nat`, `compound_step_strict`, `compound_mono_steps` (proving $(1 + u/m)^m < (1 + u/n)^n$ for all $0 < m < n$, $u > 0$). |
| `formal/OplomoFormal/ColombiaCDT.lean` | Official 365-day E.A. (`simulateCdtOfficial365`), commercial 360-day E.A. (`simulateCdtCommercial360`), naive linear interest (`linearGrossRound`), Retefuente 4% (`400 bp`), GMF 4×1000 (`40 bp`, `350 UVT` cliff). **10 proved theorems:** `exact_floor_unique`, `exact_floor_mono_rate`, `exact_floor_mono_principal`, `compound_eq_linear_at_full_year`, `base360_strictly_overstates_base365`, `linear_strictly_overstates_compound_subyear` (general Jensen/Bernoulli proof for all $0 < d < B$), `linear_strictly_understates_compound_superyear` ($d > B$), `retefuente_conservation`, `gmf_marked_zero_up_to_350_uvt`, `gmf_unmarked_ge_marked`. **11 `#guard` witnesses** including Credifamilia API rates and Coopetrol's COP 5M probe. |
| `formal/OplomoFormal/MexicoCAT.lean` | Banxico Circular 21/2009 discrete cashflow IRR certifier (`discountFactorFloor`/`Ceil`, `npvBounds`, `certifiesBanxicoCAT` with scale $10^9$). **3 proved theorems:** `banxico_discount_strict_mono_rate`, `banxico_bullet_one_year_exact`, `origination_fee_raises_cat`. **5 `#guard` certifications** (bullet loan, upfront origination fee raising CAT from 12.00% to 15.46%, and 12-month installment loan certifying 27.27% CAT while rejecting nominal 24.00%). |
| `formal/Main.lean` | Native executable `oplomo_verify` emitting the exact certified 24-cell reference grid (`principal × rate_bp × days`) consumed directly by `audit_runner.py`. |

### Certified Lean 4 Reference Grid Excerpt (COP 10,000,000 @ 10.00% E.A.)

| Term (days) | Official 365d Gross | Official 365d Ret (4%) | Official 365d Net | Base 360d Gross (Δ vs 365d) | Naive Linear 365d Gross (Δ vs Compound) |
|---:|---:|---:|---:|---:|---:|
| 30 | $78,645 | $3,146 | $75,499 | $79,741 (+$1,096) | $82,192 (+$3,547) |
| 90 | $237,795 | $9,512 | $228,283 | $241,137 (+$3,342) | $246,575 (+$8,780) |
| 180 | $481,244 | $19,250 | $461,994 | $488,088 (+$6,844) | $493,151 (+$11,907) |
| 360 | $985,648 | $39,426 | $946,222 | $1,000,000 (+$14,352) | $986,301 (+$653) |
| 365 | $1,000,000 | $40,000 | $960,000 | $1,014,571 (+$14,571) | $1,000,000 ($0 exact) |
| 540 | $1,514,325 | $60,573 | $1,453,752 | $1,536,897 (+$22,572) | $1,479,452 (-$34,873) |

---

## 3. Live Differential Audit — 10 External Colombian CDT Calculators (+ oPlomo Reference)

Every calculator below was fetched live (`HTTP 200`) on **2026-12-14 UTC**; its client-side formula was executed in Node.js v22 or its public JSON API was queried directly. Full 24-cell grid outputs are in `audit_table.csv` and `findings.json`.

| # | Entity / Platform | Category | Live URL & HTTP Status (UTC Fetch) | Retefuente 4% | 10M @ 10% E.A. 180d Gross Δ | 10M @ 10% E.A. 360d Gross Δ | 10M @ 10% E.A. 360d Net Δ | 50M @ 10% E.A. 360d Net Δ | Root Cause Classification |
|---|---|---|---|---|---:|---:|---:|---:|---|
| 1 | **Banco Finandina** | Banco (SFC) | `https://www.bancofinandina.com/productos/cdts/simulador-cdt` (`200`, `18:18:10Z`) | Included (4%) | +$6,846 | +$14,352 | **+$13,778** | **+$68,892** | `360_vs_365`, `nominal_6dec_rounding` |
| 2 | **Banco Unión** | Banco (SFC) | `https://www.bancounion.com/` (`200`, `18:22:36Z`) | Included (4%) | +$6,846 | +$14,355 | **+$13,781** | **+$68,905** | `360_vs_365`, `hidden_rate_offset` (`+0.0000277`) |
| 3 | **Nu Colombia (CDT Nu)** | Banco (SFC) | `https://nu.com.co/cdt/` + chunk `510-4314b7437d58d087.js` (`200`, `18:29:15Z`) | Included (4%, ceil) | +$6 | +$2 | **+$2** (max +$48) | **+$12** (max +$48) | `rounding_ceil_6dec`, `dead_down_branch` |
| 4 | **Credifamilia CF** | Compañía de Fin. (SFC) | `https://gtw.credifamilia.com/AperturaBackCdt/simuladorCDT/simular-cdt-cf` (`200`, `18:42:32Z`) | Included (4%) | +$8,206 *(12.00% live API)* | +$18,903 *(13.00% live API)* | **+$18,147** *(13.00% API)* | **+$90,733** *(13.00% API)* | `360_vs_365`, `nominal_2dec_truncation` |
| 5 | **Coopetrol (CDAT)** | Cooperativa (SES) | `https://www.coopetrol.coop/simulador-cdat/` + `cdta.js?v=29` (`200`, `18:34:57Z`) | **Buggy threshold ($0 if ≤$1,752.24/d)** | +$6,846 | +$14,352 | **+$13,778** *(5M: **+$26,889**!)* | **+$68,892** | `360_vs_365`, `missing_retefuente_below_threshold` |
| 6 | **Valiü Colombia** | Comparador CO | `https://www.valiu.com.co/calculadora-cdt` + `/_nuxt/CZihA-7Y.js` (`200`, `18:42:34Z`) | Included (4%) | +$6,844 | +$14,352 | **+$13,778** | **+$68,892** | `360_vs_365` |
| 7 | **Comparamigo CO** | Comparador CO/LatAm | `https://comparamigo.com/colombia/cdt` + `B36FceI4.js` (`200`, `18:38:58Z`) | Included (4% CO; 0% MX) | +$6,844 | +$14,352 | **+$13,778** | **+$68,892** | `360_vs_365` *(MX uses simple linear)* |
| 8 | **DecideTuBanco** | Comparador CO | `https://decidetubanco.com/simulador-cdt/` + chunks `2673`/`9472` (`200`, `18:45:10Z`) | **Omitted in headline & maturity payout** | +$6,846 | +$14,352 | **+$53,778** | **+$268,892** | `360_vs_365`, `missing_retefuente`, `factor_6dec_rounding` |
| 9 | **Gerencie.com** | Portal Tributario CO | `https://www.gerencie.com/simulador-cdt.html` (`200`, `18:22:34Z`) | Included (4%) | **$0** | **$0** | **$0** | **$0** | **`exact_match`** |
| 10 | **Ahorrar.com.co** | Comparador CO | `https://ahorrar.com.co/cdt/simulador` (`200`, `18:42:35Z`) | Included (4%) | **$0** | **$0** | **$0** | **$0** | **`exact_match`** |
| *(Ref)* | **oPlomo.com (`cdt.js`)** | Reference | `https://oplomo.com/co/cdt/` | Included (4%) | +$6,844 | +$14,352 | +$13,778 | +$68,892 | `360_vs_365_disclosed` *(matches Lean 360d to 0 COP)* |

---

## 4. Deep-Dive Bug Taxonomy

1. **Systemic 360-Day Overstatement Across 7/10 Calculators (`360_vs_365`)**  
   As machine-checked in Lean 4 theorem `base360_strictly_overstates_base365`, compounding an E.A. rate on a 360-day denominator strictly overstates yields for every positive rate and term. At 360 days and 10.00% E.A., a 360-day calculator promises `$1,000,000` gross (`$960,000` net) per COP 10M instead of the official 365-day E.A. payout of `$985,648` gross (`$946,222` net) — an **unannounced +$14,352 gross (+$13,778 net) overstatement** per COP 10M (**+$68,892 net** per COP 50M).
2. **Coopetrol's Broken 2017 UVT Savings-Account Tax Threshold (`missing_retefuente_below_threshold`)**  
   In `cdta.js?v=29`, Coopetrol checks `if ((inrperday - 1752.24) > 0)` before applying 4% Retefuente. `$1,752.24` equals `0.055 × 31,859` — the **2017 UVT** (`31,859 COP`) daily savings-account threshold (Decreto 1625 Art. 1.2.4.2.83), misapplied to CDATs (which carry 4% withholding from peso 1). Result: on a **COP 5,000,000 CDAT at 10.00% E.A. for 360 days**, Coopetrol displays **`$0` Retefuente** and `$500,000` net vs the official `$473,111` net (**+$26,889 COP overstatement**, +5.7% relative error).
3. **DecideTuBanco's Headline & Maturity Tax Omission (`missing_retefuente`)**  
   In chunk `2673-cbc4b10e22375d2b.js`, DecideTuBanco calculates `retencion` and `interesNeto`, yet computes `montoAlVencimiento = f + D` (principal + **gross** interest) and displays `interesBrutoTotal` on its main ranking cards (`"Intereses antes de retención en la fuente"`). Combined with its default `convencionDias = 360`, headline payouts overstate true net earnings by **+$53,778 COP** on COP 10M (**+$268,892 COP** on COP 50M at 360d, 10% E.A.).
4. **Credifamilia CF's 2-Decimal Nominal Truncation + 360-Day API (`nominal_2dec_truncation`)**  
   Live `POST` calls to `https://gtw.credifamilia.com/AperturaBackCdt/simuladorCDT/simular-cdt-cf` return `tasaNominal: 11.66` for 6 months at 12.00% E.A. (`2 * (1.12^0.5 - 1) = 11.6601%`) and compute `P * (11.66% / 2) = $583,000` on COP 10M vs official 365-day `$574,794` (**+$8,206**). Across its 6–24 month live schedule on COP 50M, gross overstatements span **+$41,032** (180d @ 12.00%) to **+$203,179** (720d @ 12.40%).
5. **Banco Unión's Hidden Constant Offset (`PUNTOS_ADICIONALES_EA: 0.0000277`)**  
   Banco Unión's live inline JS defines `PUNTOS_ADICIONALES_EA: 0.0000277` and adds it to `tasa` before compounding on base 360 (`var tasaEfectiva = tasa + CDT_CONFIG.PUNTOS_ADICIONALES_EA`), adding an undocumented ~`+$3` to `+$14` COP on top of its 360-day overstatement.
6. **Nu Colombia's Broken Rounding Helper (`rounding_ceil_6dec`, `dead_down_branch`)**  
   In chunk `510-4314b7437d58d087.js`, Nu's helper `u(e, t=0, a="UP")` implements `"UP" === a ? Math.ceil(e*n)/n : Math.round(e*n)/n`. Its CDT calculator calls `u((1+i)**(o/365)-1, 6)` (omitting `a`, so it **ceils** the periodic rate to 6 decimals) and `u((s+1)*r, 2, "DOWN")` (which silently runs `Math.round`, never `Math.floor`). On COP 50M this biases gross yields upward by up to **+$50 COP** (`+$48 COP` net). Its sibling Cuenta Nu savings simulator in the same chunk also still defaults `taxValueUnit` to `49799` (2025 UVT instead of 2026 UVT `52374`).

---

## 5. Mexico Live Audit & Banxico Circular 21/2009 Formal Verification

1. **Cetesdirecto Live Public JSON API (`https://www.cetesdirecto.com/calculadoras/getAjaxcalculaCetes`, HTTP 200)**  
   Queried live on MXN 10,000 across 28, 91, 182, and 365 days:
   - Gross interest matches Banxico's 360-day CETES discount-bond formula $P = 10 / (1 + r \cdot d / 360)$ to **`0.00 MXN`** across all 4 terms (`48.18`, `162.99`, `336.97`, `697.06` MXN at live rates `6.20%`, `6.45%`, `6.67%`, `6.88%`).
   - ISR withholding matches Mexico's **2026 LIF 0.90% annual rate on invested capital pro-rated on a 365-day year** (`inv * 0.009 * d / 365`) to **`0.00 MXN`** across all 4 terms (`6.90`, `22.43`, `44.85`, `89.94` MXN) — illustrating a transparent, exact mixed 360/365 government standard.
2. **CONDUSEF Ahorro e Inversión (`https://simulador.condusef.gob.mx/condusefahorro/datos.php`, HTTP 200)**  
   Verified live on MXN 10,000 for 180 days (top gain `495.19 MXN`) and 365 days (top gain `963.49 MXN`).
3. **Banxico CAT (`https://www.banxico.org.mx/CAT/Calculo_CAT.jsp`, HTTP 200) + Lean 4 Certifier**  
   Formalized Banxico Circular 21/2009's exact 365-day discrete cashflow IRR equation in `formal/OplomoFormal/MexicoCAT.lean`, proving that upfront origination fees strictly raise CAT above the nominal rate (`origination_fee_raises_cat`) and machine-checking exact CAT brackets on 1-year bullet and 12-month installment schedules.

---

## 6. Honest `SKIPPED_ANTIBOT` Log (18 Entities — Never Bypassed)

Per strict policy, zero CAPTCHAs, WAF challenges, or reCAPTCHA gates were bypassed:

| Entity | URL | Classification | Reason Observed |
|---|---|---|---|
| Bancolombia | `bancolombia.com/.../simulador-cdt` | `SKIPPED_ANTIBOT` | Backend API `/simulator-cdt/getTotalSimulation` requires `Recaptcha` header (`or-sim-cdt.js`). |
| Davivienda | `davivienda.com/.../cdt` | `SKIPPED_ANTIBOT` | Incapsula/Imperva WAF challenge (1,033B). |
| BBVA Colombia | `bbva.com.co/.../cdt/simulador.html` | `SKIPPED_ANTIBOT` | HTTP 403 Akamai/WAF block. |
| Banco de Bogotá | `bancodebogota.com/.../cdt-digital` | `SKIPPED_ANTIBOT` | HTTP 403 WAF on portal & digital JS assets. |
| Banco Caja Social | `digital.bancocajasocial.com/cdt` | `SKIPPED_ANTIBOT` | HTTP 403 WAF block. |
| Banco de Occidente | `bancodeoccidente.com.co/.../cdt` | `SKIPPED_ANTIBOT` | HTTP 403 WAF block. |
| Banco Falabella CO | `bancofalabella.com.co/cdt` | `SKIPPED_ANTIBOT` | HTTP 403 WAF block. |
| Coltefinanciera | `coltefinanciera.com.co/.../simulador-de-cdt` | `SKIPPED_ANTIBOT` | HTTP 403 WAF block. |
| Bancamía | `bancamia.com.co/productos/cdt/` | `SKIPPED_ANTIBOT` | Radware Captcha Page (hCaptcha). |
| Itaú Colombia | `banco.itau.co/web/personas/inversiones/cdt` | `SKIPPED_ANTIBOT` | HTTP 403 WAF block. |
| Banco GNB Sudameris | `gnbsudameris.com.co/.../cdt` | `SKIPPED_ANTIBOT` | HTTP 403 WAF block. |
| Banco Mundo Mujer | `bmm.com.co/cdt-progrese.html` | `SKIPPED_ANTIBOT` | HTTP 403 WAF block. |
| Banco Serfinanza | `bancoserfinanza.com/.../cdt/` | `SKIPPED_ANTIBOT` | Client-side bot challenge (`eudaEnableAgent`). |
| Banco Santander CO (App) | `cdt.santander.com.co/` | `SKIPPED_ANTIBOT` | HTTP 403 WAF block. |
| Banco Popular (API) | `cdt-api-popular.avaldigitallabs.com` | `SKIPPED_ANTIBOT` | HTTP 403 API gateway authorization block. |
| RappiPay | `rappipay.co/rappicuenta/` | `SKIPPED_ANTIBOT` | HTTP 403 WAF block. |
| Cotrafa / JFK / CFA / Fincomercio | Cooperative portals | `SKIPPED_ANTIBOT` | HTTP 403 WAF blocks. |
| MejorCDT (Bank Rates API) | `api-cdt.mejorcdt.com/bank-rates` | `SKIPPED_ANTIBOT` | HTTP 403 API key + `ACTIVE_RECAPTCHA: true`. |

---

## 7. Reproducibility

```bash
# 1. Verify Lean 4.36.0 formal proofs (zero Mathlib, zero sorry)
cd formal
lake build
lake build oplomo_verify
.lake/build/bin/oplomo_verify

# 2. Re-run full standalone differential audit against Lean ground truth
cd ..
python3 audit_runner.py
```

**Files:**
- `formal/` (`lakefile.toml`, `lean-toolchain`, `OplomoFormal.lean`, `OplomoFormal/FixedPoint.lean`, `OplomoFormal/ColombiaCDT.lean`, `OplomoFormal/MexicoCAT.lean`, `Main.lean`)
- `audit_runner.py`
- `findings.json`
- `audit_table.csv`
- `REPORT.md`
