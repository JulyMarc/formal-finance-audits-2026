# Formal Finance Audits 2026 (Lean 4)

> **Snapshot date: 14 December 2026 — archived point-in-time research release.**  
> This repository is a frozen scientific and engineering snapshot of three independent formal-verification audits conducted on **14 December 2026**. It is **not** a live regulatory tracker, carries **zero live maintenance promise**, and does **not** constitute legal, tax, or financial advice.

Three self-contained, **pure Lean 4.36.0** specifications (**zero Mathlib**, **zero external dependencies**, **zero `sorry`**, **zero custom axioms**) paired with reproducible differential audits of live consumer finance calculators and official tax jurisprudence.

---

## Summary of Findings (14 December 2026 Snapshot)

| Sub-package | Domain & Statutory Sources | Lean 4 Package | Key Audit Finding | Study Page |
|---|---|---|---|---|
| [`co-cdt-mx-cat/`](./co-cdt-mx-cat/) | **Colombia CDT & Mexico CAT** (SFC Circular Básica Jurídica / Formato 441, ET Arts. 395 & 871–879, Banxico Circular 21/2009) | `OplomoFormal` (20+ theorems & certified `#guard` witnesses + native `oplomo_verify` grid generator) | **8 / 10** live Colombian CDT calculators diverge from the official 365-day E.A. + 4% Retefuente spec (**7 / 10** by material peso amounts up to **+$268,892 COP** on COP 50M; Coopetrol omits Retefuente using a stale **2017 UVT** savings threshold; Nu Colombia has a broken `Math.ceil` / dead `"DOWN"` rounding helper). Only **2 / 10** (`Gerencie.com`, `Ahorrar.com.co`) match to the peso. | [oplomo.com study](https://oplomo.com/co/estudios/auditoria-calculadoras-cdt-diciembre-2026/) |
| [`uk-mtd-nl-box3/`](./uk-mtd-nl-box3/) | **UK Making Tax Digital & Dutch Box 3** (UK *SI 2026/336*; NL *Wet IB 2001* & *Wet tegenbewijsregeling box 3*, Hoge Raad 6 June 2024) | `TaxToolsFormal` (21 theorems, 73 compile-time `#guard` checks matching 7/7 official Belastingdienst examples & 47/47 UK MTD reference cases) | Across **12 live public calculators** (7 UK MTD + 5 NL Box 3), **7 / 12** contain outright calculation bugs (`TaxSimba` uses `>=` cliffs and ignores PAYE answers; `LandlordMTD` uses a stale £10k threshold; `VermogenBox3.nl` has 8 bugs including applying `heffingsvrij vermogen` to `werkelijk rendement`; `PensionPlanner.nl` outputs **`-€61`** negative Box 3 tax) and **12 / 12** omit mandatory statutory rules (up to **+€2,318** overstatement). | [naliev.com study](https://naliev.com/audits/uk-mtd-nl-box3-2026-12/) |
| [`sa-vat-gstc/`](./sa-vat-gstc/) | **Saudi VAT, Excise & RETT — Statute vs. GSTC Practice** (GCC VAT Agreement, VAT Law M/113, VAT IR, FATOORA, Excise IR, RETT M/84) | `SaTaxFormal` (25 theorems: 11 concrete divergence witnesses, 10 symbolic characterizations, 3 safe-harbor theorems, 1 clean-transaction soundness theorem) | Across a pre-registered random sample of **60** official GSTC decisions (`seed = 20261214`, drawn from 543 verified decisions), **30 / 60 (50.0%, 95% Wilson CI [37.7%, 62.3%])** turn on a substantive statute-vs-practice boundary cliff (Arabic-only Art. 53(5) invoices, asymmetric early-payment discounts, Art. 79 GCC 2015 anticipation cliff, pre-2026 trace-sugar 50% excise, MR 1754 developer book-entry cliff). | [vat.qa study](https://vat.qa/gcc/saudi-gstc-vat-audit-2026-12/) |

---

## Reproducing All Lean 4 Proofs & Differential Audits

All three Lean 4 projects pin `leanprover/lean4:v4.36.0` via `lean-toolchain` and build offline in seconds with **zero Mathlib** and **zero `sorry`**.

```bash
# 1. Colombia CDT & Mexico CAT formal proofs + executable grid + differential audit
cd co-cdt-mx-cat/formal && lake build && lake build oplomo_verify && cd ..
python3 audit_runner.py

# 2. UK MTD & Dutch Box 3 formal proofs + differential audit
cd ../uk-mtd-nl-box3/formal && lake build && cd ..
python3 audit_runner.py

# 3. Saudi VAT / Excise / RETT Statute-vs-GSTC formal proofs
cd ../sa-vat-gstc/formal && lake build
```

Verify zero `sorry` or custom `axiom` declarations across all Lean sources:

```bash
grep -rnE '\b(sorry|axiom)\b' co-cdt-mx-cat/formal uk-mtd-nl-box3/formal sa-vat-gstc/formal
```

---

## Methodology & Research Ethics

- **Exact Integer Arithmetic:** All Lean 4 models use exact `Nat`/`Int` fixed-point / basis-point arithmetic (zero floating-point rounding ambiguity).
- **Zero Anti-Bot Bypass:** Every WAF, CAPTCHA, reCAPTCHA, paywall, or server-only form encountered during live data collection on 14 December 2026 was respected and logged explicitly as `SKIPPED_ANTIBOT` / `SERVER_ONLY_*` / `AUTH_PAYWALL`.
- **Copyright & Privacy Hygiene:** No third-party scraped HTML/JS bundles, no raw Arabic statutory full-text dumps, no verbatim tribunal decision texts, and no taxpayer PII are included in this repository. All third-party references consist solely of analytical findings, minimal extracted formulas/parameters, official public URLs, and anonymized statistical summaries.

---

## License

MIT — see [`LICENSE`](./LICENSE).
