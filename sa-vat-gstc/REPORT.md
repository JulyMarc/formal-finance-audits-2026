# Pre-Registered Audit & Independent Lean 4 "Statute vs. GSTC Practice" Formalization (Saudi VAT, Excise & RETT)

- **Snapshot Date:** 2026-12-14 (archived point-in-time research study)
- **Companion Study:** <https://vat.qa/gcc/saudi-gstc-vat-audit-2026-12/>
- **Corpus Summary:** `543` official GSTC decisions spanning `2020-01-22` to `2026-11-15` (`380` TVAC + `163` TVDR), cross-referenced against `16` official Saudi/GCC tax acts (`805` versioned articles).
- **Pre-Registered Random Sample:** `n = 60` decisions drawn via `random.Random(20261214).sample(all_543_ordered_by_decision_id, 60)` — every single decision reviewed directly from the official Arabic text (including full appellate tails for multi-tier 2026 decisions).
- **Pre-Registered Gate:** `Cat A strict >= 10.0%` → **PASS**; `< 10.0%` → **FAIL**.
- **Privacy & Copyright Note:** This public release contains only the Lean 4 formal specification and proofs (`formal/`), aggregate cluster statistics (`corpus_543_clusters.json`), and an anonymized analytical summary of the 60-decision sample (`sample_60_summary.json`). Zero raw Arabic statute full-text dumps, zero verbatim decision texts, and zero taxpayer PII are included.

---

## 1. Executive Verdict on Pre-Registered Audit: **PASS**

| Metric | Count | % | 95% Wilson CI | Gate (`>= 10%`) |
|---|---:|---:|---:|:---:|
| **Cat A (Strict — All 60 GSTC Decisions)** | **30 / 60** | **50.00%** | **[37.74%, 62.26%]** | **PASS (5.0× gate)** |
| **Cat A (Strict — VAT-Only Sensitivity, of 60)** | **25 / 60** | **41.67%** | **[30.06%, 54.27%]** | **PASS (4.2× gate)** |
| **Cat A (Strict — VAT-Only, of 54 VAT cases)** | **25 / 54** | **46.30%** | **[33.69%, 59.39%]** | **PASS (4.6× gate)** |
| **Cat C (Mixed Procedural + Substantive / Summary)** | **4 / 60** | **6.67%** | **[2.62%, 15.93%]** | Reported separately |
| **Cat A + Cat C (Combined Substantive Signal)** | **34 / 60** | **56.67%** | **[44.10%, 68.43%]** | — |
| **Cat B (Pure Procedural / Compliance / Factual Audit)** | **26 / 60** | **43.33%** | **[31.57%, 55.90%]** | — |

### Honesty & Auditability Controls Applied
1. **Strict Anti-Inflation Discipline:** Pure factual/document-completeness audit disputes (`gstc-tvac-v-161717-2022`, `gstc-tvac-v-135754-2022`), pure penalty-amnesty waivers (`gstc-tvdr-vd-2021-636`), bank-guarantee procedural remands (`#18`, `#24`), portal-glitch remands (`#08`, `#47`), ≤50,000 SAR finality dismissals (`#06`, `#27`, `#50`, `#60`), strike-offs/settlements (`#03`, `#29`, `#32`, `#52`), and time-bar dismissals (`#11`, `#15`, `#16`, `#23`, `#41`, `#54`, `#58`, `#59`) were ALL strictly classified as **Cat B (26/60 = 43.33%)**.
2. **No Silent Lumping of Cat C:** Four cases combining procedural/estoppel grounds or summary TVAC affirmances without full reasoning (`gstc-tvac-v-161216-2022`, `gstc-tvac-v-239176-2024`, `gstc-tvac-v-163219-2022`, `gstc-tvac-va-2026-272677`) were isolated in **Cat C (4/60 = 6.67%)** and excluded from `Cat A strict`.
3. **Full Reading Caught Two Data Hazards:**
   - Four 2026 GSTC decisions (`#28`, `#34`, `#37`, `#49`) bundle BOTH the lower TVDR ruling and the reversing TVAC appellate judgment in one document; reading the full appellate operative section captured the true binding TVAC holding in all four.
   - Several 2021 TVDR time-bar dismissals (`#15`, `#23`, `#59`) had misleading automated outcome labels despite the operative clause dismissing the claim formally for missing the statutory deadline (correctly classified as **Cat B**).
4. **Domain Representativeness Check (`n = 60` vs. `N = 543`):**
   - Full corpus (`N = 543`): **VAT `510` (93.9%)**, **RETT `17` (3.1%)**, **Excise `16` (2.9%)**.
   - Random sample (`n = 60`): **VAT `54` (90.0%)**, **Excise `4` (6.7%)**, **RETT `2` (3.3%)**.

Anonymized per-decision classifications are stored in `sample_60_summary.json` and corpus-wide cluster statistics in `corpus_543_clusters.json`.

---

## 2. Top Empirically Dominant Saudi Tax Boundary Clusters (`n = 60` & `N = 543`)

| # | Empirical Boundary Cluster | Sample Cat A (`n=60`) | Corpus Scan (`N=543`, non-excl.) | Core Statute-vs-Practice Divergence | Verified Sample `decision_id`s |
|---:|---|---:|---:|---|---|
| **1** | **Input VAT Formal Invoice & Customer Boundaries** (`GCC Art. 48`, `VAT IR Art. 49(7), 53(5)`, `FATOORA`) | 4 (+1 Cat C) | 73 (13.4%) | English-only invoices, non-exact CR name, or post-FATOORA handwritten invoices → **100% input VAT disallowed**. Conversely, MoC branch conversion cures TIN mismatch, and invoice-named motor insurer IS the taxable customer for out-of-network repairs (ZATCA Guide cannot retroactively narrow rights). | `gstc-tvdr-vtr-2021-241`, `gstc-tvdr-vtr-2021-243`, `gstc-tvac-v-143157-2022`, `gstc-tvac-vt-2025-268967` (+`gstc-tvac-vt-2025-273235`) |
| **2** | **Credit Notes, Sales Returns & Early-Payment Cash Discounts** (`GCC Art. 47`, `VAT IR Art. 40, 54`) | 5 | 51 (9.4%) | (a) Early-payment cash discounts force **mandatory buyer input-VAT reduction even when supplier reported 100% gross output VAT without issuing a CN**; (b) SAR 15M sales returns disallowed without Art. 54 CN; (c) pre-invoice hospital cancellations & medical insurer rejections are NOT Art. 40 adjustments. | `gstc-tvac-v-239685-2024`, `gstc-tvac-v-239682-2024`, `gstc-tvac-v-152406-2022`, `gstc-tvac-v-175007-2023`, `gstc-tvac-v-174997-2023` |
| **3** | **Real Estate VAT, Developer Refunds (`MR 1754`) & First-Home (`A/86`)** (`VAT IR Art. 70(14)`, `A/86 §8`) | 3 | 39 (7.2%) | (a) Royal Order A/86 First-Home bearing does **NOT** exempt seller from declaring 15% output VAT to ZATCA; (b) MR 1754 §§3,5 denies developer refund for mandatory municipal kindergarten/road outside licensed project books; (c) developer off-plan delay crossing 2018-01-01 shifts statutory consumer VAT back onto developer as contractual damages. | `gstc-tvac-v-133667-2022`, `gstc-tvac-v-234130-2024`, `gstc-tvac-v-239149-2024` |
| **4** | **Transitional Pre-VAT Contracts & Anticipation Cliffs** (`VAT IR Art. 79(3)`, `GCC Art. 5`) | 3 | 32 (5.9%) | Literal Art. 79(3)(a) says "contract before 30 May 2017 → 0%", BUT TVAC ruled contracts signed **after the 9–10 Dec 2015 GCC 36th Summit** *anticipated VAT* (and require written Art. 79(3)(c) customer certificates) → standard rate. Also: pre-2018 tickets for 2018/19 flights & 2021 usufruct recognition remain taxable. | `gstc-tvac-va-2021-74`, `gstc-tvac-v-136254-2022`, `gstc-tvac-vt-2026-274597` |
| **5** | **Time of Supply: IFRS Unbilled Revenue vs. Art. 20 Continuous Supply & Possession** (`GCC Art. 23`, `VAT IR Art. 20`) | 3 (+1 Cat C) | 22 (4.1%) | (a) IFRS accrued unbilled revenue on milestone contracts is **NOT** an Art. 20 continuous supply (TVAC cancelled ZATCA's assessments); (b) constructive possession of leased equipment triggers VAT even with **zero invoices issued**; (c) MOJ deed transfer date governs real estate time of supply. | `gstc-tvac-v-242143-2024-`, `gstc-tvac-v-242159-2024-`, `gstc-tvac-va-2021-147` (+`gstc-tvac-v-133667-2022`) |
| **6** | **Scope Boundaries: Out-of-Scope Damages, Principal vs. Agent & Deemed Supply** (`GCC Art. 1`, `M/113 Art. 2`, `VAT IR Art. 14`) | 4 | 17 (3.1%) | (a) Failing cumulative ZATCA Agents Guide criteria explodes VAT base from commission to **100% gross value** (while unpublished evasion penalty schedule is capped at Art. 40 1× minimum); (b) <24h ticket cancellation fees are **Out-of-Scope liquidated damages**; (c) clearing accounts ≠ supply, whereas free VIP bank perks = deemed supply. | `gstc-tvac-vt-2025-273235`, `gstc-tvac-v-246194-2024`, `gstc-tvac-v-246190-2024`, `gstc-tvac-v-232623-2024` |
| **7** | **RETT Valuation, Chained-Deed Form & M/84 Non-Retroactivity** (`MR 712 Art. 6(2)`, `M/84`) | 2 | 17 (3.1%) | (a) MOJ Real Estate Exchange neighborhood average price is **NOT** property-specific fair market value under MR 712 Art. 6(2); (b) 0–4 day intermediary deed transfers are taxed deed-by-deed (2.5× tax), but Royal Decree M/84 (2025-04-10) penalties cannot apply retroactively to 2022 transfers. | `gstc-tvac-va-2026-277920`, `gstc-tvac-va-2026-280772` |
| **8** | **Excise 50% Sweetened-Beverage Trace-Sugar Cliff, Eligible-Person Refunds (`Art. 71-72`) & Retroactive Registration** | 6 (3 Excise + 2 Refund + 1 Reg) | 29 combined | (a) Pre-2026 Excise IR Art. 2(1) taxes **any** added glucose at **50%** despite SFDA/GSO 2233 `<0.5g/100g = zero` rule until ZATCA Res. 06-06-25 (`2026-01-01`), and Customs release doesn't bar reassessment; (b) Art. 71–72 refunds (SAR 1.84M & SAR 14.49M) denied when registration occurred in following year; (c) retroactive 2018-01-01 VAT registration entitles lessor to recover pre-certificate lease VAT. | `gstc-tvac-va-2026-281631`, `gstc-tvac-va-2026-282159`, `gstc-tvac-va-2026-272911`, `gstc-tvac-v-246746-2024`, `gstc-tvac-v-246744-2024`, `gstc-tvac-v-234242-2024` |

---

## 3. Independent Pure Lean 4.36.0 Formal Module (`formal/`)

We built a standalone, **zero-Mathlib** Lean 4.36.0 verification library (`SaTaxFormal`) contrasting `naiveStatuteEval` against `gstcPracticeEval`:

- `formal/lean-toolchain`: `leanprover/lean4:v4.36.0`
- `formal/lakefile.toml`: Pure Lean 4 library `SaTaxFormal` (zero external packages)
- `formal/SaTaxFormal/Statute.lean`: Exact integer SAR transaction model (`VatTx`, `VatAssessment`, `statutoryVatRate`, `naiveStatuteEval`) covering all 8 empirically observed archetypes
- `formal/SaTaxFormal/GstcPractice.lean`: Judicial-practice predicates (`gstcInputInvoiceValid`, `gstcSalesReturnAllowed`, `gstcArt79ZeroRatingValid`, `gstcDeveloperRefundValid`, `gstcEligiblePersonRefundValid`, `gstcExciseSweetenedTaxable`), `gstcPracticeEval`, and `cleanTransaction`
- `formal/SaTaxFormal/DivergenceProofs.lean`: **25 machine-checked theorems (0 `sorry`, 0 custom axioms, 0 warnings)**

### Verified Lean 4 Divergence Witness Map

| Witness Theorem (`DivergenceProofs.lean`) | Empirical GSTC Decision(s) | Statutory Basis | Naive SAR | GSTC SAR | Proven Delta (SAR) |
|---|---|---|---:|---:|---:|
| `witness_inputVat_art53_english_name_trap` | `gstc-tvdr-vtr-2021-241`, `gstc-tvdr-vtr-2021-243` | `sa-vat-ir:49(7)`, `53(5)` | `-50,000` | `0` | **`+50,000`** |
| `witness_inputVat_fatoora_handwritten_trap` | `gstc-tvac-vt-2025-273235` | `sa-einvoicing-reg`, `sa-vat-ir:53` | `-4,995` | `0` | **`+4,995`** |
| `witness_earlyPaymentDiscount_asymmetric_trap` | `gstc-tvac-v-239685-2024`, `gstc-tvac-v-239682-2024` | `gcc-vat-agreement:47`, `sa-vat-ir:40(1)(c),(3),(6)` | `-3,000,000` | `-2,460,000` | **`+540,000`** |
| `witness_salesReturn_missing_art54_creditNote` | `gstc-tvac-v-152406-2022` | `sa-vat-ir:40`, `54` | `0` | `750,000` | **`+750,000`** |
| `witness_transitional_art79_gcc2015_anticipation_cliff` | `gstc-tvac-va-2021-74`, `gstc-tvac-v-136254-2022` | `sa-vat-ir:79(3)`, GCC 36th Summit | `0` | `200,000` | **`+200,000`** |
| `witness_firstHome_a86_seller_output_trap` | `gstc-tvac-v-133667-2022` | Royal Order `A/86 §8`, `gcc-vat-agreement:23` | `0` | `120,000` | **`+120,000`** |
| `witness_developerRefund_mr1754_book_entry_cliff` | `gstc-tvac-v-234130-2024` | `sa-vat-ir:70(14)`, `MR 1754 §§3,5` | `-300,000` | `0` | **`+300,000`** |
| `witness_intermediary_principal_gross_base_cliff` | `gstc-tvac-vt-2025-273235` | `gcc-vat-agreement:1`, `sa-vat-ir:14` | `52,500` | `1,050,000` | **`+997,500`** |
| `witness_eligiblePerson_refund_regDate_cliff` | `gstc-tvac-v-246746-2024`, `gstc-tvac-v-246744-2024` | `sa-vat-ir:71(1)`, `72(1)` | `-1,800,000` | `0` | **`+1,800,000`** |
| `witness_excise_traceGlucose_pre2026_cliff` | `gstc-tvac-va-2026-281631`, `282159`, `272911` | `sa-excise-ir:2(1)`, `3(4)`, `GSO 2233` | `0` | `117,000` | **`+117,000`** |
| `witness_uninvoicedLease_constructivePossession_cliff` | `gstc-tvac-va-2021-147` | `gcc-vat-agreement:23`, `sa-vat-ir:20` | `0` | `100,000` | **`+100,000`** |

In addition to the 11 concrete witnesses, `DivergenceProofs.lean` proves:
- **10 General Predicate Characterization Theorems** (`gen_*`) giving exact symbolic divergence formulas for arbitrary transactions;
- **3 Taxpayer-Protective Safe-Harbor Theorems** (`safeHarbor_branchConversion_cures_tin_mismatch`, `safeHarbor_insurerRejection_no_art54_needed`, `safeHarbor_unbilledIfRsAccrual_zero_vat`);
- **1 Master Agreement Theorem** (`cleanTransaction_exact_agreement`: `cleanTransaction tx → gstcPracticeEval tx = naiveStatuteEval tx`), verified via `#print axioms` to use ONLY standard Lean core axioms (ZERO `sorryAx`).

---

## 4. Reproducibility

```bash
cd formal
lake build
```

**Files:**
- `formal/` (`lakefile.toml`, `lean-toolchain`, `SaTaxFormal.lean`, `SaTaxFormal/Statute.lean`, `SaTaxFormal/GstcPractice.lean`, `SaTaxFormal/DivergenceProofs.lean`)
- `corpus_543_clusters.json`
- `sample_60_summary.json`
- `REPORT.md`
