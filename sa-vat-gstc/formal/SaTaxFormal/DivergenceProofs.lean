import SaTaxFormal.Statute
import SaTaxFormal.GstcPractice

/-!
# SaTaxFormal.DivergenceProofs

Machine-checked Lean 4.36.0 proofs (ZERO Mathlib, ZERO `sorry`) establishing:

1. **Concrete Witness Theorems** (11 witnesses across all 8 empirically dominant
   Saudi tax boundary clusters from `sample_60_summary.json`, seed = 20261214), each
   proving `naiveStatuteEval w ≠ gstcPracticeEval w` and exact positive SAR tax
   delta `(gstcPracticeEval w).netTaxSar - (naiveStatuteEval w).netTaxSar > 0`.
2. **General Predicate Characterization Theorems** (9 theorems) giving the exact
   symbolic conditions and SAR tax divergence formulas for arbitrary transactions.
3. **Taxpayer-Protective Boundary Theorems** (3 theorems) formalizing the exact
   safe-harbor boundaries upheld by GSTC TVAC in favor of taxpayers.
4. **Master Soundness / Agreement Theorem** proving that on every trap-free
   transaction (`cleanTransaction tx`), `gstcPracticeEval tx = naiveStatuteEval tx`.

Every theorem cites verified official GSTC `decision_id`(s) and statutory article(s).
-/

namespace SaTaxFormal

/-- Tax delta in SAR imposed by GSTC judicial practice relative to a naive
    statute-only evaluator. Positive means GSTC requires strictly more net tax
    (or strictly less refund) than the literal statutory formula. -/
def taxDeltaSar (tx : VatTx) : Int :=
  (gstcPracticeEval tx).netTaxSar - (naiveStatuteEval tx).netTaxSar

/-! ## Section 1: Concrete Witness Divergence Theorems -/

/-- **Witness 1 (Input VAT — Art. 53(5) Arabic & Exact CR Legal Name Trap).**
    - Verified GSTC decisions: `gstc-tvdr-vtr-2021-241`, `gstc-tvdr-vtr-2021-243`
    - Statutes: `gcc-vat-agreement` Art. 48; `sa-vat-law-m113` Art. 22(6), 23;
      `sa-vat-ir` Art. 49(7), Art. 53(5)
    - Facts: Aviation services firm paid SAR 1,000,000 (Oct 2019, 5% VAT = SAR 50,000)
      on English-only airline tickets not bearing its exact Commercial Register name.
      Literal deduction = SAR 50,000; GSTC practice = SAR 0 (delta = +50,000 SAR). -/
def txWitnessArt53EnglishName : VatTx :=
  { kind := .standardDomestic
    txDate := 20191015
    grossAmountSar := 0
    inputPurchaseSar := 1000000
    invoiceInArabic := false
    exactCrNameMatch := false
    branchConversionDocumented := false }

theorem witness_inputVat_art53_english_name_trap :
    naiveStatuteEval txWitnessArt53EnglishName ≠ gstcPracticeEval txWitnessArt53EnglishName ∧
    taxDeltaSar txWitnessArt53EnglishName = 50000 ∧
    taxDeltaSar txWitnessArt53EnglishName > 0 := by
  decide

/-- **Witness 2 (Input VAT — FATOORA Phase 1 Handwritten Invoice Disallowance).**
    - Verified GSTC decision: `gstc-tvac-vt-2025-273235`
    - Statutes: `sa-einvoicing-reg` (Board Res. 2-6-20, effective 2021-12-04);
      `sa-vat-ir` Art. 49(7), Art. 53
    - Facts: Q1 2022 handwritten purchase invoices of SAR 33,300 (15% VAT = SAR 4,995)
      disallowed post-FATOORA Phase 1. Delta = +4,995 SAR. -/
def txWitnessFatooraHandwritten : VatTx :=
  { kind := .standardDomestic
    txDate := 20220215
    inputPurchaseSar := 33300
    invoiceInArabic := true
    exactCrNameMatch := true
    isHandwrittenInvoice := true }

theorem witness_inputVat_fatoora_handwritten_trap :
    naiveStatuteEval txWitnessFatooraHandwritten ≠ gstcPracticeEval txWitnessFatooraHandwritten ∧
    taxDeltaSar txWitnessFatooraHandwritten = 4995 ∧
    taxDeltaSar txWitnessFatooraHandwritten > 0 := by
  decide

/-- **Witness 3 (Early-Payment Cash Discount — Asymmetric Buyer Input VAT Cut).**
    - Verified GSTC decisions: `gstc-tvac-v-239685-2024`, `gstc-tvac-v-239682-2024`
    - Statutes: `gcc-vat-agreement` Art. 47; `sa-vat-ir` Art. 40(1)(c), (3), (6)
    - Facts: Dec 2020 purchases of SAR 20,000,000 with SAR 3,600,000 early-payment
      cash discounts where suppliers declared 100% gross output VAT and issued NO
      credit notes. TVAC forced buyer to cut input VAT by 15% of discount = SAR 540,000. -/
def txWitnessEarlyPaymentDiscount : VatTx :=
  { kind := .standardDomestic
    txDate := 20201215
    inputPurchaseSar := 20000000
    earlyPaymentDiscountSar := 3600000
    supplierIssuedCreditNote := false }

theorem witness_earlyPaymentDiscount_asymmetric_trap :
    naiveStatuteEval txWitnessEarlyPaymentDiscount ≠ gstcPracticeEval txWitnessEarlyPaymentDiscount ∧
    taxDeltaSar txWitnessEarlyPaymentDiscount = 540000 ∧
    taxDeltaSar txWitnessEarlyPaymentDiscount > 0 := by
  decide

/-- **Witness 4 (Sales Returns Disallowed Without Art. 54 Credit Note).**
    - Verified GSTC decision: `gstc-tvac-v-152406-2022`
    - Statutes: `sa-vat-ir` Art. 40, Art. 54
    - Facts: Q4 2018 taxpayer declared SAR 15,000,000 standard-rated sales (5%) and
      SAR 15,000,000 sales returns without issuing compliant Art. 54 credit notes.
      TVAC reversed TVDR and disallowed the entire SAR 15M return (delta = +750,000 SAR). -/
def txWitnessSalesReturnNoCreditNote : VatTx :=
  { kind := .standardDomestic
    txDate := 20181215
    grossAmountSar := 15000000
    salesReturnSar := 15000000
    hasArt54CreditNote := false
    isPreInvoiceCancelOrInsurerRejection := false }

theorem witness_salesReturn_missing_art54_creditNote :
    naiveStatuteEval txWitnessSalesReturnNoCreditNote ≠ gstcPracticeEval txWitnessSalesReturnNoCreditNote ∧
    taxDeltaSar txWitnessSalesReturnNoCreditNote = 750000 ∧
    taxDeltaSar txWitnessSalesReturnNoCreditNote > 0 := by
  decide

/-- **Witness 5 (Transitional Art. 79(3) — Post-GCC-2015-Summit VAT Anticipation Cliff).**
    - Verified GSTC decisions: `gstc-tvac-va-2021-74`, `gstc-tvac-v-136254-2022`
    - Statutes: `sa-vat-ir` Art. 79(3); `gcc-vat-agreement` Art. 1; GCC 36th Summit
      Decision (Riyadh 9-10 Dec 2015)
    - Facts: Contract signed on 2016-06-01 (BEFORE literal Art. 79(3)(a) cutoff
      2017-05-30, but AFTER GCC 36th Summit 2015-12-10) for SAR 4,000,000 billed in
      Nov 2018 (5%). Naive reading = 0 SAR; TVAC held VAT was anticipated → 200,000 SAR. -/
def txWitnessArt79AnticipationCliff : VatTx :=
  { kind := .transitionalPreMay2017
    txDate := 20181115
    contractDate := 20160601
    grossAmountSar := 4000000
    customerFullDeductionEligible := true
    hasWrittenCustomerCertificate := true }

theorem witness_transitional_art79_gcc2015_anticipation_cliff :
    naiveStatuteEval txWitnessArt79AnticipationCliff ≠ gstcPracticeEval txWitnessArt79AnticipationCliff ∧
    taxDeltaSar txWitnessArt79AnticipationCliff = 200000 ∧
    taxDeltaSar txWitnessArt79AnticipationCliff > 0 := by
  decide

/-- **Witness 6 (First-Home Royal Order A/86 — Seller Output VAT Declaration Trap).**
    - Verified GSTC decision: `gstc-tvac-v-133667-2022`
    - Statutes: Royal Order A/86 §8 (18/04/1439H); `gcc-vat-agreement` Art. 23(1)-(2)
    - Facts: Q3 2020 residential first-home sale of SAR 800,000 transferred via MOJ
      title deed. Seller omitted output VAT assuming State exemption; TVAC ruled A/86
      shifts bearing on behalf of buyer ONLY — seller MUST declare 15% = SAR 120,000
      to ZATCA and separately seek reimbursement from Ministry of Housing. -/
def txWitnessFirstHomeA86 : VatTx :=
  { kind := .firstHomeCitizenSale
    txDate := 20200815
    grossAmountSar := 800000
    mojDeedTransferred := true }

theorem witness_firstHome_a86_seller_output_trap :
    naiveStatuteEval txWitnessFirstHomeA86 ≠ gstcPracticeEval txWitnessFirstHomeA86 ∧
    taxDeltaSar txWitnessFirstHomeA86 = 120000 ∧
    taxDeltaSar txWitnessFirstHomeA86 > 0 := by
  decide

/-- **Witness 7 (Real Estate Developer Refund — Art. 70(14) & MR 1754 Book-Entry Cliff).**
    - Verified GSTC decision: `gstc-tvac-v-234130-2024`
    - Statutes: `sa-vat-ir` Art. 70(14); Ministerial Resolution 1754 §§3, 5 (30/11/2020)
    - Facts: Licensed developer incurred SAR 2,000,000 (15% VAT = SAR 300,000) in Q3 2021
      building a municipally mandated kindergarten/road outside qualifying project
      accounts. Naive refund = -300,000 SAR; GSTC practice = 0 SAR (delta = +300,000 SAR). -/
def txWitnessDeveloperMr1754 : VatTx :=
  { kind := .developerProjectInput
    txDate := 20210815
    inputPurchaseSar := 2000000
    bookedInLicensedProjectAccounts := false
    compliantWithPeriodEdition := true }

theorem witness_developerRefund_mr1754_book_entry_cliff :
    naiveStatuteEval txWitnessDeveloperMr1754 ≠ gstcPracticeEval txWitnessDeveloperMr1754 ∧
    taxDeltaSar txWitnessDeveloperMr1754 = 300000 ∧
    taxDeltaSar txWitnessDeveloperMr1754 > 0 := by
  decide

/-- **Witness 8 (Principal vs Disclosed Agent — Gross-Base Explosion Cliff).**
    - Verified GSTC decision: `gstc-tvac-vt-2025-273235`
    - Statutes: `gcc-vat-agreement` Art. 1; `sa-vat-law-m113` Art. 2; `sa-vat-ir` Art. 14;
      ZATCA Agents Guide
    - Facts: Q1 2022 watch/gold intermediary sold SAR 7,000,000 gross for SAR 350,000
      commission (5%), failing cumulative ZATCA Agents Guide criteria. Naive VAT on
      commission = SAR 52,500; GSTC gross-base VAT = SAR 1,050,000 (delta = +997,500 SAR). -/
def txWitnessPrincipalVsAgent : VatTx :=
  { kind := .intermediaryBrokerage
    txDate := 20220215
    grossAmountSar := 7000000
    commissionSar := 350000
    meetsZatcaAgentGuideCriteria := false }

theorem witness_intermediary_principal_gross_base_cliff :
    naiveStatuteEval txWitnessPrincipalVsAgent ≠ gstcPracticeEval txWitnessPrincipalVsAgent ∧
    taxDeltaSar txWitnessPrincipalVsAgent = 997500 ∧
    taxDeltaSar txWitnessPrincipalVsAgent > 0 := by
  decide

/-- **Witness 9 (Eligible Person VAT Refund — Art. 71-72 Registration-Date Cliff).**
    - Verified GSTC decisions: `gstc-tvac-v-246746-2024`, `gstc-tvac-v-246744-2024`
    - Statutes: `sa-vat-ir` Art. 71(1), Art. 72(1)
    - Facts: Non-resident / eligible entity incurred SAR 12,000,000 taxable expenses in
      FY 2023 (15% VAT = SAR 1,800,000), obtained Eligible Person approval on 2024-06-03,
      and filed by email on 2024-06-27 (portal icon missing). GSTC denied full SAR 1.8M refund. -/
def txWitnessEligiblePersonRefund : VatTx :=
  { kind := .eligiblePersonRefund
    txDate := 20231215
    inputPurchaseSar := 12000000
    approvedBeforePeriodEnd := false
    filedViaPortalBeforeDeadline := false }

theorem witness_eligiblePerson_refund_regDate_cliff :
    naiveStatuteEval txWitnessEligiblePersonRefund ≠ gstcPracticeEval txWitnessEligiblePersonRefund ∧
    taxDeltaSar txWitnessEligiblePersonRefund = 1800000 ∧
    taxDeltaSar txWitnessEligiblePersonRefund > 0 := by
  decide

/-- **Witness 10 (Excise 50% Sweetened Beverages — Pre-2026 Trace-Glucose Cliff).**
    - Verified GSTC decisions: `gstc-tvac-va-2026-281631`, `gstc-tvac-va-2026-282159`,
      `gstc-tvac-va-2026-272911`
    - Statutes: `sa-excise-ir` Art. 2(1), Art. 3(4), Art. 17(4)-(5);
      SFDA/GSO 2233 §11/4/4; ZATCA Board Res. 06-06-25 (effective 2026-01-01)
    - Facts: Aug 2023 import of SAR 234,000 coffee containing glucose syrup as carrier
      with 0.4g/100g total sugars (`< 0.5g` = zero under SFDA/GSO 2233), released by
      Customs without excise. TVAC reversed TVDR and assessed 50% excise = SAR 117,000. -/
def txWitnessExciseTraceGlucose : VatTx :=
  { kind := .exciseSweetenedImport
    txDate := 20230815
    grossAmountSar := 234000
    hasAddedGlucoseOrSugar := true
    sugarTenthsGramPer100g := 4
    customsReleasedWithoutExcise := true }

theorem witness_excise_traceGlucose_pre2026_cliff :
    naiveStatuteEval txWitnessExciseTraceGlucose ≠ gstcPracticeEval txWitnessExciseTraceGlucose ∧
    taxDeltaSar txWitnessExciseTraceGlucose = 117000 ∧
    taxDeltaSar txWitnessExciseTraceGlucose > 0 := by
  decide

/-- **Witness 11 (Time of Supply — Constructive Possession Without Invoice).**
    - Verified GSTC decision: `gstc-tvac-va-2021-147`
    - Statutes: `gcc-vat-agreement` Art. 23(1)-(2); `sa-vat-ir` Art. 20
    - Facts: Equipment lessor issued zero invoices and collected zero cash in 2018
      (5% VAT), but client letter proved equipment remained under lessee's possession
      and accrued lease revenue appeared on financial statements (SAR 2,000,000 → +100,000 SAR). -/
def txWitnessConstructivePossession : VatTx :=
  { kind := .uninvoicedLeaseOrAccrual
    txDate := 20181215
    grossAmountSar := 2000000
    invoiceIssued := false
    paymentReceived := false
    customerHasConstructivePossession := true }

theorem witness_uninvoicedLease_constructivePossession_cliff :
    naiveStatuteEval txWitnessConstructivePossession ≠ gstcPracticeEval txWitnessConstructivePossession ∧
    taxDeltaSar txWitnessConstructivePossession = 100000 ∧
    taxDeltaSar txWitnessConstructivePossession > 0 := by
  decide

/-! ## Section 2: General Predicate Characterization Theorems -/

/-- **General Theorem 1 (Input VAT Formal Defect Divergence — Art. 53(5) / FATOORA).**
    For any standard domestic transaction with compliant sales returns and positive
    input VAT (`pctOf tx.inputPurchaseSar (statutoryVatRate tx.txDate) > 0`),
    if `gstcInputInvoiceValid tx = false` (English-only, non-exact CR name without
    branch conversion, or handwritten post-FATOORA Phase 1) and no supplier credit
    note was issued, then GSTC practice diverges strictly from literal statute by
    the full disallowed input VAT.
    Cited: `gstc-tvdr-vtr-2021-241`, `gstc-tvdr-vtr-2021-243`, `gstc-tvac-vt-2025-273235`. -/
theorem gen_inputVat_formal_defect_divergence (tx : VatTx)
    (hKind : tx.kind = .standardDomestic)
    (hRetOk : gstcSalesReturnAllowed tx = true)
    (hNoSupCN : tx.supplierIssuedCreditNote = false)
    (hBadInv : gstcInputInvoiceValid tx = false)
    (hPosInput : pctOf tx.inputPurchaseSar (statutoryVatRate tx.txDate) > 0) :
    taxDeltaSar tx = pctOf tx.inputPurchaseSar (statutoryVatRate tx.txDate) ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hRetOk, hNoSupCN, hBadInv]
  simp only [↓reduceIte, Bool.false_eq_true]
  constructor
  · omega
  · intro hEq
    have hNet := congrArg VatAssessment.netTaxSar hEq
    dsimp only at hNet
    omega

/-- **General Theorem 2 (Early-Payment Cash Discount Asymmetric Divergence — Art. 40 & GCC Art. 47).**
    For any standard domestic transaction with valid invoice and valid returns where
    the supplier issued NO credit note (`supplierIssuedCreditNote = false`), GSTC
    practice forces the buyer to reduce input VAT by the discount VAT, diverging
    whenever `pctOf (inputPurchaseSar - earlyPaymentDiscountSar) rate < pctOf inputPurchaseSar rate`.
    Cited: `gstc-tvac-v-239685-2024`, `gstc-tvac-v-239682-2024`. -/
theorem gen_earlyPaymentDiscount_divergence (tx : VatTx)
    (hKind : tx.kind = .standardDomestic)
    (hRetOk : gstcSalesReturnAllowed tx = true)
    (hInvOk : gstcInputInvoiceValid tx = true)
    (hNoSupCN : tx.supplierIssuedCreditNote = false)
    (hStrict : pctOf (tx.inputPurchaseSar - tx.earlyPaymentDiscountSar) (statutoryVatRate tx.txDate) <
               pctOf tx.inputPurchaseSar (statutoryVatRate tx.txDate)) :
    taxDeltaSar tx =
      pctOf tx.inputPurchaseSar (statutoryVatRate tx.txDate) -
      pctOf (tx.inputPurchaseSar - tx.earlyPaymentDiscountSar) (statutoryVatRate tx.txDate) ∧
    taxDeltaSar tx > 0 ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hRetOk, hInvOk, hNoSupCN]
  simp only [↓reduceIte, Bool.false_eq_true]
  refine ⟨by omega, by omega, ?_⟩
  intro hEq
  have hNet := congrArg VatAssessment.netTaxSar hEq
  dsimp only at hNet
  omega

/-- **General Theorem 3 (Uncredited Sales Returns Divergence — Art. 40 & Art. 54).**
    When a standard domestic seller reports sales returns without an Art. 54 credit
    note (and not a pre-invoice cancellation / insurer rejection), while input VAT is
    unaffected, GSTC practice disallows the return and increases output VAT to full gross.
    Cited: `gstc-tvac-v-152406-2022`. -/
theorem gen_salesReturn_no_creditNote_divergence (tx : VatTx)
    (hKind : tx.kind = .standardDomestic)
    (hInvOk : gstcInputInvoiceValid tx = true)
    (hZeroDisc : tx.earlyPaymentDiscountSar = 0)
    (hNoCN : gstcSalesReturnAllowed tx = false)
    (hStrict : pctOf (tx.grossAmountSar - tx.salesReturnSar) (statutoryVatRate tx.txDate) <
               pctOf tx.grossAmountSar (statutoryVatRate tx.txDate)) :
    taxDeltaSar tx =
      pctOf tx.grossAmountSar (statutoryVatRate tx.txDate) -
      pctOf (tx.grossAmountSar - tx.salesReturnSar) (statutoryVatRate tx.txDate) ∧
    taxDeltaSar tx > 0 ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hInvOk, hNoCN, hZeroDisc]
  simp only [↓reduceIte, Bool.false_eq_true, Int.sub_zero]
  cases tx.supplierIssuedCreditNote <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
  · refine ⟨by omega, by omega, ?_⟩
    intro hEq
    have hNet := congrArg VatAssessment.netTaxSar hEq
    dsimp only at hNet
    omega

/-- **General Theorem 4 (Art. 79(3) Transitional Window Cliff — GCC 2015 Summit vs 30 May 2017).**
    For ANY transitional contract signed strictly between the GCC 36th Summit
    (`2015-12-10`) and the literal Art. 79(3)(a) date (`2017-05-30`) with a
    full-deduction customer (OR any pre-May-2017 contract lacking a written customer
    certificate) and positive statutory VAT, literal statute predicts 0% VAT while
    GSTC practice imposes full statutory VAT (`pctOf grossAmountSar rate`).
    Cited: `gstc-tvac-va-2021-74`, `gstc-tvac-v-136254-2022`. -/
theorem gen_transitional_art79_cliff (tx : VatTx)
    (hKind : tx.kind = .transitionalPreMay2017)
    (hBeforeMay2017 : tx.contractDate < dateArt79ContractCut)
    (hCustElig : tx.customerFullDeductionEligible = true)
    (hTrap : tx.contractDate > dateGccSummit2015 ∨ tx.hasWrittenCustomerCertificate = false)
    (hPosTax : pctOf tx.grossAmountSar (statutoryVatRate tx.txDate) > 0) :
    taxDeltaSar tx = pctOf tx.grossAmountSar (statutoryVatRate tx.txDate) ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  have hGstcFalse : gstcArt79ZeroRatingValid tx = false := by
    unfold gstcArt79ZeroRatingValid
    rcases hTrap with hAfter | hNoCert
    · have hLe : decide (tx.contractDate ≤ dateGccSummit2015) = false := by
        simp [Nat.not_le.mpr hAfter]
      simp [hLe]
    · simp [hNoCert]
  have hNaiveTrue : (decide (tx.contractDate < dateArt79ContractCut) && tx.customerFullDeductionEligible) = true := by
    simp [hBeforeMay2017, hCustElig]
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hGstcFalse, hNaiveTrue]
  simp only [↓reduceIte, Bool.false_eq_true]
  constructor
  · omega
  · intro hEq
    have hNet := congrArg VatAssessment.netTaxSar hEq
    dsimp only at hNet
    omega

/-- **General Theorem 5 (First-Home Royal Order A/86 — MOJ Deed Transfer Trigger).**
    For ANY first-home sale under Royal Order A/86 where MOJ deed transfer has
    occurred and statutory VAT is positive, seller MUST declare full VAT to ZATCA
    rather than 0.
    Cited: `gstc-tvac-v-133667-2022`. -/
theorem gen_firstHome_a86_divergence (tx : VatTx)
    (hKind : tx.kind = .firstHomeCitizenSale)
    (hDeed : tx.mojDeedTransferred = true)
    (hPosTax : pctOf tx.grossAmountSar (statutoryVatRate tx.txDate) > 0) :
    taxDeltaSar tx = pctOf tx.grossAmountSar (statutoryVatRate tx.txDate) ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hDeed]
  simp only [↓reduceIte]
  constructor
  · omega
  · intro hEq
    have hNet := congrArg VatAssessment.netTaxSar hEq
    dsimp only at hNet
    omega

/-- **General Theorem 6 (Real Estate Developer Refund — MR 1754 Book/Period Cliff).**
    For ANY developer refund claim failing either licensed-project account booking
    or period-edition compliance under MR 1754 §§3, 5 with positive input VAT, GSTC
    disallows the entire refund.
    Cited: `gstc-tvac-v-234130-2024`. -/
theorem gen_developerRefund_mr1754_divergence (tx : VatTx)
    (hKind : tx.kind = .developerProjectInput)
    (hFail : tx.bookedInLicensedProjectAccounts = false ∨ tx.compliantWithPeriodEdition = false)
    (hPosInput : pctOf tx.inputPurchaseSar (statutoryVatRate tx.txDate) > 0) :
    taxDeltaSar tx = pctOf tx.inputPurchaseSar (statutoryVatRate tx.txDate) ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  have hInv : gstcDeveloperRefundValid tx = false := by
    unfold gstcDeveloperRefundValid
    rcases hFail with h1 | h2
    · simp [h1]
    · simp [h2]
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hInv]
  simp only [↓reduceIte, Bool.false_eq_true]
  constructor
  · omega
  · intro hEq
    have hNet := congrArg VatAssessment.netTaxSar hEq
    dsimp only at hNet
    omega

/-- **General Theorem 7 (Principal vs Disclosed Agent — Gross Base Explosion).**
    For ANY intermediary brokerage transaction failing cumulative ZATCA Agents
    Guide criteria where VAT on gross exceeds VAT on commission, GSTC taxes the
    full gross transaction value rather than brokerage commission.
    Cited: `gstc-tvac-vt-2025-273235`. -/
theorem gen_principal_vs_agent_divergence (tx : VatTx)
    (hKind : tx.kind = .intermediaryBrokerage)
    (hNotAgent : tx.meetsZatcaAgentGuideCriteria = false)
    (hStrict : pctOf tx.commissionSar (statutoryVatRate tx.txDate) <
               pctOf tx.grossAmountSar (statutoryVatRate tx.txDate)) :
    taxDeltaSar tx =
      pctOf tx.grossAmountSar (statutoryVatRate tx.txDate) -
      pctOf tx.commissionSar (statutoryVatRate tx.txDate) ∧
    taxDeltaSar tx > 0 ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hNotAgent]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨by omega, by omega, ?_⟩
  intro hEq
  have hNet := congrArg VatAssessment.netTaxSar hEq
  dsimp only at hNet
  omega

/-- **General Theorem 8 (Excise 50% Sweetened Beverages — Pre-2026 Trace-Sugar / Post-Clearance Cliff).**
    For ANY pre-2026 sweetened-beverage import (`txDate < 20260101`) containing added
    glucose/sugar where EITHER sugar content is below the SFDA/GSO 2233 `<0.5g/100g`
    zero-rounding threshold OR Customs initially released the goods without excise,
    naive food-standards/customs evaluation yields 0 while GSTC imposes 50% excise.
    Cited: `gstc-tvac-va-2026-281631`, `gstc-tvac-va-2026-282159`, `gstc-tvac-va-2026-272911`. -/
theorem gen_excise_pre2026_trace_or_clearance_divergence (tx : VatTx)
    (hKind : tx.kind = .exciseSweetenedImport)
    (hPre2026 : tx.txDate < dateExciseSugarTiers)
    (hAdded : tx.hasAddedGlucoseOrSugar = true)
    (hNaiveZero : tx.sugarTenthsGramPer100g < 5 ∨ tx.customsReleasedWithoutExcise = true)
    (hPosExcise : pctOf tx.grossAmountSar 50 > 0) :
    taxDeltaSar tx = pctOf tx.grossAmountSar 50 ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  have hGstcTrue : gstcExciseSweetenedTaxable tx = true := by
    unfold gstcExciseSweetenedTaxable
    simp [hPre2026, hAdded]
  have hNaiveCondFalse :
      (tx.hasAddedGlucoseOrSugar && decide (tx.sugarTenthsGramPer100g ≥ 5) && !tx.customsReleasedWithoutExcise) = false := by
    rcases hNaiveZero with hLow | hRel
    · have hGe : decide (tx.sugarTenthsGramPer100g ≥ 5) = false := by
        simp [Nat.not_le.mpr hLow]
      simp [hGe]
    · simp [hRel]
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hGstcTrue, hNaiveCondFalse]
  simp only [↓reduceIte, Bool.false_eq_true]
  constructor
  · omega
  · intro hEq
    have hNet := congrArg VatAssessment.netTaxSar hEq
    dsimp only at hNet
    omega

/-- **General Theorem 9 (Time of Supply — Constructive Possession Without Invoice).**
    For ANY uninvoiced, unpaid lease where the lessee retains constructive possession
    and statutory VAT is positive, GSTC practice accelerates tax due date ahead of
    invoice/payment under GCC Art. 23 & VAT IR Art. 20.
    Cited: `gstc-tvac-va-2021-147`. -/
theorem gen_constructivePossession_divergence (tx : VatTx)
    (hKind : tx.kind = .uninvoicedLeaseOrAccrual)
    (hNoInv : tx.invoiceIssued = false)
    (hNoPay : tx.paymentReceived = false)
    (hPoss : tx.customerHasConstructivePossession = true)
    (hPosTax : pctOf tx.grossAmountSar (statutoryVatRate tx.txDate) > 0) :
    taxDeltaSar tx = pctOf tx.grossAmountSar (statutoryVatRate tx.txDate) ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hNoInv, hNoPay, hPoss]
  simp only [Bool.false_or, Bool.or_true, ↓reduceIte, Bool.false_eq_true]
  constructor
  · omega
  · intro hEq
    have hNet := congrArg VatAssessment.netTaxSar hEq
    dsimp only at hNet
    omega

/-- **General Theorem 10 (Eligible Person Refund — Art. 71-72 Registration/Portal Cliff).**
    For ANY non-resident / eligible-person refund claim failing either pre-period
    registration approval or portal deadline filing with positive input VAT, GSTC
    disallows the full refund.
    Cited: `gstc-tvac-v-246746-2024`, `gstc-tvac-v-246744-2024`. -/
theorem gen_eligiblePerson_refund_divergence (tx : VatTx)
    (hKind : tx.kind = .eligiblePersonRefund)
    (hFail : tx.approvedBeforePeriodEnd = false ∨ tx.filedViaPortalBeforeDeadline = false)
    (hPosInput : pctOf tx.inputPurchaseSar (statutoryVatRate tx.txDate) > 0) :
    taxDeltaSar tx = pctOf tx.inputPurchaseSar (statutoryVatRate tx.txDate) ∧
    naiveStatuteEval tx ≠ gstcPracticeEval tx := by
  have hInv : gstcEligiblePersonRefundValid tx = false := by
    unfold gstcEligiblePersonRefundValid
    rcases hFail with h1 | h2
    · simp [h1]
    · simp [h2]
  unfold taxDeltaSar gstcPracticeEval naiveStatuteEval mkAssessment
  rw [hKind, hInv]
  simp only [↓reduceIte, Bool.false_eq_true]
  constructor
  · omega
  · intro hEq
    have hNet := congrArg VatAssessment.netTaxSar hEq
    dsimp only at hNet
    omega

/-! ## Section 3: Taxpayer-Protective Safe-Harbor Theorems -/

/-- **Safe-Harbor Theorem 1 (Documented MoC Branch Conversion Cures Invoice TIN/Name Mismatch).**
    Even when `exactCrNameMatch = false`, Ministry of Commerce proof that the prior
    sole proprietorship converted into a branch and cancelled its old TIN preserves
    input VAT deductibility under GSTC TVAC practice (for Arabic, FATOORA-compliant invoices).
    Cited: `gstc-tvac-v-143157-2022`. -/
theorem safeHarbor_branchConversion_cures_tin_mismatch (tx : VatTx)
    (hArabic : tx.invoiceInArabic = true)
    (hBranch : tx.branchConversionDocumented = true)
    (hFatoora : tx.txDate < dateFatooraPhase1 ∨ tx.isHandwrittenInvoice = false) :
    gstcInputInvoiceValid tx = true := by
  unfold gstcInputInvoiceValid
  rcases hFatoora with hPre | hNotHand
  · simp [hArabic, hBranch, hPre]
  · simp [hArabic, hBranch, hNotHand]

/-- **Safe-Harbor Theorem 2 (Pre-Invoice Cancellations & Medical Insurer Rejections).**
    Cancelled pre-invoice hospital admission orders and medical insurance claim
    rejections/settlements do NOT require Art. 54 credit notes to reduce taxable sales.
    Cited: `gstc-tvac-v-175007-2023`, `gstc-tvac-v-174997-2023`. -/
theorem safeHarbor_insurerRejection_no_art54_needed (tx : VatTx)
    (hRej : tx.isPreInvoiceCancelOrInsurerRejection = true) :
    gstcSalesReturnAllowed tx = true := by
  unfold gstcSalesReturnAllowed
  simp [hRej]

/-- **Safe-Harbor Theorem 3 (Pure IFRS Unbilled Revenue Accruals ≠ Continuous Supply).**
    When no invoice was issued, no payment received, and no constructive possession
    transferred, pure IFRS revenue-matching accruals incur 0 SAR VAT in GSTC practice.
    Cited: `gstc-tvac-v-242143-2024-`, `gstc-tvac-v-242159-2024-`. -/
theorem safeHarbor_unbilledIfRsAccrual_zero_vat (tx : VatTx)
    (hKind : tx.kind = .uninvoicedLeaseOrAccrual)
    (hNoInv : tx.invoiceIssued = false)
    (hNoPay : tx.paymentReceived = false)
    (hNoPoss : tx.customerHasConstructivePossession = false) :
    gstcPracticeEval tx = mkAssessment 0 0 := by
  unfold gstcPracticeEval
  rw [hKind, hNoInv, hNoPay, hNoPoss]
  rfl

/-! ## Section 4: Master Soundness / Agreement Theorem -/

/-- **Master Agreement Theorem:**
    Whenever a Saudi tax transaction satisfies `cleanTransaction tx` (none of the 8
    empirically observed GSTC boundary traps fire), `gstcPracticeEval tx` agrees
    *identically* with `naiveStatuteEval tx` (zero SAR divergence). -/
theorem cleanTransaction_exact_agreement (tx : VatTx) (hClean : cleanTransaction tx) :
    gstcPracticeEval tx = naiveStatuteEval tx := by
  cases hK : tx.kind with
  | standardDomestic =>
    unfold cleanTransaction at hClean
    rw [hK] at hClean
    rcases hClean with ⟨hInv, hRet, hDisc⟩
    unfold gstcPracticeEval naiveStatuteEval
    rw [hK, hInv, hRet]
    simp only [↓reduceIte]
    rcases hDisc with hCN | hZero
    · rw [hCN]; simp
    · rw [hZero]; simp
  | transitionalPreMay2017 =>
    unfold cleanTransaction at hClean
    rw [hK] at hClean
    unfold gstcPracticeEval naiveStatuteEval
    rw [hK]
    by_cases hG : gstcArt79ZeroRatingValid tx = true
    · have hN : tx.contractDate < dateArt79ContractCut ∧ tx.customerFullDeductionEligible = true :=
        hClean.mpr hG
      simp [hG, hN.1, hN.2]
    · have hGFalse : gstcArt79ZeroRatingValid tx = false := Bool.eq_false_iff.mpr hG
      have hNFalse : ¬(tx.contractDate < dateArt79ContractCut ∧ tx.customerFullDeductionEligible = true) :=
        fun h => hG (hClean.mp h)
      have hBoolFalse : (decide (tx.contractDate < dateArt79ContractCut) && tx.customerFullDeductionEligible) = false := by
        cases h1 : decide (tx.contractDate < dateArt79ContractCut) <;> cases h2 : tx.customerFullDeductionEligible
        · rfl
        · rfl
        · rfl
        · exfalso
          exact hNFalse ⟨of_decide_eq_true h1, h2⟩
      simp [hGFalse, hBoolFalse]
  | firstHomeCitizenSale =>
    unfold cleanTransaction at hClean
    rw [hK] at hClean
    unfold gstcPracticeEval naiveStatuteEval
    rw [hK, hClean]
    simp
  | developerProjectInput =>
    unfold cleanTransaction at hClean
    rw [hK] at hClean
    unfold gstcPracticeEval naiveStatuteEval
    rw [hK, hClean]
    simp
  | intermediaryBrokerage =>
    unfold cleanTransaction at hClean
    rw [hK] at hClean
    unfold gstcPracticeEval naiveStatuteEval
    rw [hK, hClean]
    simp
  | eligiblePersonRefund =>
    unfold cleanTransaction at hClean
    rw [hK] at hClean
    unfold gstcPracticeEval naiveStatuteEval
    rw [hK, hClean]
    simp
  | exciseSweetenedImport =>
    unfold cleanTransaction at hClean
    rw [hK] at hClean
    unfold gstcPracticeEval naiveStatuteEval
    rw [hK]
    by_cases hG : gstcExciseSweetenedTaxable tx = true
    · have hN := hClean.mpr hG
      simp [hG, hN.1, hN.2.1, hN.2.2]
    · have hGFalse : gstcExciseSweetenedTaxable tx = false := Bool.eq_false_iff.mpr hG
      have hNFalse : ¬(tx.hasAddedGlucoseOrSugar = true ∧ tx.sugarTenthsGramPer100g ≥ 5 ∧ tx.customsReleasedWithoutExcise = false) :=
        fun h => hG (hClean.mp h)
      have hBoolFalse : (tx.hasAddedGlucoseOrSugar && decide (tx.sugarTenthsGramPer100g ≥ 5) && !tx.customsReleasedWithoutExcise) = false := by
        cases h1 : tx.hasAddedGlucoseOrSugar <;> cases h2 : decide (tx.sugarTenthsGramPer100g ≥ 5) <;> cases h3 : tx.customsReleasedWithoutExcise
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exfalso; exact hNFalse ⟨h1, of_decide_eq_true h2, h3⟩
        · rfl
      simp [hGFalse, hBoolFalse]
  | uninvoicedLeaseOrAccrual =>
    unfold cleanTransaction at hClean
    rw [hK] at hClean
    unfold gstcPracticeEval naiveStatuteEval
    rw [hK]
    rcases hClean with hNoPoss | hInv | hPay
    · simp [hNoPoss]
    · simp [hInv]
    · simp [hPay]

end SaTaxFormal
