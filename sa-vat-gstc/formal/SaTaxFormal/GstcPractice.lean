import SaTaxFormal.Statute

/-!
# SaTaxFormal.GstcPractice

Empirically verified GSTC (TVDR / TVAC) judicial-practice evaluator
(`gstcPracticeEval`), encoding the exact sub-regulatory conditions, evidentiary
traps, and temporal cliffs observed across our pre-registered 60-decision audit
(`sample_60_summary.json`, seed = 20261214) of 543 official GSTC decisions.

Every predicate below maps directly to verified official GSTC decision IDs.
-/

namespace SaTaxFormal

/-- Predicate 1: Input VAT formal invoice compliance in GSTC practice.
    - VAT IR Art. 53(5) & Art. 49(7): Invoice MUST be in Arabic and match the
      exact Commercial Register legal name (unless cured by documented Ministry
      of Commerce sole-proprietorship-to-branch conversion + old TIN cancellation).
    - FATOORA Phase 1 (`2021-12-04`): Handwritten purchase invoices are disallowed
      for tax periods on or after `dateFatooraPhase1`.
    Cited decisions: `gstc-tvdr-vtr-2021-241`, `gstc-tvdr-vtr-2021-243`,
    `gstc-tvac-v-143157-2022`, `gstc-tvac-vt-2025-273235`. -/
def gstcInputInvoiceValid (tx : VatTx) : Bool :=
  let nameOk := tx.exactCrNameMatch || tx.branchConversionDocumented
  let fatooraOk := (tx.txDate < dateFatooraPhase1) || !tx.isHandwrittenInvoice
  tx.invoiceInArabic && nameOk && fatooraOk

/-- Predicate 2: Post-supply sales return deductibility in GSTC practice.
    - VAT IR Art. 40 & Art. 54: Sales returns reduce output VAT ONLY if supported
      by a compliant Art. 54 credit note — EXCEPT pre-invoice cancelled orders
      or medical insurer claim rejections, which are not Art. 40 adjustments.
    Cited decisions: `gstc-tvac-v-152406-2022`, `gstc-tvac-v-175007-2023`,
    `gstc-tvac-v-174997-2023`. -/
def gstcSalesReturnAllowed (tx : VatTx) : Bool :=
  tx.hasArt54CreditNote || tx.isPreInvoiceCancelOrInsurerRejection

/-- Predicate 3: Art. 79(3) transitional 0% eligibility in GSTC practice.
    - Beyond literal `contractDate < 2017-05-30`, TVAC ruled in
      `gstc-tvac-va-2021-74` that contracts concluded AFTER the GCC Supreme
      Council 36th Summit (9-10 Dec 2015, `dateGccSummit2015`) already
      anticipated VAT and therefore FAIL Art. 79(3) zero-rating.
    - Furthermore, Art. 79(3)(c) strictly requires a written customer
      deductibility certificate (`gstc-tvac-v-136254-2022`). -/
def gstcArt79ZeroRatingValid (tx : VatTx) : Bool :=
  tx.contractDate <= dateGccSummit2015 &&
  tx.contractDate < dateArt79ContractCut &&
  tx.customerFullDeductionEligible &&
  tx.hasWrittenCustomerCertificate

/-- Predicate 4: Licensed real estate developer VAT refund eligibility under
    Art. 70(14) VAT IR & Ministerial Resolution 1754 §§3, 5.
    - Refund requires BOTH that the VAT-incurred real estate asset is booked
      within the licensed project's statutory accounts AND compliance with the
      rule edition active for that specific tax period (no cross-period /
      retroactive carryover).
    Cited decision: `gstc-tvac-v-234130-2024`. -/
def gstcDeveloperRefundValid (tx : VatTx) : Bool :=
  tx.bookedInLicensedProjectAccounts && tx.compliantWithPeriodEdition

/-- Predicate 5: Eligible Person VAT refund eligibility under Art. 71(1) & 72(1) VAT IR.
    - GSTC upheld denial of multi-million SAR prior-year refunds when eligible
      person registration occurred only in the following year and portal filing
      failed, rejecting the argument that substantive eligibility predates
      registration.
    Cited decisions: `gstc-tvac-v-246746-2024`, `gstc-tvac-v-246744-2024`. -/
def gstcEligiblePersonRefundValid (tx : VatTx) : Bool :=
  tx.approvedBeforePeriodEnd && tx.filedViaPortalBeforeDeadline

/-- Predicate 6: Pre-2026 sweetened-beverage 50% Excise Tax liability in GSTC practice.
    - Under Excise IR Art. 2(1) & Art. 3(4) prior to ZATCA Board Resolution
      06-06-25 (`2026-01-01`), ANY added glucose/sugar triggers 50% excise
      regardless of SFDA/GSO 2233 §11/4/4 `<0.5g/100g = zero` nutrition rounding.
    - Customs release without reservation does NOT bar post-clearance reassessment
      under Excise IR Art. 17(4)-(5) & GCC Customs Law Art. 176(2).
    Cited decisions: `gstc-tvac-va-2026-281631`, `gstc-tvac-va-2026-282159`,
    `gstc-tvac-va-2026-272911`. -/
def gstcExciseSweetenedTaxable (tx : VatTx) : Bool :=
  if tx.txDate < dateExciseSugarTiers then
    tx.hasAddedGlucoseOrSugar
  else
    tx.hasAddedGlucoseOrSugar && tx.sugarTenthsGramPer100g >= 5

/-- GSTC judicial-practice evaluator incorporating all 8 empirically observed
    Saudi tax boundary overrides from `sample_60.json`. -/
def gstcPracticeEval (tx : VatTx) : VatAssessment :=
  let rate := statutoryVatRate tx.txDate
  match tx.kind with
  | .standardDomestic =>
    -- Output VAT: sales returns allowed ONLY if Art. 54 CN or pre-invoice/insurer rejection
    let allowedReturn := if gstcSalesReturnAllowed tx then tx.salesReturnSar else 0
    let outTax := pctOf (tx.grossAmountSar - allowedReturn) rate
    -- Input VAT:
    -- (a) Disallowed entirely if invoice fails Art. 53(5)/FATOORA (`gstcInputInvoiceValid`)
    -- (b) Mandatory downward reduction for early-payment cash discounts under
    --     GCC Art. 47 & VAT IR Art. 40(1)(c),(3),(6) EVEN IF supplier issued no CN!
    --     (Cited: `gstc-tvac-v-239685-2024`, `gstc-tvac-v-239682-2024`)
    let dedInput :=
      if gstcInputInvoiceValid tx then
        pctOf (tx.inputPurchaseSar - tx.earlyPaymentDiscountSar) rate
      else
        0
    mkAssessment outTax dedInput
  | .transitionalPreMay2017 =>
    if gstcArt79ZeroRatingValid tx then
      mkAssessment 0 0
    else
      mkAssessment (pctOf tx.grossAmountSar rate) 0
  | .firstHomeCitizenSale =>
    -- Royal Order A/86 §8 & GCC Art. 23(1)-(2): State bears VAT on behalf of buyer,
    -- NOT seller. Upon MOJ title-deed transfer, seller MUST declare full VAT to ZATCA
    -- and seek reimbursement separately from Ministry of Housing.
    -- Cited: `gstc-tvac-v-133667-2022`.
    if tx.mojDeedTransferred then
      mkAssessment (pctOf tx.grossAmountSar rate) 0
    else
      mkAssessment 0 0
  | .developerProjectInput =>
    if gstcDeveloperRefundValid tx then
      mkAssessment 0 (pctOf tx.inputPurchaseSar rate)
    else
      mkAssessment 0 0
  | .intermediaryBrokerage =>
    -- Principal vs disclosed agent boundary: failing cumulative ZATCA Agents Guide
    -- criteria shifts VAT base from commission to 100% gross sales value!
    -- Cited: `gstc-tvac-vt-2025-273235` (vs `gstc-tvac-v-246190-2024`).
    if tx.meetsZatcaAgentGuideCriteria then
      mkAssessment (pctOf tx.commissionSar rate) 0
    else
      mkAssessment (pctOf tx.grossAmountSar rate) 0
  | .eligiblePersonRefund =>
    if gstcEligiblePersonRefundValid tx then
      mkAssessment 0 (pctOf tx.inputPurchaseSar rate)
    else
      mkAssessment 0 0
  | .exciseSweetenedImport =>
    if gstcExciseSweetenedTaxable tx then
      mkAssessment (pctOf tx.grossAmountSar 50) 0
    else
      mkAssessment 0 0
  | .uninvoicedLeaseOrAccrual =>
    -- GCC Art. 23(1)-(2) & VAT IR Art. 20: constructive possession by lessee
    -- triggers VAT even with zero invoices issued (`gstc-tvac-va-2021-147`),
    -- whereas pure IFRS unbilled accruals without possession do NOT
    -- (`gstc-tvac-v-242143-2024-`, `gstc-tvac-v-242159-2024-`).
    if tx.invoiceIssued || tx.paymentReceived || tx.customerHasConstructivePossession then
      mkAssessment (pctOf tx.grossAmountSar rate) 0
    else
      mkAssessment 0 0

/-- A transaction is "trap-free" (`cleanTransaction`) when none of the 8 empirically
    observed GSTC boundary traps fire. Used to prove exact agreement between
    `naiveStatuteEval` and `gstcPracticeEval` on clean transactions. -/
def cleanTransaction (tx : VatTx) : Prop :=
  match tx.kind with
  | .standardDomestic =>
    gstcInputInvoiceValid tx = true ∧
    gstcSalesReturnAllowed tx = true ∧
    (tx.supplierIssuedCreditNote = true ∨ tx.earlyPaymentDiscountSar = 0)
  | .transitionalPreMay2017 =>
    (tx.contractDate < dateArt79ContractCut ∧ tx.customerFullDeductionEligible = true) ↔
    gstcArt79ZeroRatingValid tx = true
  | .firstHomeCitizenSale =>
    tx.mojDeedTransferred = false
  | .developerProjectInput =>
    gstcDeveloperRefundValid tx = true
  | .intermediaryBrokerage =>
    tx.meetsZatcaAgentGuideCriteria = true
  | .eligiblePersonRefund =>
    gstcEligiblePersonRefundValid tx = true
  | .exciseSweetenedImport =>
    (tx.hasAddedGlucoseOrSugar = true ∧ tx.sugarTenthsGramPer100g >= 5 ∧ tx.customsReleasedWithoutExcise = false) ↔
    gstcExciseSweetenedTaxable tx = true
  | .uninvoicedLeaseOrAccrual =>
    tx.customerHasConstructivePossession = false ∨ tx.invoiceIssued = true ∨ tx.paymentReceived = true

end SaTaxFormal
