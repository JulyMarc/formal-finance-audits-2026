/-!
# SaTaxFormal.Statute

Literal / naive statutory evaluator (`naiveStatuteEval`) for Saudi VAT,
Excise, and Real Estate transactions modeled directly from official Saudi/GCC statutes:

- `gcc-vat-agreement` (Unified VAT Agreement for the GCC, signed 27/11/2016)
- `sa-vat-law-m113` (Value Added Tax Law, Royal Decree M/113, 02/11/1438H)
- `sa-vat-ir` (VAT Implementing Regulations, Board Res. 3839, as amended)
- `sa-einvoicing-reg` (E-Invoicing Regulation / FATOORA, Board Res. 2-6-20)
- `sa-excise-law` & `sa-excise-ir` (Excise Tax Law M/86 & IR)
- Royal Order A/638 (15% VAT rate effective 2020-07-01)
- Royal Order A/86 (First-Home State VAT-bearing)

All monetary amounts are exact integers in Saudi Riyals (`Int`).
Dates are encoded as `Nat` in `YYYYMMDD` format.
-/

namespace SaTaxFormal

/-- Key statutory cliff dates encoded as `YYYYMMDD`. -/
def dateGccSummit2015      : Nat := 20151210  -- GCC 36th Summit (Riyadh 9-10 Dec 2015)
def dateArt79ContractCut   : Nat := 20170530  -- VAT IR Art. 79(3)(a) cutoff (30 May 2017)
def dateVatEffective       : Nat := 20180101  -- VAT Law M/113 effective date (1 Jan 2018)
def dateVatRate15Effective : Nat := 20200701  -- Royal Order A/638 15% VAT effective (1 Jul 2020)
def dateFatooraPhase1      : Nat := 20211204  -- FATOORA Phase 1 effective (4 Dec 2021)
def dateExciseSugarTiers   : Nat := 20260101  -- ZATCA Board Res. 06-06-25 tiered sugar excise (1 Jan 2026)

/-- Standard Saudi VAT statutory rate (percent) by transaction date:
    0% before 2018-01-01, 5% from 2018-01-01 to 2020-06-30, 15% from 2020-07-01
    (Royal Decree M/113 Art. 2; Royal Order A/638). -/
def statutoryVatRate (txDate : Nat) : Int :=
  if txDate < dateVatEffective then 0
  else if txDate < dateVatRate15Effective then 5
  else 15

/-- Exact integer percentage computation in SAR (`amount * pct / 100`). -/
def pctOf (amount : Int) (pct : Int) : Int :=
  (amount * pct) / 100

/-- Eight empirically dominant Saudi tax transaction archetypes discovered in the
    Step 1 pre-registered audit (`sample_60.json`, seed = 20261214, N = 543 corpus). -/
inductive SupplyKind where
  /-- Standard domestic taxable sales and/or business input purchases
      (GCC Art. 47-48; VAT IR Art. 40, 49, 53, 54; FATOORA Phase 1). -/
  | standardDomestic
  /-- Transitional contract signed before 30 May 2017 claiming 0% VAT
      (VAT IR Art. 79(3)). -/
  | transitionalPreMay2017
  /-- First-home residential sale to a Saudi citizen covered by Royal Order A/86 §8. -/
  | firstHomeCitizenSale
  /-- Licensed real-estate developer input VAT refund claim
      (VAT IR Art. 70(14); Ministerial Resolution 1754 §§3, 5). -/
  | developerProjectInput
  /-- Intermediary / brokerage transaction (principal vs disclosed agent boundary;
      GCC Art. 1; VAT Law Art. 2; VAT IR Art. 14). -/
  | intermediaryBrokerage
  /-- Non-resident / Eligible Person VAT refund claim
      (VAT IR Art. 71(1) & Art. 72(1)). -/
  | eligiblePersonRefund
  /-- Sweetened beverage import subject to 50% Excise Tax boundary
      (Excise IR Art. 2(1) & Art. 3(4); SFDA/GSO 2233 §11/4/4; Res. 06-06-25). -/
  | exciseSweetenedImport
  /-- Uninvoiced equipment lease / unbilled milestone accrual
      (GCC Art. 23(1)-(3); VAT IR Art. 20(1)-(3)). -/
  | uninvoicedLeaseOrAccrual
  deriving DecidableEq, Repr

/-- Structured representation of a Saudi tax transaction with both statutory fields
    and the empirically observed sub-regulatory / evidentiary predicates. -/
structure VatTx where
  kind                                    : SupplyKind
  txDate                                  : Nat
  contractDate                            : Nat := 20160101
  grossAmountSar                          : Int := 0
  commissionSar                           : Int := 0
  salesReturnSar                          : Int := 0
  inputPurchaseSar                        : Int := 0
  earlyPaymentDiscountSar                 : Int := 0
  -- Input invoice compliance predicates (VAT IR Art. 49(7), 53(5); FATOORA)
  invoiceInArabic                         : Bool := true
  exactCrNameMatch                        : Bool := true
  branchConversionDocumented              : Bool := false
  isHandwrittenInvoice                    : Bool := false
  -- Post-supply adjustment predicates (VAT IR Art. 40, 54; GCC Art. 47)
  hasArt54CreditNote                      : Bool := true
  isPreInvoiceCancelOrInsurerRejection    : Bool := false
  supplierIssuedCreditNote                : Bool := false
  -- Transitional Art. 79(3) predicates
  customerFullDeductionEligible           : Bool := true
  hasWrittenCustomerCertificate           : Bool := true
  -- First-home Royal Order A/86 predicate
  mojDeedTransferred                      : Bool := true
  -- Real estate developer refund MR 1754 predicates (VAT IR Art. 70(14))
  bookedInLicensedProjectAccounts         : Bool := true
  compliantWithPeriodEdition              : Bool := true
  -- Principal vs disclosed agent predicate (ZATCA Agents Guide)
  meetsZatcaAgentGuideCriteria            : Bool := true
  -- Eligible person refund predicates (VAT IR Art. 71-72)
  approvedBeforePeriodEnd                 : Bool := true
  filedViaPortalBeforeDeadline            : Bool := true
  -- Excise sweetened beverage predicates (Excise IR Art. 2(1), 3(4); GSO 2233)
  hasAddedGlucoseOrSugar                  : Bool := false
  /-- Total sugar content in tenths of a gram per 100g (e.g. `4` = 0.4g/100g < 0.5g). -/
  sugarTenthsGramPer100g                  : Nat := 0
  customsReleasedWithoutExcise            : Bool := false
  -- Time of supply predicates (GCC Art. 23; VAT IR Art. 20)
  invoiceIssued                           : Bool := false
  paymentReceived                         : Bool := false
  customerHasConstructivePossession       : Bool := false
  deriving DecidableEq, Repr

/-- Output of a tax evaluator: output tax, deductible/refundable input tax,
    and net tax payable (negative = net refund). -/
structure VatAssessment where
  outputTaxSar       : Int
  deductibleInputSar : Int
  netTaxSar          : Int
  deriving DecidableEq, Repr

/-- Helper constructor ensuring `netTaxSar = outputTaxSar - deductibleInputSar`. -/
def mkAssessment (outTax dedInput : Int) : VatAssessment :=
  { outputTaxSar := outTax
    deductibleInputSar := dedInput
    netTaxSar := outTax - dedInput }

/-- Literal / naive statute-only evaluator:
    Applies headline statutory rates, exemptions, and deductions without the
    empirically observed GSTC sub-regulatory cliffs, evidentiary traps, or
    judicial glosses. -/
def naiveStatuteEval (tx : VatTx) : VatAssessment :=
  let rate := statutoryVatRate tx.txDate
  match tx.kind with
  | .standardDomestic =>
    -- Literal reading: net sales = gross - returns; full commercial input VAT deductible
    -- (ignoring Art. 53(5) Arabic/exact-CR formal traps, post-FATOORA handwritten ban,
    --  Art. 54 credit-note formality, and buyer input adjustment when supplier issued no CN).
    let netSales := tx.grossAmountSar - tx.salesReturnSar
    let outTax := pctOf netSales rate
    let dedInput :=
      if tx.supplierIssuedCreditNote then
        pctOf (tx.inputPurchaseSar - tx.earlyPaymentDiscountSar) rate
      else
        pctOf tx.inputPurchaseSar rate
    mkAssessment outTax dedInput
  | .transitionalPreMay2017 =>
    -- Literal reading of Art. 79(3)(a)-(b): contract before 2017-05-30 with
    -- full-deduction customer qualifies for 0% VAT (ignoring GCC 2015 Summit
    -- anticipation cliff and written-certificate requirement).
    if tx.contractDate < dateArt79ContractCut && tx.customerFullDeductionEligible then
      mkAssessment 0 0
    else
      mkAssessment (pctOf tx.grossAmountSar rate) 0
  | .firstHomeCitizenSale =>
    -- Naive reading of Royal Order A/86: "State bears VAT on first home"
    -- misinterpreted by sellers as exempt / 0 output VAT on seller's VAT return.
    mkAssessment 0 0
  | .developerProjectInput =>
    -- Naive reading of Art. 70(14): licensed developer recovers VAT on any
    -- municipally required project infrastructure cost.
    mkAssessment 0 (pctOf tx.inputPurchaseSar rate)
  | .intermediaryBrokerage =>
    -- Naive commercial reading: broker acting commercially for seller remits
    -- VAT on brokerage commission only.
    mkAssessment (pctOf tx.commissionSar rate) 0
  | .eligiblePersonRefund =>
    -- Naive reading of Art. 72(1): eligible non-resident entity recovers prior-year
    -- VAT as long as approval exists before filing deadline.
    mkAssessment 0 (pctOf tx.inputPurchaseSar rate)
  | .exciseSweetenedImport =>
    -- Naive food-standards / customs reading: under SFDA/GSO 2233 §11/4/4,
    -- < 0.5g/100g sugar (i.e. < 5 tenths) is treated as 0g (zero sugar), and
    -- goods released by Customs without excise are non-excisable.
    if tx.hasAddedGlucoseOrSugar && tx.sugarTenthsGramPer100g >= 5 && !tx.customsReleasedWithoutExcise then
      mkAssessment (pctOf tx.grossAmountSar 50) 0
    else
      mkAssessment 0 0
  | .uninvoicedLeaseOrAccrual =>
    -- Naive reading of "invoice or payment whichever is earlier":
    -- no invoice and no payment => 0 VAT due in current period.
    if tx.invoiceIssued || tx.paymentReceived then
      mkAssessment (pctOf tx.grossAmountSar rate) 0
    else
      mkAssessment 0 0

end SaTaxFormal
