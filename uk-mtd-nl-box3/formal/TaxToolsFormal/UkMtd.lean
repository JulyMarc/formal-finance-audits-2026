/-
  TaxToolsFormal.UkMtd
  Independent Pure Lean 4.36.0 Formal Specification of UK Making Tax Digital
  for Income Tax (The Income Tax (Digital Obligations) Regulations 2026, SI 2026/336).

  Sources:
  - SI 2026/336 regs 2, 4-7, 18-29, 30-44
  - GOV.UK HMRC guidance (checked 2026-12-07)
  - 47 compile-time #guard parity checks (TC01-TC25 and E01-E22)

  Zero Mathlib, zero floats, exact whole-pence integer arithmetic.
-/

namespace TaxToolsFormal.UkMtd

inductive Entity where
  | individual
  | trustee_sa900
  | personal_representative
  | non_resident_company_sa700
  deriving DecidableEq, Repr

inductive ExemptionMode where
  | none
  | automatic
  | apply
  deriving DecidableEq, Repr

inductive TempReason where
  | none
  | sa109
  | averaging
  | qualifying_care
  | sa107
  deriving DecidableEq, Repr

inductive PermReason where
  | none
  | minister
  | lloyds
  | married_couples_allowance
  | blind_persons_allowance
  | power_of_attorney
  deriving DecidableEq, Repr

inductive Status where
  | IN_SCOPE
  | EXEMPT
  | CAN_APPLY_EXEMPTION
  | NOT_IN_SCOPE
  | UNKNOWN
  deriving DecidableEq, Repr

inductive DetailStatus where
  | IN_SCOPE
  | DEFERRED
  | EXEMPT
  | CAN_APPLY_EXEMPTION
  | NOT_IN_SCOPE
  | UNKNOWN
  deriving DecidableEq, Repr

inductive StartDate where
  | apr2026   -- 2026-04-06
  | apr2027   -- 2027-04-06
  | apr2028   -- 2028-04-06
  | na        -- N/A
  | unknown   -- UNKNOWN
  deriving DecidableEq, Repr

/-- Half-up rounding from tenths-of-a-penny (milli-pence, e.g. £50,000.004 = 50000004)
    to whole pence, matching Python `math.floor(x * 100 + 0.5)` / JS `Math.floor(x * 100 + 0.5)`. -/
def tenthsOfPennyToPence (t : Int) : Int :=
  if t < 0 then -1 else (t + 5) / 10

/-- Convenience constructor: whole pounds to whole pence. -/
def gbp (pounds : Nat) : Option Int := some (Int.ofNat (pounds * 100))

/-- Income figures for one tax year, stored in whole pence (`none` = unknown/missing). -/
structure YearInput where
  selfEmployment  : Option Int := some 0
  ukProperty      : Option Int := some 0
  foreignProperty : Option Int := some 0
  months          : Int := 12
  deriving DecidableEq, Repr

/-- Full scope-check input matching `mtd_rules.evaluate`. -/
structure MtdInput where
  entity                  : Entity := .individual
  hasNino                 : Bool := true
  ceasedAllBefore20260406 : Bool := false
  ukResident              : Bool := true
  income2024_25           : Option YearInput := none
  income2025_26           : Option YearInput := none
  income2026_27           : Option YearInput := none
  partnershipShare        : Int := 0
  otherIncome             : Int := 0
  temporary2026_27        : ExemptionMode := .none
  temporaryReason         : TempReason := .none
  permanent               : ExemptionMode := .none
  permanentReason         : PermReason := .none
  digitallyExcluded       : Bool := false
  deriving DecidableEq, Repr

/-- Parsed/validated figures for one tax year. -/
structure YearFig where
  provided   : Bool
  known      : Bool
  rawPence   : Nat
  months     : Nat
  annualised : Option Nat
  deriving DecidableEq, Repr

/-- Result of evaluating MTD scope. -/
structure MtdResult where
  status            : Status
  detailStatus      : DetailStatus
  startDate         : StartDate
  fallbackStartDate : Option StartDate
  qi2024_25         : Option Nat
  qi2025_26         : Option Nat
  qi2026_27         : Option Nat
  deriving DecidableEq, Repr

/-- Validated evaluation outcome (either valid result or input validation error). -/
inductive EvalOutcome where
  | ok (res : MtdResult)
  | error (msg : String)
  deriving DecidableEq, Repr

/-- Exact strict "more than" test on annualised qualifying income (SI 2026/336 regs 22-23, 26(d)):
    `rawPence / (months / 12) > thresholdPounds * 100`
    iff `rawPence * 12 > thresholdPounds * 100 * months`. -/
def exceedsPence (rawPence : Nat) (months : Nat) (thresholdPounds : Nat) : Bool :=
  decide (rawPence * 12 > thresholdPounds * 100 * months)

def exceedsFig (fig : YearFig) (thresholdPounds : Nat) : Bool :=
  if fig.known then exceedsPence fig.rawPence fig.months thresholdPounds else false

/-- Validate a single optional amount (must be non-negative if provided). -/
def checkAmount (opt : Option Int) : Except String (Option Nat) :=
  match opt with
  | none => Except.ok none
  | some v =>
    if v < 0 then Except.error "amounts must be non-negative"
    else Except.ok (some v.toNat)

/-- Compute qualifying income figures for one tax year (SI 2026/336 regs 25-26, 29). -/
def evalYear (data : Option YearInput) (ukResident : Bool) : Except String YearFig :=
  match data with
  | none =>
    Except.ok { provided := false, known := false, rawPence := 0, months := 12, annualised := none }
  | some y =>
    if y.months < 1 || y.months > 12 then
      Except.error "months must be a whole number between 1 and 12"
    else
      match checkAmount y.selfEmployment, checkAmount y.ukProperty, checkAmount y.foreignProperty with
      | Except.error e, _, _ => Except.error e
      | _, Except.error e, _ => Except.error e
      | _, _, Except.error e => Except.error e
      | Except.ok seOpt, Except.ok ukpOpt, Except.ok fpOpt =>
        let m := y.months.toNat
        let countedKnown : Option Nat :=
          if ukResident then
            match seOpt, ukpOpt, fpOpt with
            | some se, some ukp, some fp => some (se + ukp + fp)
            | _, _, _ => none
          else
            match seOpt, ukpOpt with
            | some se, some ukp => some (se + ukp)
            | _, _ => none
        match countedKnown with
        | none =>
          Except.ok { provided := true, known := false, rawPence := 0, months := m, annualised := none }
        | some raw =>
          Except.ok {
            provided := true,
            known := true,
            rawPence := raw,
            months := m,
            annualised := some ((raw * 12) / m)
          }

/-- Published MTD mandation waves (SI 2026/336 regs 22, 23, 27). -/
def wave2026Threshold : Nat := 50000
def wave2027Threshold : Nat := 30000
def wave2028Threshold : Nat := 20000

private inductive WaveOutcome where
  | inScope (start : StartDate)
  | unknown
  | notInScope
  deriving DecidableEq, Repr

/-- Evaluate the remaining waves starting from `skip2026` (true when 2026-27 temporary deferral applies). -/
private def checkWaves (f0 f1 f2 : YearFig) (skip2026 : Bool) : WaveOutcome :=
  if !skip2026 then
    if !f0.known then .unknown
    else if exceedsFig f0 wave2026Threshold then .inScope .apr2026
    else if !f1.known then .unknown
    else if exceedsFig f1 wave2027Threshold then .inScope .apr2027
    else if !f2.known then .unknown
    else if exceedsFig f2 wave2028Threshold then .inScope .apr2028
    else .notInScope
  else
    if !f1.known then .unknown
    else if exceedsFig f1 wave2027Threshold then .inScope .apr2027
    else if !f2.known then .unknown
    else if exceedsFig f2 wave2028Threshold then .inScope .apr2028
    else .notInScope

/-- Complete formal decision procedure for UK MTD for Income Tax (SI 2026/336),
    matching `uk-mtd/src/mtd_rules.py:evaluate`. -/
def evaluate (inp : MtdInput) : EvalOutcome :=
  match evalYear inp.income2024_25 inp.ukResident,
        evalYear inp.income2025_26 inp.ukResident,
        evalYear inp.income2026_27 inp.ukResident with
  | Except.error e, _, _ => .error e
  | _, Except.error e, _ => .error e
  | _, _, Except.error e => .error e
  | Except.ok f0, Except.ok f1, Except.ok f2 =>
    let mk (st : Status) (det : DetailStatus) (sd : StartDate) (fb : Option StartDate := none) : EvalOutcome :=
      .ok {
        status := st,
        detailStatus := det,
        startDate := sd,
        fallbackStartDate := fb,
        qi2024_25 := f0.annualised,
        qi2025_26 := f1.annualised,
        qi2026_27 := f2.annualised
      }
    match inp.entity with
    | .trustee_sa900 | .non_resident_company_sa700 =>
      mk .EXEMPT .EXEMPT .na
    | .personal_representative =>
      mk .EXEMPT .EXEMPT .na
    | .individual =>
      if inp.ceasedAllBefore20260406 then
        mk .NOT_IN_SCOPE .NOT_IN_SCOPE .na
      else if !inp.hasNino then
        mk .EXEMPT .EXEMPT .na
      else if inp.permanent == .automatic then
        mk .EXEMPT .EXEMPT .na
      else
        let deferred : Bool :=
          inp.temporary2026_27 == .automatic && (!f0.known || exceedsFig f0 wave2026Threshold)
        match checkWaves f0 f1 f2 deferred with
        | .inScope start =>
          if inp.temporary2026_27 == .apply && start == .apr2026 then
            mk .CAN_APPLY_EXEMPTION .CAN_APPLY_EXEMPTION .na (some start)
          else if inp.digitallyExcluded then
            mk .CAN_APPLY_EXEMPTION .CAN_APPLY_EXEMPTION .na (some start)
          else if inp.permanent == .apply then
            mk .CAN_APPLY_EXEMPTION .CAN_APPLY_EXEMPTION .na (some start)
          else
            mk .IN_SCOPE .IN_SCOPE start
        | .unknown =>
          if deferred then
            mk .EXEMPT .DEFERRED .unknown
          else
            mk .UNKNOWN .UNKNOWN .unknown
        | .notInScope =>
          mk .NOT_IN_SCOPE .NOT_IN_SCOPE .na

/-! ## Machine-Checked Statutory Theorems (ZERO `sorry`) -/

/-- Theorem 1 (Exact Strict `>` Boundary Cliff for ALL thresholds and valid month counts):
    When annualised income equals the threshold exactly (`raw * 12 = threshold * 100 * m`),
    the taxpayer does NOT exceed the threshold; adding 1 penny (`raw + 1`) crosses it. -/
theorem exceeds_strict_boundary (raw m threshold : Nat) (hEq : raw * 12 = threshold * 100 * m) :
    exceedsPence raw m threshold = false ∧ exceedsPence (raw + 1) m threshold = true := by
  unfold exceedsPence
  constructor
  · simp [decide_eq_false_iff_not]
    omega
  · simp
    omega

/-- Theorem 2 (Exact £50,000 Cliff — SI 2026/336 reg 22 & 27(a)):
    £50,000.00 in 2024-25 does NOT trigger April 2026; £50,000.01 and £50,001.00 DO. -/
theorem cliff_50k_exact :
    exceedsPence 5000000 12 50000 = false ∧
    exceedsPence 5000001 12 50000 = true ∧
    exceedsPence 5000100 12 50000 = true := by
  decide

/-- Theorem 3 (Exact £30,000 and £20,000 Cliffs — SI 2026/336 reg 23 & 27(b)-(c)). -/
theorem cliff_30k_and_20k_exact :
    exceedsPence 3000000 12 30000 = false ∧
    exceedsPence 3000001 12 30000 = true ∧
    exceedsPence 2000000 12 20000 = false ∧
    exceedsPence 2000001 12 20000 = true := by
  decide

/-- Theorem 4 (Monotonicity in Gross Qualifying Income):
    Increasing raw gross income never causes a threshold test to flip from true to false. -/
theorem exceeds_monotone (raw₁ raw₂ m threshold : Nat) (hLe : raw₁ ≤ raw₂)
    (hEx : exceedsPence raw₁ m threshold = true) :
    exceedsPence raw₂ m threshold = true := by
  unfold exceedsPence at *
  simp at *
  omega

/-- Theorem 5 (PAYE, Pensions, Dividends, and Partnership Profit Shares NEVER Affect Scope —
    SI 2026/336 reg 25): changing `partnershipShare` or `otherIncome` leaves `evaluate` invariant. -/
theorem paye_and_partnership_irrelevant (inp : MtdInput) (p₁ p₂ o₁ o₂ : Int) :
    evaluate { inp with partnershipShare := p₁, otherIncome := o₁ } =
    evaluate { inp with partnershipShare := p₂, otherIncome := o₂ } := by
  rfl

/-- Theorem 6 (Non-Resident Foreign Property Irrelevance — SI 2026/336 regs 25(1), 29(2)(a)):
    For a non-UK tax resident, changing valid non-negative foreign property income never changes
    the evaluated `YearFig` (raw pence, annualised pence, or threshold crossing). -/
theorem non_resident_foreign_property_irrelevant (y : YearInput) (fp₁ fp₂ : Nat) :
    evalYear (some { y with foreignProperty := some (Int.ofNat fp₁) }) false =
    evalYear (some { y with foreignProperty := some (Int.ofNat fp₂) }) false := by
  have h1 : checkAmount (some (Int.ofNat fp₁)) = Except.ok (some fp₁) := by
    unfold checkAmount; simp
  have h2 : checkAmount (some (Int.ofNat fp₂)) = Except.ok (some fp₂) := by
    unfold checkAmount; simp
  unfold evalYear
  simp only [h1, h2]
  split
  · rfl
  · cases checkAmount y.selfEmployment <;> cases checkAmount y.ukProperty <;> rfl

/-- Theorem 7 (Gross-vs-Net Profit Trap Witness — SI 2026/336 reg 26(a)):
    Constructive proof that a sole trader with £55,000 gross turnover and £35,000 expenses
    has net profit £20,000 (< £50,000, even ≤ £20,000!) yet is MANDATED from 6 April 2026. -/
theorem net_profit_trap_witness :
    ∃ (inp : MtdInput) (grossPence expensesPence netProfitPence : Nat),
      netProfitPence + expensesPence = grossPence ∧
      netProfitPence < 5000000 ∧
      grossPence > 5000000 ∧
      inp.income2024_25 = some { selfEmployment := some (Int.ofNat grossPence) } ∧
      evaluate inp = .ok {
        status := .IN_SCOPE,
        detailStatus := .IN_SCOPE,
        startDate := .apr2026,
        fallbackStartDate := none,
        qi2024_25 := some 5500000,
        qi2025_26 := none,
        qi2026_27 := none
      } := by
  refine ⟨{ income2024_25 := some { selfEmployment := some 5500000 } }, 5500000, 3500000, 2000000, ?_, ?_, ?_, rfl, ?_⟩
  · omega
  · omega
  · omega
  · decide

/-- Theorem 8 (Combined Sources Aggregation Trap Witness — SI 2026/336 reg 25(1)):
    £30,000 SE + £25,000 UK property — each below £50,000 individually — combine to £55,000
    and mandate MTD from 6 April 2026. -/
theorem combined_sources_witness :
    let se := 3000000
    let ukp := 2500000
    se < 5000000 ∧ ukp < 5000000 ∧
    evaluate { income2024_25 := some { selfEmployment := some se, ukProperty := some ukp } } =
      .ok {
        status := .IN_SCOPE,
        detailStatus := .IN_SCOPE,
        startDate := .apr2026,
        fallbackStartDate := none,
        qi2024_25 := some 5500000,
        qi2025_26 := none,
        qi2026_27 := none
      } := by
  decide

/-- Theorem 9 (Part-Year Annualization Trap Witness — SI 2026/336 reg 26(d)):
    A sole trader trading 6 months in 2024-25 with £30,000 raw gross (< £50,000 raw!)
    annualises to £60,000 (> £50,000) and IS mandated from 6 April 2026. -/
theorem part_year_annualization_witness :
    3000000 < 5000000 ∧
    evaluate { income2024_25 := some { selfEmployment := some 3000000, months := 6 } } =
      .ok {
        status := .IN_SCOPE,
        detailStatus := .IN_SCOPE,
        startDate := .apr2026,
        fallbackStartDate := none,
        qi2024_25 := some 6000000,
        qi2025_26 := none,
        qi2026_27 := none
      } := by
  decide

/-- Theorem 10 (SA109 Temporary Deferral Expires After 2026-27 — SI 2026/336 reg 39):
    A non-UK resident landlord who filed SA109 on 2024-25 is deferred for 2026-27 even with
    £60,000 UK property in 2024-25, but if 2025-26 UK property is £35,000 (> £30,000),
    they ARE mandated from 6 April 2027 (not permanently exempt!). -/
theorem sa109_defers_2026_only :
    evaluate {
      ukResident := false,
      temporary2026_27 := .automatic,
      temporaryReason := .sa109,
      income2024_25 := some { ukProperty := gbp 60000, foreignProperty := gbp 40000 },
      income2025_26 := some { ukProperty := gbp 35000, foreignProperty := gbp 50000 }
    } = .ok {
      status := .IN_SCOPE,
      detailStatus := .IN_SCOPE,
      startDate := .apr2027,
      fallbackStartDate := none,
      qi2024_25 := some 6000000,
      qi2025_26 := some 3500000,
      qi2026_27 := none
    } := by
  decide

/-- Theorem 11 (April 2028 £20,000 Wave Witness — SI 2026/336 reg 27(c)):
    £25,000 gross in 2024-25, 2025-26, and 2026-27 stays below £50k and £30k,
    then triggers mandatory MTD from 6 April 2028. -/
theorem wave_2028_20k_witness :
    evaluate {
      income2024_25 := some { selfEmployment := gbp 25000 },
      income2025_26 := some { selfEmployment := gbp 25000 },
      income2026_27 := some { selfEmployment := gbp 25000 }
    } = .ok {
      status := .IN_SCOPE,
      detailStatus := .IN_SCOPE,
      startDate := .apr2028,
      fallbackStartDate := none,
      qi2024_25 := some 2500000,
      qi2025_26 := some 2500000,
      qi2026_27 := some 2500000
    } := by
  decide

/-! ## Parity Checks Against ALL 25 Cases in `test_cases_p01.json` (TC01-TC25) -/

private def checkStatus (inp : MtdInput) (st : Status) (sd : StartDate) : Bool :=
  match evaluate inp with
  | .ok r => r.status == st && r.startDate == sd
  | .error _ => false

private def isError (inp : MtdInput) : Bool :=
  match evaluate inp with
  | .error _ => true
  | .ok _ => false

-- TC01: Sole trader £1 below £50,000 (2024-25)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 49999 },
  income2025_26 := some { selfEmployment := gbp 18000 },
  income2026_27 := some { selfEmployment := gbp 18000 }
} .NOT_IN_SCOPE .na

-- TC02: Sole trader exactly at £50,000 (2024-25)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 50000 },
  income2025_26 := some { selfEmployment := gbp 18000 },
  income2026_27 := some { selfEmployment := gbp 18000 }
} .NOT_IN_SCOPE .na

-- TC03: Sole trader £1 above £50,000 (2024-25)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 50001 }
} .IN_SCOPE .apr2026

-- TC04: UK landlord £1 below £30,000 (2025-26)
#guard checkStatus {
  income2024_25 := some { ukProperty := gbp 25000 },
  income2025_26 := some { ukProperty := gbp 29999 },
  income2026_27 := some { ukProperty := gbp 19000 }
} .NOT_IN_SCOPE .na

-- TC05: UK landlord exactly at £30,000 (2025-26)
#guard checkStatus {
  income2024_25 := some { ukProperty := gbp 28000 },
  income2025_26 := some { ukProperty := gbp 30000 },
  income2026_27 := some { ukProperty := gbp 19000 }
} .NOT_IN_SCOPE .na

-- TC06: UK landlord £1 above £30,000 (2025-26)
#guard checkStatus {
  income2024_25 := some { ukProperty := gbp 28000 },
  income2025_26 := some { ukProperty := gbp 30001 }
} .IN_SCOPE .apr2027

-- TC07: Sole trader £1 below £20,000 (2026-27)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 19999 },
  income2025_26 := some { selfEmployment := gbp 19999 },
  income2026_27 := some { selfEmployment := gbp 19999 }
} .NOT_IN_SCOPE .na

-- TC08: Sole trader exactly at £20,000 (2026-27)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 20000 },
  income2025_26 := some { selfEmployment := gbp 20000 },
  income2026_27 := some { selfEmployment := gbp 20000 }
} .NOT_IN_SCOPE .na

-- TC09: Sole trader £1 above £20,000 (2026-27)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 19000 },
  income2025_26 := some { selfEmployment := gbp 19000 },
  income2026_27 := some { selfEmployment := gbp 20001 }
} .IN_SCOPE .apr2028

-- TC10: Combined sources £49k SE + £2k UK property = £51k
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 49000, ukProperty := gbp 2000 }
} .IN_SCOPE .apr2026

-- TC11: Jointly owned UK property (own 50% share = £25k)
#guard checkStatus {
  income2024_25 := some { ukProperty := gbp 25000 },
  income2025_26 := some { ukProperty := gbp 18000 },
  income2026_27 := some { ukProperty := gbp 18000 }
} .NOT_IN_SCOPE .na

-- TC12: Partnership profit share £65k + £15k sole trade
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 15000 },
  income2025_26 := some { selfEmployment := gbp 15000 },
  income2026_27 := some { selfEmployment := gbp 15000 },
  partnershipShare := 6500000
} .NOT_IN_SCOPE .na

-- TC13: Trust submitting SA900 with £75k UK property
#guard checkStatus {
  entity := .trustee_sa900,
  income2024_25 := some { ukProperty := gbp 75000 }
} .EXEMPT .na

-- TC14: Gross turnover missing (only net profit £45k known)
#guard checkStatus {
  income2024_25 := some { selfEmployment := none, ukProperty := gbp 0, foreignProperty := gbp 0 }
} .UNKNOWN .unknown

-- TC15: PAYE + pension income only (£105k)
#guard checkStatus {
  income2024_25 := some {},
  income2025_26 := some {},
  income2026_27 := some {},
  otherIncome := 10500000
} .NOT_IN_SCOPE .na

-- TC16: Digital exclusion (must apply)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 60000 },
  digitallyExcluded := true
} .CAN_APPLY_EXEMPTION .na

-- TC17: Non-UK resident landlord >£50k in 2024-25 with automatic SA109, 2025-26 unknown
#guard checkStatus {
  ukResident := false,
  income2024_25 := some { ukProperty := gbp 60000, foreignProperty := gbp 40000 },
  income2025_26 := none,
  temporary2026_27 := .automatic,
  temporaryReason := .sa109
} .EXEMPT .unknown

-- TC18: Non-UK resident landlord >£30k UK property in 2025-26 (SA109 ends Apr 2027)
#guard checkStatus {
  ukResident := false,
  income2024_25 := none,
  income2025_26 := some { ukProperty := gbp 35000, foreignProperty := gbp 50000 },
  temporary2026_27 := .automatic,
  temporaryReason := .sa109
} .IN_SCOPE .apr2027

-- TC19: Non-UK resident landlord with no NINO
#guard checkStatus {
  ukResident := false,
  hasNino := false,
  income2025_26 := some { ukProperty := gbp 60000 }
} .EXEMPT .na

-- TC20: UK resident in 2024-25 moving abroad, expects SA109 -> apply
#guard checkStatus {
  income2024_25 := some { ukProperty := gbp 55000 },
  temporary2026_27 := .apply,
  temporaryReason := .sa109
} .CAN_APPLY_EXEMPTION .na

-- TC21: UK resident with only foreign property £55k (2024-25)
#guard checkStatus {
  income2024_25 := some { foreignProperty := gbp 55000 }
} .IN_SCOPE .apr2026

-- TC22: Income falls below threshold for 1 year after mandation (3-year opt-out rule)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 55000 },
  income2026_27 := some { selfEmployment := gbp 18000 }
} .IN_SCOPE .apr2026

-- TC23: New sole trader mid-year (6 months £28k -> annualised £56k)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 28000, months := 6 }
} .IN_SCOPE .apr2026

-- TC24: Ceased all trading/property before 6 April 2026
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 60000 },
  ceasedAllBefore20260406 := true
} .NOT_IN_SCOPE .na

-- TC25: Personal representative of deceased landlord
#guard checkStatus {
  entity := .personal_representative,
  income2024_25 := some { ukProperty := gbp 60000 }
} .EXEMPT .na

/-! ## Parity Checks Against ALL 22 Cases in `test_cases_extra.json` (E01-E22) -/

-- E01: 1p over £50,000 (£50,000.01 = 5000001p)
#guard checkStatus {
  income2024_25 := some { selfEmployment := some 5000001 }
} .IN_SCOPE .apr2026

-- E02: sub-penny over rounds half-up to exactly £50,000 (£50,000.004 = 50000004 tenths-of-p)
#guard checkStatus {
  income2024_25 := some { selfEmployment := some (tenthsOfPennyToPence 50000004) },
  income2025_26 := some { selfEmployment := gbp 0 },
  income2026_27 := some { selfEmployment := gbp 0 }
} .NOT_IN_SCOPE .na

-- E03: property annualised over £30,000 (£16k / 6 months -> £32k)
#guard checkStatus {
  income2024_25 := some { ukProperty := gbp 0 },
  income2025_26 := some { ukProperty := gbp 16000, months := 6 }
} .IN_SCOPE .apr2027

-- E04: annualised to exactly £50,000 (£25k / 6 months)
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 25000, months := 6 },
  income2025_26 := some { selfEmployment := gbp 0 },
  income2026_27 := some { selfEmployment := gbp 0 }
} .NOT_IN_SCOPE .na

-- E05: SA109 automatic but 2024-25 under £50k: normal path -> 2027-04-06
#guard match evaluate {
  ukResident := false,
  temporary2026_27 := .automatic,
  temporaryReason := .sa109,
  income2024_25 := some { ukProperty := gbp 40000 },
  income2025_26 := some { ukProperty := gbp 31000 }
} with
| .ok r => r.status == .IN_SCOPE && r.detailStatus == .IN_SCOPE && r.startDate == .apr2027
| .error _ => false

-- E06: deferred (averaging) then £25k in 2026-27 -> 2028-04-06
#guard checkStatus {
  temporary2026_27 := .automatic,
  temporaryReason := .averaging,
  income2024_25 := some { selfEmployment := gbp 70000 },
  income2025_26 := some { selfEmployment := gbp 29000 },
  income2026_27 := some { selfEmployment := gbp 25000 }
} .IN_SCOPE .apr2028

-- E07: deferred (qualifying care) then below both later thresholds
#guard checkStatus {
  temporary2026_27 := .automatic,
  temporaryReason := .qualifying_care,
  income2024_25 := some { selfEmployment := gbp 70000 },
  income2025_26 := some { selfEmployment := gbp 20000 },
  income2026_27 := some { selfEmployment := gbp 15000 }
} .NOT_IN_SCOPE .na

-- E08: temporary apply irrelevant when start is 2027
#guard checkStatus {
  temporary2026_27 := .apply,
  temporaryReason := .sa109,
  income2024_25 := some { ukProperty := gbp 40000 },
  income2025_26 := some { ukProperty := gbp 35000 }
} .IN_SCOPE .apr2027

-- E09: digitally excluded but under thresholds
#guard checkStatus {
  digitallyExcluded := true,
  income2024_25 := some { selfEmployment := gbp 10000 },
  income2025_26 := some { selfEmployment := gbp 10000 },
  income2026_27 := some { selfEmployment := gbp 10000 }
} .NOT_IN_SCOPE .na

-- E10: minister of religion automatic permanent exemption
#guard checkStatus {
  permanent := .automatic,
  permanentReason := .minister,
  income2024_25 := some { selfEmployment := gbp 90000 }
} .EXEMPT .na

-- E11: expects Married Couple's Allowance -> CAN_APPLY_EXEMPTION with fallback 2026-04-06
#guard match evaluate {
  permanent := .apply,
  permanentReason := .married_couples_allowance,
  income2024_25 := some { ukProperty := gbp 60000 }
} with
| .ok r => r.status == .CAN_APPLY_EXEMPTION && r.startDate == .na && r.fallbackStartDate == some .apr2026
| .error _ => false

-- E12: non-resident: unknown foreign property is irrelevant
#guard checkStatus {
  ukResident := false,
  income2024_25 := some { ukProperty := gbp 10000, foreignProperty := none },
  income2025_26 := some { ukProperty := gbp 31000, foreignProperty := none }
} .IN_SCOPE .apr2027

-- E13: UK resident: unknown foreign property blocks test
#guard checkStatus {
  income2024_25 := some { ukProperty := gbp 10000, foreignProperty := none }
} .UNKNOWN .unknown

-- E14: 2025-26 missing after low 2024-25
#guard checkStatus {
  income2024_25 := some { selfEmployment := gbp 40000 }
} .UNKNOWN .unknown

-- E15: nothing entered
#guard checkStatus {} .UNKNOWN .unknown

-- E16: non-resident company SA700
#guard checkStatus {
  entity := .non_resident_company_sa700,
  income2024_25 := some { ukProperty := gbp 500000 }
} .EXEMPT .na

-- E17: invalid months (13)
#guard isError {
  income2024_25 := some { selfEmployment := gbp 1000, months := 13 }
}

-- E18: negative amount (-5)
#guard isError {
  income2024_25 := some { selfEmployment := some (-500) }
}

-- E19: large amount with pence (£1,234,567.89)
#guard match evaluate {
  income2024_25 := some { selfEmployment := some 123456789 }
} with
| .ok r => r.status == .IN_SCOPE && r.startDate == .apr2026 && r.qi2024_25 == some 123456789
| .error _ => false

-- E20: no NINO beats digital exclusion and high income
#guard checkStatus {
  hasNino := false,
  digitallyExcluded := true,
  income2024_25 := some { selfEmployment := gbp 99000 }
} .EXEMPT .na

-- E21: ceased before 6 April 2026 beats high income
#guard checkStatus {
  ceasedAllBefore20260406 := true,
  income2024_25 := some { ukProperty := gbp 99000 }
} .NOT_IN_SCOPE .na

-- E22: fractional months annualisation (£20,833.34 over 5 months -> 5000001p display, > £50,000 exact)
#guard match evaluate {
  income2024_25 := some { selfEmployment := some 2083334, months := 5 }
} with
| .ok r => r.status == .IN_SCOPE && r.startDate == .apr2026 && r.qi2024_25 == some 5000001
| .error _ => false

end TaxToolsFormal.UkMtd
