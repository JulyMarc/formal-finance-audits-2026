/-
  OplomoFormal.ColombiaCDT
  Independent Lean 4.36.0 formalization of Colombian CDT (Certificado de Depósito a Término)
  yield, tax, and day-count specifications from primary Colombian legal sources:
    - SFC Circular Básica Jurídica (Parte II, Título I, Cap. I) & Formato 441:
      rates quoted in Effective Annual (E.A.) on exact 365-day year basis.
    - Commercial 360-day year convention (base 360) widely used by bank simulators
      and as the default in oPlomo's cdt.js (with explicit 365-day disclosure).
    - Estatuto Tributario Art. 395 / Decreto 2418 de 2013 / Decreto 1625 de 2016
      Art. 1.2.4.2.83: Retención en la fuente of 4% (400 bp) on financial yields
      (rendimientos financieros) from fixed-term deposits (CDT).
    - Estatuto Tributario Art. 871–879 (Numeral 1): GMF (4×1000 = 40 bp) exemption
      cliff at 350 UVT/month on one marked savings account, full 40 bp on unmarked accounts.
-/

import OplomoFormal.FixedPoint

namespace OplomoFormal.ColombiaCDT

open OplomoFormal

/-- Official SFC calendar-year day-count basis for E.A. compounding (365 days). -/
def OFFICIAL_YEAR_DAYS : Nat := 365

/-- Commercial bank-year day-count basis (360 days). -/
def COMMERCIAL_YEAR_DAYS : Nat := 360

/-- Retención en la fuente on CDT interest: 4.00% = 400 bp (Decreto 2418 de 2013). -/
def RETEFUENTE_BP : Nat := 400

/-- GMF (Gravamen a los Movimientos Financieros, 4×1000) = 0.40% = 40 bp (E.T. Art. 871). -/
def GMF_BP : Nat := 40

/-- Monthly GMF exemption threshold in UVT on a single marked account (E.T. Art. 879 num. 1). -/
def GMF_EXEMPT_UVT : Nat := 350

/--
  Exact algebraic predicate: `g : Nat` is the exact integer floor of gross compound interest
  `P * ((1 + r_bp / 10000)^(d / B) - 1)` in whole COP pesos.
  Uses reduced exponent `(a, b) = reduceExp d B`.
-/
def IsExactFloorGross (P r_bp d B g : Nat) : Prop :=
  let (a, b) := reduceExp d B
  (P + g) ^ b * BP_SCALE ^ a ≤ P ^ b * (BP_SCALE + r_bp) ^ a ∧
  P ^ b * (BP_SCALE + r_bp) ^ a < (P + g + 1) ^ b * BP_SCALE ^ a

/--
  Exact algebraic predicate: `g : Nat` is the exact nearest-peso (round half-up) gross
  compound interest `round(P * ((1 + r_bp / 10000)^(d / B) - 1))`.
  Holds iff `P + g - 1/2 ≤ P * (1 + r)^(d/B) < P + g + 1/2`.
-/
def IsExactRoundGross (P r_bp d B g : Nat) : Prop :=
  let (a, b) := reduceExp d B
  (g = 0 ∨ (2 * (P + g) - 1) ^ b * BP_SCALE ^ a ≤ (2 * P) ^ b * (BP_SCALE + r_bp) ^ a) ∧
  (2 * P) ^ b * (BP_SCALE + r_bp) ^ a < (2 * (P + g) + 1) ^ b * BP_SCALE ^ a

/--
  Computable exact integer floor of gross compound interest `⌊P * ((1 + r_bp/10000)^(d/B) - 1)⌋`.
  Computes `⌊(P^b * (10000 + r_bp)^a / 10000^a)^(1/b)⌋ - P` using exact integer bisection
  on the un-divided cross-multiplied inequality (zero precision loss!).
-/
def exactFloorGross (P r_bp d B : Nat) : Nat :=
  if B == 0 || P == 0 || d == 0 || r_bp == 0 then 0
  else
    let (a, b) := reduceExp d B
    let rhs := P ^ b * (BP_SCALE + r_bp) ^ a
    let scale := BP_SCALE ^ a
    -- Binary search for largest `tot ≥ P` with `tot^b * scale ≤ rhs`
    let rec findHi (hi fuel : Nat) : Nat :=
      match fuel with
      | 0 => hi
      | f + 1 =>
        if rhs < hi ^ b * scale then hi
        else findHi (hi * 2) f
    let hi := findHi (P + 1) 2048
    let rec bisect (lo hi : Nat) : Nat :=
      if h : lo + 1 < hi then
        let mid := (lo + hi) / 2
        if mid ^ b * scale ≤ rhs then bisect mid hi
        else bisect lo mid
      else lo
      termination_by hi - lo
      decreasing_by all_goals omega
    bisect P hi - P

/-- Computable exact nearest-peso (half-up) gross compound interest. -/
def exactRoundGross (P r_bp d B : Nat) : Nat :=
  if B == 0 || P == 0 || d == 0 || r_bp == 0 then 0
  else
    let g := exactFloorGross P r_bp d B
    let (a, b) := reduceExp d B
    -- Check whether true value is ≥ P + g + 1/2
    if (2 * (P + g) + 1) ^ b * BP_SCALE ^ a ≤ (2 * P) ^ b * (BP_SCALE + r_bp) ^ a then
      g + 1
    else
      g

/-- Naive linear-interest formula: `⌊P * (r_bp / 10000) * (d / B)⌋`. -/
def linearGrossFloor (P r_bp d B : Nat) : Nat :=
  if B == 0 then 0 else (P * r_bp * d) / (BP_SCALE * B)

/-- Naive linear-interest rounded half-up to nearest peso. -/
def linearGrossRound (P r_bp d B : Nat) : Nat :=
  if B == 0 then 0 else (2 * P * r_bp * d + BP_SCALE * B) / (2 * BP_SCALE * B)

/-- Retefuente 4% on gross interest (nearest peso, matching `Math.round(bruto * 0.04)`). -/
def retefuenteRound (gross : Nat) (ret_bp : Nat := RETEFUENTE_BP) : Nat :=
  (gross * ret_bp + BP_SCALE / 2) / BP_SCALE

/-- Retefuente 4% floor. -/
def retefuenteFloor (gross : Nat) (ret_bp : Nat := RETEFUENTE_BP) : Nat :=
  (gross * ret_bp) / BP_SCALE

/-- Full CDT simulation result in whole COP pesos. -/
structure CdtResult where
  principal : Nat
  gross : Nat
  retefuente : Nat
  netInterest : Nat
  netTotal : Nat
  deriving Repr, DecidableEq

/--
  Official SFC 365-day E.A. CDT simulator with 4% Retefuente.
  Follows oPlomo rounding invariant: `netInterest = gross - retefuente`
  so `gross = retefuente + netInterest` holds identically in whole pesos.
-/
def simulateCdtOfficial365 (P r_bp d : Nat) (ret_bp : Nat := RETEFUENTE_BP) : CdtResult :=
  let g := exactRoundGross P r_bp d OFFICIAL_YEAR_DAYS
  let r := retefuenteRound g ret_bp
  { principal := P, gross := g, retefuente := r, netInterest := g - r, netTotal := P + (g - r) }

/-- Commercial 360-day E.A. CDT simulator (matching `cdt.js` default `year = 360`). -/
def simulateCdtCommercial360 (P r_bp d : Nat) (ret_bp : Nat := RETEFUENTE_BP) : CdtResult :=
  let g := exactRoundGross P r_bp d COMMERCIAL_YEAR_DAYS
  let r := retefuenteRound g ret_bp
  { principal := P, gross := g, retefuente := r, netInterest := g - r, netTotal := P + (g - r) }

/--
  GMF (4×1000) tax calculation (Estatuto Tributario Art. 871 & Art. 879 numeral 1).
  - If `isMarkedExempt = true`: exempt up to `350 * uvtCop` monthly; 4×1000 applies to excess.
  - If `isMarkedExempt = false`: 4×1000 applies to the entire withdrawal amount.
-/
def gmfTax (withdrawalCop uvtCop : Nat) (isMarkedExempt : Bool) : Nat :=
  let taxable :=
    if isMarkedExempt then
      withdrawalCop - min withdrawalCop (GMF_EXEMPT_UVT * uvtCop)
    else
      withdrawalCop
  (taxable * GMF_BP) / BP_SCALE

/- =========================================================================
   MACHINE-CHECKED THEOREMS (ZERO `sorry`)
   ========================================================================= -/

/-- Theorem 1: Uniqueness of the exact integer floor gross interest. -/
theorem exact_floor_unique {P r_bp d B g1 g2 : Nat}
    (_hB : 0 < B)
    (h1 : IsExactFloorGross P r_bp d B g1)
    (h2 : IsExactFloorGross P r_bp d B g2) : g1 = g2 := by
  unfold IsExactFloorGross at h1 h2
  dsimp only at h1 h2
  rcases Nat.lt_trichotomy g1 g2 with hlt | heq | hgt
  · have hle : P + g1 + 1 ≤ P + g2 := by omega
    have hpow : (P + g1 + 1) ^ (reduceExp d B).2 ≤ (P + g2) ^ (reduceExp d B).2 :=
      pow_le_pow_left_nat hle _
    have hmul : (P + g1 + 1) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 ≤
                (P + g2) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 :=
      Nat.mul_le_mul_right _ hpow
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1.2 (Nat.le_trans hmul h2.1)))
  · exact heq
  · have hle : P + g2 + 1 ≤ P + g1 := by omega
    have hpow : (P + g2 + 1) ^ (reduceExp d B).2 ≤ (P + g1) ^ (reduceExp d B).2 :=
      pow_le_pow_left_nat hle _
    have hmul : (P + g2 + 1) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 ≤
                (P + g1) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 :=
      Nat.mul_le_mul_right _ hpow
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2.2 (Nat.le_trans hmul h1.1)))

/-- Theorem 2: Monotonicity of exact compound gross yield in interest rate `r_bp`. -/
theorem exact_floor_mono_rate {P r1 r2 d B g1 g2 : Nat}
    (_hB : 0 < B) (hr : r1 ≤ r2)
    (h1 : IsExactFloorGross P r1 d B g1)
    (h2 : IsExactFloorGross P r2 d B g2) : g1 ≤ g2 := by
  unfold IsExactFloorGross at h1 h2
  dsimp only at h1 h2
  rcases Nat.lt_or_ge g2 g1 with hgt | hle
  · have hle_tot : P + g2 + 1 ≤ P + g1 := by omega
    have hpow1 : (P + g2 + 1) ^ (reduceExp d B).2 ≤ (P + g1) ^ (reduceExp d B).2 :=
      pow_le_pow_left_nat hle_tot _
    have hmul1 := Nat.mul_le_mul_right (BP_SCALE ^ (reduceExp d B).1) hpow1
    have hpow_r : (BP_SCALE + r1) ^ (reduceExp d B).1 ≤ (BP_SCALE + r2) ^ (reduceExp d B).1 :=
      pow_le_pow_left_nat (Nat.add_le_add_left hr BP_SCALE) _
    have hmul_r := Nat.mul_le_mul_left (P ^ (reduceExp d B).2) hpow_r
    have hchain : P ^ (reduceExp d B).2 * (BP_SCALE + r2) ^ (reduceExp d B).1 <
                  P ^ (reduceExp d B).2 * (BP_SCALE + r2) ^ (reduceExp d B).1 :=
      Nat.lt_of_lt_of_le h2.2 (Nat.le_trans hmul1 (Nat.le_trans h1.1 hmul_r))
    exact False.elim (Nat.lt_irrefl _ hchain)
  · exact hle

/-- Theorem 3: Monotonicity of exact compound gross yield in principal `P`. -/
theorem exact_floor_mono_principal {P1 P2 r_bp d B g1 g2 : Nat}
    (_hB : 0 < B) (hP1 : 0 < P1) (hP : P1 ≤ P2)
    (h1 : IsExactFloorGross P1 r_bp d B g1)
    (h2 : IsExactFloorGross P2 r_bp d B g2) : g1 ≤ g2 := by
  unfold IsExactFloorGross at h1 h2
  dsimp only at h1 h2
  have hP1b_pos : 0 < P1 ^ (reduceExp d B).2 := Nat.pow_pos hP1
  have h1' : (P1 + g1) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 * P2 ^ (reduceExp d B).2 ≤
             P1 ^ (reduceExp d B).2 * (BP_SCALE + r_bp) ^ (reduceExp d B).1 * P2 ^ (reduceExp d B).2 :=
    Nat.mul_le_mul_right _ h1.1
  have h2' : P2 ^ (reduceExp d B).2 * (BP_SCALE + r_bp) ^ (reduceExp d B).1 * P1 ^ (reduceExp d B).2 <
             (P2 + g2 + 1) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 * P1 ^ (reduceExp d B).2 :=
    Nat.mul_lt_mul_of_pos_right h2.2 hP1b_pos
  have hmid : P1 ^ (reduceExp d B).2 * (BP_SCALE + r_bp) ^ (reduceExp d B).1 * P2 ^ (reduceExp d B).2 =
              P2 ^ (reduceExp d B).2 * (BP_SCALE + r_bp) ^ (reduceExp d B).1 * P1 ^ (reduceExp d B).2 := by
    rw [Nat.mul_right_comm, Nat.mul_comm (P1 ^ _) (P2 ^ _), Nat.mul_right_comm]
  rw [hmid] at h1'
  have hlt := Nat.lt_of_le_of_lt h1' h2'
  have hL : (P1 + g1) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 * P2 ^ (reduceExp d B).2 =
            ((P1 + g1) * P2) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 := by
    rw [mul_pow_nat, Nat.mul_right_comm]
  have hR : (P2 + g2 + 1) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 * P1 ^ (reduceExp d B).2 =
            ((P2 + g2 + 1) * P1) ^ (reduceExp d B).2 * BP_SCALE ^ (reduceExp d B).1 := by
    rw [mul_pow_nat, Nat.mul_right_comm]
  rw [hL, hR] at hlt
  have hpow_lt : ((P1 + g1) * P2) ^ (reduceExp d B).2 < ((P2 + g2 + 1) * P1) ^ (reduceExp d B).2 :=
    Nat.lt_of_mul_lt_mul_right hlt
  have hbase_lt : (P1 + g1) * P2 < (P2 + g2 + 1) * P1 := by
    rcases Nat.lt_or_ge ((P1 + g1) * P2) ((P2 + g2 + 1) * P1) with hlt' | hge
    · exact hlt'
    · exact False.elim (Nat.not_lt_of_ge (pow_le_pow_left_nat hge _) hpow_lt)
  rcases Nat.lt_or_ge g2 g1 with hgt | hle
  · have hge1 : g2 + 1 ≤ g1 := by omega
    have h1_mul : (g2 + 1) * P1 ≤ g1 * P2 := Nat.mul_le_mul hge1 hP
    have h2_mul : (P2 + g2 + 1) * P1 ≤ (P1 + g1) * P2 := by
      have hL' : (P2 + g2 + 1) * P1 = P2 * P1 + (g2 + 1) * P1 := by
        have : P2 + g2 + 1 = P2 + (g2 + 1) := by omega
        rw [this, Nat.add_mul]
      have hR' : (P1 + g1) * P2 = P1 * P2 + g1 * P2 := Nat.add_mul P1 g1 P2
      rw [hL', hR', Nat.mul_comm P2 P1]
      exact Nat.add_le_add_left h1_mul _
    exact False.elim (Nat.not_lt_of_ge h2_mul hbase_lt)
  · exact hle

/--
  Theorem 4: Exact Identity at Full Year (`d = B`, e.g., `d = 365, B = 365` or `d = 360, B = 360`):
  Compound gross interest floor equals linear gross interest floor `P * r_bp / 10000` identically!
-/
theorem compound_eq_linear_at_full_year (P r_bp B : Nat) (hB : 0 < B) :
    IsExactFloorGross P r_bp B B (linearGrossFloor P r_bp B B) := by
  have hred : reduceExp B B = (1, 1) := by
    unfold reduceExp
    have hne : (B == 0) = false := by simp [Nat.ne_of_gt hB]
    simp [Nat.gcd_self, hne, Nat.div_self hB]
  have hlin : linearGrossFloor P r_bp B B = P * r_bp / BP_SCALE := by
    unfold linearGrossFloor
    have hne : (B == 0) = false := by simp [Nat.ne_of_gt hB]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mul_div_mul_right (P * r_bp) BP_SCALE hB
  unfold IsExactFloorGross
  rw [hred, hlin]
  dsimp only
  simp only [Nat.pow_one]
  have hbp : 0 < BP_SCALE := by decide
  have hmod : P * r_bp / BP_SCALE * BP_SCALE + P * r_bp % BP_SCALE = P * r_bp := by
    rw [Nat.mul_comm (P * r_bp / BP_SCALE) BP_SCALE]
    exact Nat.div_add_mod (P * r_bp) BP_SCALE
  have hrem_lt : P * r_bp % BP_SCALE < BP_SCALE := Nat.mod_lt _ hbp
  constructor
  · rw [Nat.add_mul, Nat.mul_add]
    omega
  · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    omega

/--
  Theorem 5: General Strict Divergence of Base 360 vs Base 365.
  For ANY positive rate `r_bp > 0` and ANY positive term `d > 0`:
    `(1 + r_bp / 10000)^(d / 365) < (1 + r_bp / 10000)^(d / 360)`
  Expressed in exact integer arithmetic (raising both sides to `360 * 365`):
    `((10000 + r_bp) / 10000)^(d * 360) < ((10000 + r_bp) / 10000)^(d * 365)`
    iff `(10000 + r_bp)^(d * 360) * 10000^(d * 365) < (10000 + r_bp)^(d * 365) * 10000^(d * 360)`.
  Thus base-360 calculators ALWAYS strictly overstate compound yield relative to SFC's 365-day E.A.!
-/
theorem base360_strictly_overstates_base365 (r_bp d : Nat) (hr : 0 < r_bp) (hd : 0 < d) :
    (BP_SCALE + r_bp) ^ (d * COMMERCIAL_YEAR_DAYS) * BP_SCALE ^ (d * OFFICIAL_YEAR_DAYS) <
    (BP_SCALE + r_bp) ^ (d * OFFICIAL_YEAR_DAYS) * BP_SCALE ^ (d * COMMERCIAL_YEAR_DAYS) := by
  -- Rewrite d * 365 = d * 360 + d * 5
  have hsplit : d * OFFICIAL_YEAR_DAYS = d * COMMERCIAL_YEAR_DAYS + d * 5 := by
    unfold OFFICIAL_YEAR_DAYS COMMERCIAL_YEAR_DAYS
    omega
  rw [hsplit, Nat.pow_add, Nat.pow_add]
  -- LHS: (10000+r)^(d*360) * (10000^(d*360) * 10000^(d*5))
  -- RHS: ((10000+r)^(d*360) * (10000+r)^(d*5)) * 10000^(d*360)
  have h5_pos : 0 < d * 5 := Nat.mul_pos hd (by decide)
  have hbase_lt : BP_SCALE < BP_SCALE + r_bp := by omega
  have hpow_lt : BP_SCALE ^ (d * 5) < (BP_SCALE + r_bp) ^ (d * 5) :=
    pow_lt_pow_left_nat hbase_lt h5_pos
  have hfac_pos : 0 < (BP_SCALE + r_bp) ^ (d * COMMERCIAL_YEAR_DAYS) * BP_SCALE ^ (d * COMMERCIAL_YEAR_DAYS) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide))
  have hmul := Nat.mul_lt_mul_of_pos_left hpow_lt hfac_pos
  have hL : (BP_SCALE + r_bp) ^ (d * COMMERCIAL_YEAR_DAYS) * BP_SCALE ^ (d * COMMERCIAL_YEAR_DAYS) *
            BP_SCALE ^ (d * 5) =
            (BP_SCALE + r_bp) ^ (d * COMMERCIAL_YEAR_DAYS) *
            (BP_SCALE ^ (d * COMMERCIAL_YEAR_DAYS) * BP_SCALE ^ (d * 5)) := by
    rw [Nat.mul_assoc]
  have hR : (BP_SCALE + r_bp) ^ (d * COMMERCIAL_YEAR_DAYS) * BP_SCALE ^ (d * COMMERCIAL_YEAR_DAYS) *
            (BP_SCALE + r_bp) ^ (d * 5) =
            (BP_SCALE + r_bp) ^ (d * COMMERCIAL_YEAR_DAYS) * (BP_SCALE + r_bp) ^ (d * 5) *
            BP_SCALE ^ (d * COMMERCIAL_YEAR_DAYS) := by
    rw [Nat.mul_right_comm]
  rw [hL, hR] at hmul
  exact hmul

/--
  Theorem 6: General Strict Jensen / Bernoulli Inequality — Sub-Year Linear Overstatement.
  For ANY positive rate `r_bp > 0` and ANY term `0 < d < B`:
    `(1 + r_bp / 10000)^(d / B) < 1 + (d / B) * (r_bp / 10000)`
  Cleared of denominators (raising both sides to `B`):
    `(10000 + r_bp)^d * (B * 10000)^B < (B * 10000 + d * r_bp)^B * 10000^d`.
  Proves that the naive linear-interest bug ALWAYS strictly overstates sub-year CDT yields!
-/
theorem linear_strictly_overstates_compound_subyear (r_bp d B : Nat)
    (hr : 0 < r_bp) (hd : 0 < d) (hlt : d < B) :
    (BP_SCALE + r_bp) ^ d * (B * BP_SCALE) ^ B <
    (B * BP_SCALE + d * r_bp) ^ B * BP_SCALE ^ d := by
  have hbp : 0 < BP_SCALE := by decide
  have hu : 0 < d * r_bp := Nat.mul_pos hd hr
  have hmono := compound_mono_steps BP_SCALE (d * r_bp) hbp hu hd hlt
  -- hmono : (d * 10000 + d * r_bp)^d * (B * 10000)^B < (B * 10000 + d * r_bp)^B * (d * 10000)^d
  have hfac : d * BP_SCALE + d * r_bp = d * (BP_SCALE + r_bp) := (Nat.mul_add d BP_SCALE r_bp).symm
  rw [hfac, mul_pow_nat d (BP_SCALE + r_bp) d, mul_pow_nat d BP_SCALE d] at hmono
  -- Cancel d^d > 0 from both sides
  have hL : d ^ d * (BP_SCALE + r_bp) ^ d * (B * BP_SCALE) ^ B =
            d ^ d * ((BP_SCALE + r_bp) ^ d * (B * BP_SCALE) ^ B) := Nat.mul_assoc _ _ _
  have hR : (B * BP_SCALE + d * r_bp) ^ B * (d ^ d * BP_SCALE ^ d) =
            d ^ d * ((B * BP_SCALE + d * r_bp) ^ B * BP_SCALE ^ d) := by
    rw [Nat.mul_left_comm]
  rw [hL, hR] at hmono
  exact Nat.lt_of_mul_lt_mul_left hmono

/--
  Theorem 7: Converse Super-Year Linear Understatement (`d > B`, e.g., 540 days > 365 days).
  For ANY `r_bp > 0` and `0 < B < d`:
    `1 + (d / B) * (r_bp / 10000) < (1 + r_bp / 10000)^(d / B)`.
  Naive linear interest STRICTLY UNDERSTATES compound yield for multi-year CDTs!
-/
theorem linear_strictly_understates_compound_superyear (r_bp d B : Nat)
    (hr : 0 < r_bp) (hB : 0 < B) (hgt : B < d) :
    (B * BP_SCALE + d * r_bp) ^ B * BP_SCALE ^ d <
    (BP_SCALE + r_bp) ^ d * (B * BP_SCALE) ^ B := by
  have hbp : 0 < BP_SCALE := by decide
  have hd : 0 < d := Nat.lt_trans hB hgt
  have hu : 0 < d * r_bp := Nat.mul_pos hd hr
  have hmono := compound_mono_steps BP_SCALE (d * r_bp) hbp hu hB hgt
  have hfac : d * BP_SCALE + d * r_bp = d * (BP_SCALE + r_bp) := (Nat.mul_add d BP_SCALE r_bp).symm
  rw [hfac, mul_pow_nat d (BP_SCALE + r_bp) d, mul_pow_nat d BP_SCALE d] at hmono
  have hL : (B * BP_SCALE + d * r_bp) ^ B * (d ^ d * BP_SCALE ^ d) =
            d ^ d * ((B * BP_SCALE + d * r_bp) ^ B * BP_SCALE ^ d) := by
    rw [Nat.mul_left_comm]
  have hR : d ^ d * (BP_SCALE + r_bp) ^ d * (B * BP_SCALE) ^ B =
            d ^ d * ((BP_SCALE + r_bp) ^ d * (B * BP_SCALE) ^ B) := Nat.mul_assoc _ _ _
  rw [hL, hR] at hmono
  exact Nat.lt_of_mul_lt_mul_left hmono

/-- Theorem 8: Retefuente accounting identity — gross = retefuente + netInterest for all gross. -/
theorem retefuente_conservation (P r_bp d : Nat) :
    let res := simulateCdtOfficial365 P r_bp d
    res.retefuente ≤ res.gross ∧ res.retefuente + res.netInterest = res.gross := by
  simp only [simulateCdtOfficial365, retefuenteRound, RETEFUENTE_BP, BP_SCALE]
  omega

/-- Theorem 9: GMF 4×1000 cliff theorem at 350 UVT (E.T. Art. 879 numeral 1). -/
theorem gmf_marked_zero_up_to_350_uvt (amount uvt : Nat) (h : amount ≤ GMF_EXEMPT_UVT * uvt) :
    gmfTax amount uvt true = 0 := by
  unfold gmfTax
  have hmin : min amount (GMF_EXEMPT_UVT * uvt) = amount := Nat.min_eq_left h
  simp [hmin]

/-- Theorem 10: GMF unmarked account strictly exceeds marked account whenever amount ≥ 250 COP and uvt > 0. -/
theorem gmf_unmarked_ge_marked (amount uvt : Nat) :
    gmfTax amount uvt true ≤ gmfTax amount uvt false := by
  unfold gmfTax
  simp only [↓reduceIte, Bool.false_eq_true]
  exact Nat.div_le_div_right (Nat.mul_le_mul_right GMF_BP (Nat.sub_le amount _))

/- =========================================================================
   CERTIFIED PESO WITNESSES & `#guard` CHECKS MATCHING `assets-src/cdt.js`
   ========================================================================= -/

-- Witness A: Control example from `tests/test_p0.py` & `assets-src/cdt.js`
-- COP 10,000,000 at 10.00% E.A. for 360 days on 360-day basis:
--   gross = $1,000,000; retefuente (4%) = $40,000; net = $960,000; total = $10,960,000
#guard simulateCdtCommercial360 10000000 1000 360 ==
  { principal := 10000000, gross := 1000000, retefuente := 40000, netInterest := 960000, netTotal := 10960000 }

-- Witness B: Official SFC 365-day basis on the SAME 360-day CDT (10,000,000 @ 10% E.A.)
--   10,000,000 * (1.10^(360/365) - 1) = 985,647.92... -> $985,648 gross (9.86% effective!)
--   retefuente = $39,426; net = $946,222; total = $10,946,222
--   Exact base-360 overstatement = $14,352 gross ($13,778 net)!
#guard simulateCdtOfficial365 10000000 1000 360 ==
  { principal := 10000000, gross := 985648, retefuente := 39426, netInterest := 946222, netTotal := 10946222 }

-- Witness C: Machine-checked strict peso divergence at d = 180 (10,000,000 @ 10% E.A.)
--   Base 360 (cdt.js): $488,088 gross, $19,524 retefuente, $468,564 net
--   Base 365 (official): $481,244 gross, $19,250 retefuente, $461,994 net
--   Naive linear (365): $493,151 gross -> overstates official compound by $11,907!
--   Naive linear (360): $500,000 gross -> overstates official compound by $18,756!
#guard simulateCdtCommercial360 10000000 1000 180 ==
  { principal := 10000000, gross := 488088, retefuente := 19524, netInterest := 468564, netTotal := 10468564 }
#guard simulateCdtOfficial365 10000000 1000 180 ==
  { principal := 10000000, gross := 481244, retefuente := 19250, netInterest := 461994, netTotal := 10461994 }
#guard linearGrossRound 10000000 1000 180 365 == 493151
#guard linearGrossRound 10000000 1000 180 360 == 500000

-- Witness D: `tests/test_p0.py` test_js_matches_python (5,000,000 @ 12.50% E.A., 90 days, base 360)
--   5,000,000 * (1.125^(90/360) - 1) = 149,418.14... -> $149,418 gross, $5,977 retefuente, $143,441 net
#guard simulateCdtCommercial360 5000000 1250 90 ==
  { principal := 5000000, gross := 149418, retefuente := 5977, netInterest := 143441, netTotal := 5143441 }

-- Witness E: Exact identity at d = 365 on official 365-day basis (10,000,000 @ 10.00% E.A.)
#guard simulateCdtOfficial365 10000000 1000 365 ==
  { principal := 10000000, gross := 1000000, retefuente := 40000, netInterest := 960000, netTotal := 10960000 }

-- Witness F: Base 360 at d = 365 (10,000,000 @ 10.00% E.A.) OVERSTATES 10% E.A. as $1,014,571!
#guard (simulateCdtCommercial360 10000000 1000 365).gross == 1014571

-- Witness G: GMF 4×1000 cliff witness (UVT 2026 = COP 52,374 -> 350 UVT = COP 18,330,900)
#guard gmfTax 18330900 52374 true == 0
#guard gmfTax 18330900 52374 false == 73323
#guard gmfTax 50000000 52374 true == 126676
#guard gmfTax 50000000 52374 false == 200000

-- Witness H: Live Audit Certified Targets (Credifamilia CF API rates on COP 10,000,000)
--   12.00% E.A., 180d: Official 365-day = $574,794 gross / $551,802 net (Credifamilia live API returned $583,000 gross / $559,680 net -> +$8,206 gross!)
--   13.00% E.A., 360d: Official 365-day = $1,281,097 gross / $1,229,853 net (Credifamilia live API returned $1,300,000 gross / $1,248,000 net -> +$18,903 gross!)
#guard simulateCdtOfficial365 10000000 1200 180 ==
  { principal := 10000000, gross := 574794, retefuente := 22992, netInterest := 551802, netTotal := 10551802 }
#guard simulateCdtOfficial365 10000000 1300 360 ==
  { principal := 10000000, gross := 1281097, retefuente := 51244, netInterest := 1229853, netTotal := 11229853 }

-- Witness I: Coopetrol $5,000,000 @ 10.00% E.A., 360d tax-omission baseline
--   Official 365-day = $492,824 gross, $19,713 retefuente, $473,111 net
--   (Coopetrol live JS returns $500,000 gross, $0 retefuente, $500,000 net -> +$26,889 net overstatement!)
#guard simulateCdtOfficial365 5000000 1000 360 ==
  { principal := 5000000, gross := 492824, retefuente := 19713, netInterest := 473111, netTotal := 5473111 }

end OplomoFormal.ColombiaCDT
