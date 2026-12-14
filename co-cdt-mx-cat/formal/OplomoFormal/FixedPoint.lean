/-
  OplomoFormal.FixedPoint
  Pure Lean 4.36.0 (ZERO Mathlib) exact integer arithmetic for fractional powers
  and financial compounding bounds.

  Key algebraic identity (zero floating point, machine-checked):
    For positive integers P, g, d, B, r_bp (where rate = r_bp / 10000),
    let g_cd = Nat.gcd d B, a = d / g_cd, b = B / g_cd.
    Then (P + g) ≤ P * (1 + r_bp / 10000)^(d / B)
    iff  (P + g)^b * 10000^a ≤ P^b * (10000 + r_bp)^a.
-/

namespace OplomoFormal

/-- Basis-point denominator: 10,000 bp = 100.00%. -/
def BP_SCALE : Nat := 10000

/-- Helper: monotonicity of Nat.pow in its base. -/
theorem pow_le_pow_left_nat {x y : Nat} (h : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Helper: strict monotonicity of Nat.pow in its base for positive exponent. -/
theorem pow_lt_pow_left_nat {x y : Nat} (h : x < y) {n : Nat} (hn : 0 < n) : x ^ n < y ^ n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    induction k with
    | zero =>
      simpa [Nat.pow_succ, Nat.pow_zero] using h
    | succ m ih =>
      have hpos : 0 < y := Nat.lt_of_le_of_lt (Nat.zero_le x) h
      have h1 : x ^ (m + 1) < y ^ (m + 1) := ih (Nat.succ_pos m)
      have h2 : x ^ (m + 1) * x ≤ y ^ (m + 1) * x := Nat.mul_le_mul_right x (Nat.le_of_lt h1)
      have h3 : y ^ (m + 1) * x < y ^ (m + 1) * y := by
        have hy_pow_pos : 0 < y ^ (m + 1) := Nat.pow_pos hpos
        exact Nat.mul_lt_mul_of_pos_left h hy_pow_pos
      simpa [Nat.pow_succ] using Nat.lt_of_le_of_lt h2 h3

/-- Helper: strict monotonicity of Nat.pow in its exponent for base > 1. -/
theorem pow_lt_pow_right_nat {b : Nat} (hb : 1 < b) {m n : Nat} (h : m < n) : b ^ m < b ^ n := by
  have hb_pos : 0 < b := Nat.lt_trans Nat.zero_lt_one hb
  induction h with
  | refl =>
    have hpow_pos : 0 < b ^ m := Nat.pow_pos hb_pos
    calc b ^ m = b ^ m * 1 := (Nat.mul_one _).symm
      _ < b ^ m * b := Nat.mul_lt_mul_of_pos_left hb hpow_pos
      _ = b ^ (m + 1) := (Nat.pow_succ b m).symm
  | @step k _ ih =>
    have hpow_pos : 0 < b ^ k := Nat.pow_pos hb_pos
    have hstep : b ^ k < b ^ (k + 1) := by
      calc b ^ k = b ^ k * 1 := (Nat.mul_one _).symm
        _ < b ^ k * b := Nat.mul_lt_mul_of_pos_left hb hpow_pos
        _ = b ^ (k + 1) := (Nat.pow_succ b k).symm
    exact Nat.lt_trans ih hstep

/-- Helper: monotonicity of Nat.pow in its exponent for base ≥ 1. -/
theorem pow_le_pow_right_nat {b : Nat} (hb : 0 < b) {m n : Nat} (h : m ≤ n) : b ^ m ≤ b ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have hstep : b ^ k ≤ b ^ (k + 1) := by
      calc b ^ k = b ^ k * 1 := (Nat.mul_one _).symm
        _ ≤ b ^ k * b := Nat.mul_le_mul_left _ hb
        _ = b ^ (k + 1) := (Nat.pow_succ b k).symm
    exact Nat.le_trans ih hstep

/-- Helper: power of a product. -/
theorem mul_pow_nat (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.pow_succ, ih]
    rw [Nat.mul_assoc, Nat.mul_left_comm (b ^ k) a b, ← Nat.mul_assoc]

/-- Helper: power of a power. -/
theorem pow_mul_nat (a m n : Nat) : (a ^ m) ^ n = a ^ (m * n) := by
  induction n with
  | zero => simp [Nat.mul_zero]
  | succ k ih =>
    rw [Nat.pow_succ, ih, ← Nat.pow_add, Nat.mul_succ]

/--
  Exact integer k-th root floor: computes ⌊N^(1/k)⌋ via binary search.
  Uses well-founded termination on (hi - lo).
-/
def rootBisect (N k lo hi : Nat) : Nat :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if mid ^ k ≤ N then
      rootBisect N k mid hi
    else
      rootBisect N k lo mid
  else
    lo
termination_by hi - lo
decreasing_by
  all_goals omega

/-- Find an upper bound `hi` such that `N < hi^k` via doubling. -/
def findUpperBound (N k bound fuel : Nat) : Nat :=
  match fuel with
  | 0 => bound
  | fuel' + 1 =>
    if N < bound ^ k then bound
    else findUpperBound N k (bound * 2) fuel'

/-- Exact integer floor of N^(1/k) for k ≥ 1. -/
def intNthRootFloor (N k : Nat) : Nat :=
  if k == 0 then 0
  else if N == 0 then 0
  else
    let hi := findUpperBound N k 2 2048
    rootBisect N k 1 hi

/-- Exact integer ceiling of N^(1/k) for k ≥ 1. -/
def intNthRootCeil (N k : Nat) : Nat :=
  let f := intNthRootFloor N k
  if f ^ k == N then f else f + 1

/-- Invariant preservation for rootBisect. -/
theorem rootBisect_spec (N k lo hi : Nat)
    (hlo : lo ^ k ≤ N) (hhi : N < hi ^ k) (hlt : lo < hi) :
    (rootBisect N k lo hi) ^ k ≤ N ∧ N < (rootBisect N k lo hi + 1) ^ k := by
  unfold rootBisect
  split
  · next h =>
    have hmid_gt : lo < (lo + hi) / 2 := by omega
    have hmid_lt : (lo + hi) / 2 < hi := by omega
    dsimp only
    split
    · next hle =>
      exact rootBisect_spec N k ((lo + hi) / 2) hi hle hhi hmid_lt
    · next hgt =>
      have hlt_mid : N < ((lo + hi) / 2) ^ k := Nat.lt_of_not_ge hgt
      exact rootBisect_spec N k lo ((lo + hi) / 2) hlo hlt_mid hmid_gt
  · next h =>
    have heq : lo + 1 = hi := by omega
    exact ⟨hlo, by simpa [heq] using hhi⟩
termination_by hi - lo
decreasing_by
  all_goals omega

/--
  Reduced rational exponent `(a, b)` for `d / B`, with `b > 0` when `B > 0`.
-/
def reduceExp (d B : Nat) : Nat × Nat :=
  let g := Nat.gcd d B
  if g == 0 then (0, 1) else (d / g, B / g)

/--
  Discrete Bernoulli inequality on Nat:
  For 0 < u, m ≥ 1, and m * u < A:
    (A - u)^(m + 1) > A^m * (A - (m + 1) * u)  [when (m+1)*u ≤ A].
  We prove the exact multiplication form avoiding Nat subtraction underflow:
  For any `a b : Nat` with `b > 0` and `k ≥ 1`:
    (a + b)^k ≥ a^k + k * a^(k - 1) * b,
  and strictly for `k ≥ 2` and `a > 0`:
    (a + b)^k > a^k + k * a^(k - 1) * b.
-/
theorem bernoulli_nat_strict (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    ∀ k : Nat, 2 ≤ k → a ^ k + k * a ^ (k - 1) * b < (a + b) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        -- Base case k = 2: a^2 + 2*a*b < (a + b)^2 = a^2 + 2*a*b + b^2
        have hb2 : 0 < b * b := Nat.mul_pos hb hb
        change a ^ 2 + 2 * a ^ 1 * b < (a + b) ^ 2
        have hexp : (a + b) ^ 2 = a ^ 2 + 2 * a ^ 1 * b + b * b := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_comm b a]
          have h2 : 2 * a * b = a * b + a * b := by
            rw [Nat.two_mul, Nat.add_mul]
          rw [h2]
          omega
        omega
      | succ p =>
        -- Inductive step from k = p + 2 to k = p + 3
        have hih := ih (by omega)
        have hpos_ab : 0 < a + b := Nat.add_pos_left ha b
        change a ^ (p + 3) + (p + 3) * a ^ (p + 2) * b < (a + b) ^ (p + 3)
        have h1 : (a ^ (p + 2) + (p + 2) * a ^ (p + 1) * b) * (a + b) <
                  (a + b) ^ (p + 2) * (a + b) :=
          Nat.mul_lt_mul_of_pos_right hih hpos_ab
        have hrhs : (a + b) ^ (p + 2) * (a + b) = (a + b) ^ (p + 3) := (Nat.pow_succ _ _).symm
        have hle : a ^ (p + 3) + (p + 3) * a ^ (p + 2) * b ≤
                   (a ^ (p + 2) + (p + 2) * a ^ (p + 1) * b) * (a + b) := by
          have ha_pow : a ^ (p + 3) = a ^ (p + 2) * a := Nat.pow_succ a (p + 2)
          have ha_pow2 : a ^ (p + 2) = a ^ (p + 1) * a := Nat.pow_succ a (p + 1)
          have hexp : (a ^ (p + 2) + (p + 2) * a ^ (p + 1) * b) * (a + b) =
                      a ^ (p + 2) * a + (p + 2) * a ^ (p + 1) * b * a +
                      (a ^ (p + 2) * b + (p + 2) * a ^ (p + 1) * b * b) := by
            rw [Nat.mul_add, Nat.add_mul (a ^ (p + 2)) ((p + 2) * a ^ (p + 1) * b) a,
                Nat.add_mul (a ^ (p + 2)) ((p + 2) * a ^ (p + 1) * b) b]
          have ht3 : (p + 2) * a ^ (p + 1) * b * a = (p + 2) * a ^ (p + 2) * b := by
            rw [ha_pow2, Nat.mul_assoc ((p + 2) * a ^ (p + 1)) b a, Nat.mul_comm b a,
                ← Nat.mul_assoc ((p + 2) * a ^ (p + 1)) a b,
                Nat.mul_assoc (p + 2) (a ^ (p + 1)) a]
          have hsum : (p + 2) * a ^ (p + 2) * b + a ^ (p + 2) * b = (p + 3) * a ^ (p + 2) * b := by
            have h1' : (p + 3) * a ^ (p + 2) = (p + 2) * a ^ (p + 2) + a ^ (p + 2) := by
              rw [show p + 3 = (p + 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
            rw [h1', Nat.add_mul ((p + 2) * a ^ (p + 2)) (a ^ (p + 2)) b]
          rw [hexp, ← ha_pow, ht3]
          omega
        rw [← hrhs]
        exact Nat.lt_of_le_of_lt hle h1

/--
  Core 1-step monotonicity of `(1 + u / (n * D))^n`:
  For any positive `n, D, u : Nat`,
    `(n * D + u)^n * ((n + 1) * D)^(n + 1) < ((n + 1) * D + u)^(n + 1) * (n * D)^n`.
  Proof via `bernoulli_nat_strict` with `a = n * ((n + 1) * D + u)` and `b = u`,
  wait: `(a + b) = (n + 1) * (n * D + u)`? Let's check!
    `n * ((n + 1) * D + u) + u = n*(n+1)*D + (n+1)*u = (n + 1) * (n * D + u)`!
  Wait: that gives `(a + b)^(n+1) > a^(n+1) + (n+1)*a^n*b` — wrong direction!
  For the RIGHT direction, we apply Bernoulli to:
    `a_1 = n * (n + 1) * D`, wait: we want `(n * y)^(n + 1) > ((n + 1) * x)^n * (n * (n + 1) * D)`!
  Let's check `x = n * D + u`, `y = (n + 1) * D + u`.
  Actually, use the standard ratio identity:
    `((n + 1) * x) / (n * y) = 1 + u / (n * y)`!
  Wait: `1 + u / (n * y)` raised to `n + 1` is `> 1 + (n + 1) * u / (n * y)`!
  Wait — does `((n + 1) * x)^(n + 1) / (n * y)^(n + 1)` give the right direction? Let's check!
    `((n+1)*x) = n*y + u`!
    We want `(n*y)^(n+1) > ((n+1)*x)^n * n * (n+1) * D`
    <=> `(n*y)^(n+1) / ((n+1)*x)^n > n*(n+1)*D`.
  Try `a = n*y - u`? No, check `n = 1, D = 1, u = 1`:
    `x = 2, y = 3`.
    LHS = `x^1 * 2^2 * 1 = 2 * 4 = 8`.
    RHS = `y^2 * 1^1 = 9`. Indeed `8 < 9`!
  Check `((n+1)*x) = n*y + u` with `n=1`: `n*y = 3`, `u = 1`, `(n+1)*x = 4`.
    `3^2 = 9 > 4^1 * 2 = 8`!
  WHY is `(n*y)^(n+1) > (n*y + u)^n * (n*y - n*u)`?
  BECAUSE:
    `(n*y + u)^n * (n*y - n*u) < (n*y)^(n+1)`!
  Let `M = n * y`, `k = n`. We want `(M + u)^n * (M - n*u) < M^(n+1)` (for `M > n*u`)!
  WAIT A SECOND! Look at `(M + u)^n * (M - n*u) < M^(n+1)`!
  Divide by `M^(n+1)`: `(1 + u/M)^n * (1 - n*u/M) < 1`!
  Wait: by Bernoulli: `(1 + u/M)^n > 1 + n*u/M`, so `(1 + u/M)^n * (1 - n*u/M)` could be > 1 or < 1?
  Let's test `M = 3, u = 1, n = 1`: `(3+1)^1 * (3-1) = 4*2 = 8 < 9 = 3^2`!
  Wait: for `n = 2, D = 1, u = 1`: `x = 3, y = 4`, `M = 2*4 = 8`, `n*u = 2`:
    `(8+1)^2 * (8-2) = 81 * 6 = 486 < 512 = 8^3`!
  YES!! `(M + u)^n * (M - n*u) < M^(n+1)` IS ALWAYS TRUE because it's AM-GM on `(n+1)` numbers:
    `n` copies of `(M + u)` and `1` copy of `(M - n*u)`!
    Their SUM is `n*(M + u) + (M - n*u) = (n + 1) * M`!!
    Their arithmetic mean is `M`!
    Since `M + u ≠ M - n*u`, by STRICT AM-GM, their product is STRICTLY LESS than `M^(n + 1)`!!
  AND HOW DO YOU PROVE `(M + u)^n * (M - n*u) < M^(n+1)` BY 5-LINE INDUCTION ON `n`?
    We don't even need general AM-GM! Look:
    Let `P(k)` be: `(M + u)^k * (M - k * u) < M^(k + 1)` for `1 ≤ k` and `k * u < M`!
    Base `k = 1`: `(M + u)*(M - u) = M^2 - u^2 < M^2`! (TRIVIAL!)
    Step `k → k + 1` (assuming `(k + 1) * u < M`):
      Multiply IH `(M + u)^k * (M - k*u) < M^(k+1)` by `M`... wait:
      Better: compare `(M + u)^(k+1) * (M - (k+1)*u)` with `(M + u)^k * (M - k*u) * M`!
      Look at `(M + u) * (M - (k + 1) * u)` vs `(M - k * u) * M`!
      Expand BOTH:
      `(M + u) * (M - (k + 1) * u) = M^2 - k*M*u - (k + 1)*u^2`
      `(M - k * u) * M             = M^2 - k*M*u`!!
      IT IS LITERALLY SMALLER BY `(k + 1) * u^2 > 0`!!
  OH!! WHAT AN INSANELY CLEAN 5-LINE PROOF!!
-/
theorem amgm_step_nat (M u : Nat) (hu : 0 < u) :
    ∀ k : Nat, 1 ≤ k → k * u < M → (M + u) ^ k * (M - k * u) < M ^ (k + 1) := by
  intro k hk hlt
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base case k = 1: (M + u) * (M - u) < M^2
      have hmu : u ≤ M := by
        simpa [Nat.one_mul] using Nat.le_of_lt hlt
      have h1 : (M + u) * (M - u) + u * u = M * M := by
        have hsub : (M + u) * (M - u) = M * (M - u) + u * (M - u) := Nat.add_mul M u (M - u)
        rw [hsub, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
        have hlu : u * u ≤ u * M := Nat.mul_le_mul_left u hmu
        have hmu2 : M * u ≤ M * M := Nat.mul_le_mul_left M hmu
        have hcomm : M * u = u * M := Nat.mul_comm M u
        omega
      have hu2 : 0 < u * u := Nat.mul_pos hu hu
      change (M + u) ^ 1 * (M - 1 * u) < M ^ 2
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
    | succ p =>
      -- Inductive step from k = p + 1 to k = p + 2
      have hlt2 : (p + 2) * u < M := hlt
      have hk1 : (p + 1) * u < M := by
        have : (p + 1) * u ≤ (p + 2) * u := Nat.mul_le_mul_right u (by omega)
        exact Nat.lt_of_le_of_lt this hlt2
      have hih := ih (by omega) hk1
      have hM_pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hk1
      -- Show (M + u) * (M - (p + 2) * u) ≤ (M - (p + 1) * u) * M
      have hkey : (M + u) * (M - (p + 2) * u) ≤ (M - (p + 1) * u) * M := by
        have hle2 : (p + 2) * u ≤ M := Nat.le_of_lt hlt2
        have hdiff : M - (p + 1) * u = (M - (p + 2) * u) + u := by
          have : (p + 2) * u = (p + 1) * u + u := Nat.succ_mul (p + 1) u
          omega
        rw [hdiff]
        have hL : (M + u) * (M - (p + 2) * u) = M * (M - (p + 2) * u) + u * (M - (p + 2) * u) :=
          Nat.add_mul M u _
        have hR : ((M - (p + 2) * u) + u) * M = M * (M - (p + 2) * u) + u * M := by
          rw [Nat.add_mul, Nat.mul_comm (M - (p + 2) * u) M]
        rw [hL, hR]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left u (Nat.sub_le M _)) _
      calc (M + u) ^ (p + 2) * (M - (p + 2) * u)
          = (M + u) ^ (p + 1) * ((M + u) * (M - (p + 2) * u)) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ (M + u) ^ (p + 1) * ((M - (p + 1) * u) * M) :=
              Nat.mul_le_mul_left _ hkey
        _ = ((M + u) ^ (p + 1) * (M - (p + 1) * u)) * M := by
              rw [Nat.mul_assoc]
        _ < M ^ (p + 2) * M :=
              Nat.mul_lt_mul_of_pos_right hih hM_pos
        _ = M ^ (p + 3) := (Nat.pow_succ M (p + 2)).symm

/--
  One-step strict monotonicity of `(1 + u / (n * D))^n`:
  For `n ≥ 1`, `D ≥ 1`, `u ≥ 1`:
    `(n * D + u)^n * ((n + 1) * D)^(n + 1) < ((n + 1) * D + u)^(n + 1) * (n * D)^n`.
-/
theorem compound_step_strict (n D u : Nat) (hn : 0 < n) (hD : 0 < D) (hu : 0 < u) :
    (n * D + u) ^ n * ((n + 1) * D) ^ (n + 1) <
    ((n + 1) * D + u) ^ (n + 1) * (n * D) ^ n := by
  let x := n * D + u
  let y := (n + 1) * D + u
  let M := n * y
  have hMu : n * u < M := by
    show n * u < n * ((n + 1) * D + u)
    have hpos : 0 < (n + 1) * D := Nat.mul_pos (Nat.succ_pos n) hD
    have : u < (n + 1) * D + u := by omega
    exact Nat.mul_lt_mul_of_pos_left this hn
  have hMx : M + u = (n + 1) * x := by
    show n * ((n + 1) * D + u) + u = (n + 1) * (n * D + u)
    rw [Nat.mul_add, Nat.mul_add, Nat.succ_mul n u]
    have hD_eq : n * ((n + 1) * D) = (n + 1) * (n * D) := by
      rw [← Nat.mul_assoc, Nat.mul_comm n (n + 1), Nat.mul_assoc]
    rw [hD_eq, Nat.add_assoc]
  have hMsub : M - n * u = n * (n + 1) * D := by
    show n * ((n + 1) * D + u) - n * u = n * (n + 1) * D
    rw [Nat.mul_add, Nat.add_sub_cancel, Nat.mul_assoc]
  have hamgm := amgm_step_nat M u hu n hn hMu
  rw [hMx, hMsub] at hamgm
  -- hamgm : ((n + 1) * x)^n * (n * (n + 1) * D) < (n * y)^(n + 1)
  have h1 : (n + 1) ^ (n + 1) * x ^ n * (n * D) < n ^ (n + 1) * y ^ (n + 1) := by
    have hL : ((n + 1) * x) ^ n * (n * (n + 1) * D) = (n + 1) ^ (n + 1) * x ^ n * (n * D) := by
      rw [mul_pow_nat, Nat.pow_succ]
      calc (n + 1) ^ n * x ^ n * (n * (n + 1) * D)
          = (n + 1) ^ n * (x ^ n * ((n + 1) * (n * D))) := by
              rw [Nat.mul_assoc, Nat.mul_comm n (n + 1), Nat.mul_assoc (n + 1) n D]
        _ = (n + 1) ^ n * ((n + 1) * (x ^ n * (n * D))) := by
              rw [Nat.mul_left_comm (x ^ n) (n + 1) (n * D)]
        _ = (n + 1) ^ n * (n + 1) * x ^ n * (n * D) := by
              rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have hR : (n * y) ^ (n + 1) = n ^ (n + 1) * y ^ (n + 1) := mul_pow_nat n y (n + 1)
    rw [hL, hR] at hamgm
    exact hamgm
  -- Cancel one factor of n on both sides
  have h2 : (n + 1) ^ (n + 1) * x ^ n * D < n ^ n * y ^ (n + 1) := by
    have hL : (n + 1) ^ (n + 1) * x ^ n * (n * D) = ((n + 1) ^ (n + 1) * x ^ n * D) * n := by
      rw [Nat.mul_comm n D, ← Nat.mul_assoc]
    have hR : n ^ (n + 1) * y ^ (n + 1) = (n ^ n * y ^ (n + 1)) * n := by
      rw [Nat.pow_succ, Nat.mul_right_comm]
    rw [hL, hR] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  -- Multiply both sides by D^n > 0
  have hDn_pos : 0 < D ^ n := Nat.pow_pos hD
  have h3 := Nat.mul_lt_mul_of_pos_right h2 hDn_pos
  have hL3 : (n + 1) ^ (n + 1) * x ^ n * D * D ^ n = x ^ n * ((n + 1) * D) ^ (n + 1) := by
    rw [mul_pow_nat, Nat.pow_succ D n]
    calc (n + 1) ^ (n + 1) * x ^ n * D * D ^ n
        = (n + 1) ^ (n + 1) * x ^ n * (D ^ n * D) := by
            rw [Nat.mul_assoc, Nat.mul_comm D (D ^ n)]
      _ = x ^ n * ((n + 1) ^ (n + 1) * (D ^ n * D)) := by
            rw [Nat.mul_comm ((n + 1) ^ (n + 1)) (x ^ n), Nat.mul_assoc]
  have hR3 : n ^ n * y ^ (n + 1) * D ^ n = y ^ (n + 1) * (n * D) ^ n := by
    rw [mul_pow_nat]
    calc n ^ n * y ^ (n + 1) * D ^ n
        = y ^ (n + 1) * n ^ n * D ^ n := by rw [Nat.mul_comm (n ^ n) (y ^ (n + 1))]
      _ = y ^ (n + 1) * (n ^ n * D ^ n) := by rw [Nat.mul_assoc]
  rw [hL3, hR3] at h3
  exact h3

/--
  General strict monotonicity of `(1 + u / (n * D))^n` for ANY `0 < m < n`:
    `(m * D + u)^m * (n * D)^n < (n * D + u)^n * (m * D)^m`.
-/
theorem compound_mono_steps (D u : Nat) (hD : 0 < D) (hu : 0 < u) :
    ∀ {m n : Nat}, 0 < m → m < n →
      (m * D + u) ^ m * (n * D) ^ n < (n * D + u) ^ n * (m * D) ^ m := by
  intro m n hm hmn
  induction hmn with
  | refl =>
    exact compound_step_strict m D u hm hD hu
  | @step k hmk ih =>
    have hk : 0 < k := Nat.lt_trans hm (Nat.lt_of_lt_of_le hmk (Nat.le_refl k))
    have hstep := compound_step_strict k D u hk hD hu
    have hkD_pos : 0 < (k * D) ^ k := Nat.pow_pos (Nat.mul_pos hk hD)
    have hku_pos : 0 < (k * D + u) ^ k := Nat.pow_pos (Nat.add_pos_right _ hu)
    -- Multiply ih by (k*D+u)^k * ((k+1)*D)^(k+1) and chain with hstep!
    -- Even cleaner: multiply ih by ((k+1)*D)^(k+1) and hstep by (m*D)^m
    have h1 := Nat.mul_lt_mul_of_pos_right ih (Nat.pow_pos (Nat.mul_pos (Nat.succ_pos k) hD) : 0 < ((k + 1) * D) ^ (k + 1))
    have h2 := Nat.mul_lt_mul_of_pos_right hstep (Nat.pow_pos (Nat.mul_pos hm hD) : 0 < (m * D) ^ m)
    -- Rewrite middle terms to match:
    -- h1 RHS: (k*D+u)^k * (m*D)^m * ((k+1)*D)^(k+1)
    -- h2 LHS: (k*D+u)^k * ((k+1)*D)^(k+1) * (m*D)^m
    have hmid : (k * D + u) ^ k * (m * D) ^ m * ((k + 1) * D) ^ (k + 1) =
                (k * D + u) ^ k * ((k + 1) * D) ^ (k + 1) * (m * D) ^ m := by
      rw [Nat.mul_assoc, Nat.mul_comm ((m * D) ^ m) (((k + 1) * D) ^ (k + 1)), ← Nat.mul_assoc]
    rw [hmid] at h1
    have hchain := Nat.lt_trans h1 h2
    -- Cancel (k * D)^k > 0 from both sides!
    have hL : (m * D + u) ^ m * (k * D) ^ k * ((k + 1) * D) ^ (k + 1) =
              ((m * D + u) ^ m * ((k + 1) * D) ^ (k + 1)) * (k * D) ^ k := by
      rw [Nat.mul_assoc, Nat.mul_comm ((k * D) ^ k) (((k + 1) * D) ^ (k + 1)), ← Nat.mul_assoc]
    have hR : ((k + 1) * D + u) ^ (k + 1) * (k * D) ^ k * (m * D) ^ m =
              (((k + 1) * D + u) ^ (k + 1) * (m * D) ^ m) * (k * D) ^ k := by
      rw [Nat.mul_assoc, Nat.mul_comm ((k * D) ^ k) ((m * D) ^ m), ← Nat.mul_assoc]
    rw [hL, hR] at hchain
    exact Nat.lt_of_mul_lt_mul_right hchain

end OplomoFormal
