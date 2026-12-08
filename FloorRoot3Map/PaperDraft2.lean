/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.Defs
public import FloorRoot3Map.DoubleOdd
public import FloorRoot3Map.NoAllOdd
public import FloorRoot3Map.BlockBound
public import FloorRoot3Map.Sqrt2Descent
public import FloorRoot3Map.CycleIneq
public import FloorRoot3Map.WorkedOrbits
public import FloorRoot3Map.DescentSweep
public import FloorRoot3Map.CycleExclusion
public import FloorRoot3Map.Main

import Mathlib.Tactic

/-!
# Draft 2/3 Headline Alignment Bundles and Sibling Completeness for `FloorRoot3Map`

Pure-kernel, 100% additive 1-to-1 alignment module for *Structural Bounds and Evidence for the
Floor-√3 Halving Map* (`floor-root-3-map`). All 11 upstream files (`FloorRoot3Map.lean` and
`FloorRoot3Map/{Defs,DoubleOdd,NoAllOdd,BlockBound,Sqrt2Descent,CycleIneq,DescentSweep,
WorkedOrbits,CycleExclusion,Main}.lean`) preserve their exact theorem statements and proofs
(with only comment-level docstring refinements in `Defs.lean`).

Additions:
- `T_round3_odd_eq_round` and `T_round3_odd_unique_nearest_int`: proves that the integer formula
  `(Nat.sqrt (12 * n ^ 2) + 1) / 2` equals the unique nearest integer to `n * √3` for odd `n`.
- `Tceil3_le_200_enters_four_cycles` and `Tround3_le_200_enters_two_cycles`: proves in the pure
  Lean 4 kernel that every start `n ∈ [1, 200]` enters one of the 4 cycles of `T_ceil3` (least
  members `1, 3, 19, 37`, lengths `2, 2, 18, 9`) and one of the 2 cycles of `T_round3` (least
  members `1, 49`, lengths `2, 52`), respectively.
- `pair_53_42_survives_prop5`: numerical witness showing `(a, b) = (53, 42)` satisfies the
  Proposition 5 logarithmic inequality at `n_min = 29,308` (near the `L < 1,192` upper bound `29,309`).
- `conjecture_implies_unique_cycle` and `conjecture_implies_eventually_one`: formal implications
  from the open conjecture `FloorRoot3Conjecture` (the conjecture itself remains open).
- Six 1-to-1 headline alignment bundles (`paper_thm1_double_odd`, `paper_thm2_no_all_odd`,
  `paper_thm3_block_bound`, `paper_thm4_sqrt2_descent`, `paper_prop5_cycle_ineq`,
  `paper_prop6_cycle_exclusion`).
-/

@[expose] public section

namespace FloorRoot3Map

/-! ## Section 1: Exact Nearest-Integer Characterization of `T_round3` -/

/-- For every odd `n ≥ 1`, `T_round3 n = (Nat.sqrt (12 * n ^ 2) + 1) / 2` lies strictly within
`1 / 2` of `n * √3` (so it is the exact round-to-nearest integer of `n * √3`). -/
theorem T_round3_odd_eq_round {n : ℕ} (hodd : n % 2 = 1) :
    |((T_round3 n : ℕ) : ℝ) - (n : ℝ) * Real.sqrt 3| < 1 / 2 := by
  have hn1 : 1 ≤ n := by omega
  have hne0 : n % 2 ≠ 0 := by omega
  have hdef : T_round3 n = (Nat.sqrt (12 * n ^ 2) + 1) / 2 := by
    unfold T_round3; simp [hne0]
  rw [hdef]
  set w := Nat.sqrt (12 * n ^ 2)
  have hlo : w * w ≤ 12 * n ^ 2 := Nat.sqrt_le (12 * n ^ 2)
  have hhi : 12 * n ^ 2 < (w + 1) * (w + 1) := Nat.lt_succ_sqrt (12 * n ^ 2)
  have hne_sq : w ^ 2 ≠ 12 * n ^ 2 := by
    have h12 : 12 * n ^ 2 = 3 * (2 * n) ^ 2 := by ring
    rw [h12]
    exact not_sq_three_mul_sq (by omega) w
  have hlo_strict : w * w < 12 * n ^ 2 := lt_of_le_of_ne hlo (by simpa [sq] using hne_sq)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hprod_pos : 0 ≤ 2 * (n : ℝ) * Real.sqrt 3 := by positivity
  have hw_lo : (w : ℝ) < 2 * (n : ℝ) * Real.sqrt 3 := by
    have hsq : (w : ℝ) ^ 2 < (2 * (n : ℝ) * Real.sqrt 3) ^ 2 := by
      have hcast : (w : ℝ) * (w : ℝ) < 12 * (n : ℝ) ^ 2 := by exact_mod_cast hlo_strict
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) w]
  have hw_hi : 2 * (n : ℝ) * Real.sqrt 3 < (w : ℝ) + 1 := by
    have hsq : (2 * (n : ℝ) * Real.sqrt 3) ^ 2 < ((w : ℝ) + 1) ^ 2 := by
      have hcast : 12 * (n : ℝ) ^ 2 < ((w : ℝ) + 1) * ((w : ℝ) + 1) := by exact_mod_cast hhi
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) w]
  set k := (w + 1) / 2
  rw [abs_lt]
  by_cases hwe : w % 2 = 0
  · have hwk : w = 2 * k := by omega
    have hwkR : (w : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hwk
    constructor <;> linarith
  · have hwk : w + 1 = 2 * k := by omega
    have hwkR : (w : ℝ) + 1 = 2 * (k : ℝ) := by exact_mod_cast hwk
    constructor <;> linarith

/-- For every odd `n ≥ 1`, `T_round3 n` is the unique strict nearest integer to `n * √3`. -/
theorem T_round3_odd_unique_nearest_int {n : ℕ} (hodd : n % 2 = 1)
    (m : ℤ) (hm : m ≠ (T_round3 n : ℤ)) :
    |((T_round3 n : ℕ) : ℝ) - (n : ℝ) * Real.sqrt 3| < |(m : ℝ) - (n : ℝ) * Real.sqrt 3| := by
  have hlt := T_round3_odd_eq_round hodd
  have hne : m - (T_round3 n : ℤ) ≠ 0 := sub_ne_zero.mpr hm
  have h1Z : (1 : ℤ) ≤ |m - (T_round3 n : ℤ)| := Int.one_le_abs hne
  have h1R : (1 : ℝ) ≤ |(m : ℝ) - ((T_round3 n : ℕ) : ℝ)| := by exact_mod_cast h1Z
  have htri : |(m : ℝ) - ((T_round3 n : ℕ) : ℝ)| ≤
      |(m : ℝ) - (n : ℝ) * Real.sqrt 3| + |((T_round3 n : ℕ) : ℝ) - (n : ℝ) * Real.sqrt 3| := by
    calc
      |(m : ℝ) - ((T_round3 n : ℕ) : ℝ)|
          = |((m : ℝ) - (n : ℝ) * Real.sqrt 3) - (((T_round3 n : ℕ) : ℝ) - (n : ℝ) * Real.sqrt 3)| := by
              ring_nf
      _ ≤ |(m : ℝ) - (n : ℝ) * Real.sqrt 3| + |((T_round3 n : ℕ) : ℝ) - (n : ℝ) * Real.sqrt 3| :=
          abs_sub _ _
  linarith

/-! ## Section 2: Pure-Kernel `n ∈ [1, 200]` Completeness for Sibling Rounding Maps -/

/-- Canonical list of all `31` members of the four cycles of `T_ceil3` (least members `1, 3, 19, 37`). -/
def ceil3CycleNodes : List ℕ :=
  [1, 2, 3, 6,
   19, 33, 58, 29, 51, 89, 155, 269, 466, 233, 404, 202, 101, 175, 304, 152, 76, 38,
   37, 65, 113, 196, 98, 49, 85, 148, 74]

/-- Canonical list of all `54` members of the two cycles of `T_round3` (least members `1, 49`). -/
def round3CycleNodes : List ℕ :=
  [1, 2,
   49, 85, 147, 255, 442, 221, 383, 663, 1148, 574, 287, 497, 861, 1491, 2582, 1291, 2236,
   1118, 559, 968, 484, 242, 121, 210, 105, 182, 91, 158, 79, 137, 237, 410, 205, 355, 615,
   1065, 1845, 3196, 1598, 799, 1384, 692, 346, 173, 300, 150, 75, 130, 65, 113, 196, 98]

private def stepCeil3Fast (x : ℕ) : Option ℕ :=
  if x % 2 == 0 then some (x / 2)
  else
    let y := (x * sqrt3Mul90) / scale90
    let x3 := 3 * x * x
    if Nat.ble (y * y) x3 && Nat.ble (x3 + 1) ((y + 1) * (y + 1)) then some (y + 1) else none

private theorem stepCeil3Fast_sound {x y : ℕ} (h : stepCeil3Fast x = some y) : T_ceil3 x = y := by
  unfold stepCeil3Fast at h
  unfold T_ceil3
  by_cases he : x % 2 = 0
  · simp only [he, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
    exact h
  · have hbeq : (x % 2 == 0) = false := beq_false_of_ne he
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    simp only [he, ↓reduceIte]
    set z := (x * sqrt3Mul90) / scale90
    set x3 := 3 * x * x
    by_cases hbd : (Nat.ble (z * z) x3 && Nat.ble (x3 + 1) ((z + 1) * (z + 1))) = true
    · simp only [hbd, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hbd
      have hlo : z * z ≤ x3 := Nat.le_of_ble_eq_true hbd.1
      have hhi : x3 + 1 ≤ (z + 1) * (z + 1) := Nat.le_of_ble_eq_true hbd.2
      congr 1
      refine natSqrt_eq_of_bounds ?_ ?_
      · simpa [x3, sq, mul_assoc] using hlo
      · have : 3 * x ^ 2 = x3 := by simp [x3, sq, mul_assoc]
        omega
    · simp only [hbd, ↓reduceIte, reduceCtorEq] at h

private def stepRound3Fast (x : ℕ) : Option ℕ :=
  if x % 2 == 0 then some (x / 2)
  else
    let w := (2 * x * sqrt3Mul90) / scale90
    let x12 := 12 * x * x
    if Nat.ble (w * w) x12 && Nat.ble (x12 + 1) ((w + 1) * (w + 1)) then some ((w + 1) / 2) else none

private theorem stepRound3Fast_sound {x y : ℕ} (h : stepRound3Fast x = some y) : T_round3 x = y := by
  unfold stepRound3Fast at h
  unfold T_round3
  by_cases he : x % 2 = 0
  · simp only [he, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
    exact h
  · have hbeq : (x % 2 == 0) = false := beq_false_of_ne he
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    simp only [he, ↓reduceIte]
    set w := (2 * x * sqrt3Mul90) / scale90
    set x12 := 12 * x * x
    by_cases hbd : (Nat.ble (w * w) x12 && Nat.ble (x12 + 1) ((w + 1) * (w + 1))) = true
    · simp only [hbd, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hbd
      have hlo : w * w ≤ x12 := Nat.le_of_ble_eq_true hbd.1
      have hhi : x12 + 1 ≤ (w + 1) * (w + 1) := Nat.le_of_ble_eq_true hbd.2
      congr 2
      refine natSqrt_eq_of_bounds ?_ ?_
      · simpa [x12, sq, mul_assoc] using hlo
      · have : 12 * x ^ 2 = x12 := by simp [x12, sq, mul_assoc]
        omega
    · simp only [hbd, ↓reduceIte, reduceCtorEq] at h

private def isCeil3Hit (x : ℕ) : Bool :=
  (x == 1) || (x == 3) || (x == 19) || (x == 37)

private theorem isCeil3Hit_sound {x : ℕ} (h : isCeil3Hit x = true) : x ∈ ceil3CycleNodes := by
  unfold isCeil3Hit at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> decide

private def isRound3Hit (x : ℕ) : Bool :=
  (x == 1) || (x == 49)

private theorem isRound3Hit_sound {x : ℕ} (h : isRound3Hit x = true) : x ∈ round3CycleNodes := by
  unfold isRound3Hit at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl <;> decide

private def adv1Hit (stepFn : ℕ → Option ℕ) (hit : ℕ → Bool) (x : ℕ) : Option ℕ :=
  if hit x then some x else stepFn x

private theorem adv1Hit_sound {f : ℕ → ℕ} (stepFn : ℕ → Option ℕ)
    (hsound : ∀ x y, stepFn x = some y → f x = y) (hit : ℕ → Bool) {x y : ℕ}
    (h : adv1Hit stepFn hit x = some y) : ∃ r ≤ 1, f^[r] x = y := by
  unfold adv1Hit at h
  cases hh : hit x with
  | true =>
    simp only [hh, ↓reduceIte, Option.some.injEq] at h
    exact ⟨0, by omega, h⟩
  | false =>
    simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨1, by omega, hsound x y h⟩

private def adv4Hit (stepFn : ℕ → Option ℕ) (hit : ℕ → Bool) (x : ℕ) : Option ℕ :=
  match adv1Hit stepFn hit x with
  | none => none
  | some x1 =>
    match adv1Hit stepFn hit x1 with
    | none => none
    | some x2 =>
      match adv1Hit stepFn hit x2 with
      | none => none
      | some x3 => adv1Hit stepFn hit x3

private theorem adv4Hit_sound {f : ℕ → ℕ} (stepFn : ℕ → Option ℕ)
    (hsound : ∀ x y, stepFn x = some y → f x = y) (hit : ℕ → Bool) {x y : ℕ}
    (h : adv4Hit stepFn hit x = some y) : ∃ r ≤ 4, f^[r] x = y := by
  unfold adv4Hit at h
  cases h1 : adv1Hit stepFn hit x with
  | none => simp [h1] at h
  | some x1 =>
    simp only [h1] at h
    cases h2 : adv1Hit stepFn hit x1 with
    | none => simp [h2] at h
    | some x2 =>
      simp only [h2] at h
      cases h3 : adv1Hit stepFn hit x2 with
      | none => simp [h3] at h
      | some x3 =>
        simp only [h3] at h
        obtain ⟨r1, hr1, e1⟩ := adv1Hit_sound stepFn hsound hit h1
        obtain ⟨r2, hr2, e2⟩ := adv1Hit_sound stepFn hsound hit h2
        obtain ⟨r3, hr3, e3⟩ := adv1Hit_sound stepFn hsound hit h3
        obtain ⟨r4, hr4, e4⟩ := adv1Hit_sound stepFn hsound hit h
        refine ⟨r4 + (r3 + (r2 + r1)), by omega, ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_add_apply, e1, e2, e3, e4]

private def entersHit (stepFn : ℕ → Option ℕ) (hit : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, x => hit x
  | fuel + 1, x =>
    if hit x then true
    else
      match adv4Hit stepFn hit x with
      | none => false
      | some y => entersHit stepFn hit fuel y

private theorem entersHit_sound {f : ℕ → ℕ} (stepFn : ℕ → Option ℕ)
    (hsound : ∀ x y, stepFn x = some y → f x = y) (hit : ℕ → Bool) :
    ∀ fuel x, entersHit stepFn hit fuel x = true → ∃ r ≤ 4 * fuel, hit (f^[r] x) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    exact ⟨0, le_refl 0, h⟩
  | succ fuel ih =>
    intro x h
    unfold entersHit at h
    cases hmem : hit x with
    | true => exact ⟨0, Nat.zero_le _, hmem⟩
    | false =>
      simp only [hmem, Bool.false_eq_true, ↓reduceIte] at h
      cases hst : adv4Hit stepFn hit x with
      | none => simp [hst] at h
      | some y =>
        simp only [hst] at h
        obtain ⟨r1, hr1, e1⟩ := adv4Hit_sound stepFn hsound hit hst
        obtain ⟨r2, hr2, hin⟩ := ih y h
        refine ⟨r2 + r1, by omega, ?_⟩
        rw [Function.iterate_add_apply, e1]
        exact hin

private def checkRangeHit (stepFn : ℕ → Option ℕ) (hit : ℕ → Bool) (fuel limit : ℕ) :
    ℕ → ℕ → Bool
  | 0, x => if Nat.ble 1 x && Nat.ble x limit then entersHit stepFn hit fuel x else true
  | d + 1, lo =>
    checkRangeHit stepFn hit fuel limit d lo &&
    checkRangeHit stepFn hit fuel limit d (lo + 2 ^ d)

private theorem checkRangeHit_sound {f : ℕ → ℕ} (stepFn : ℕ → Option ℕ)
    (hsound : ∀ x y, stepFn x = some y → f x = y) (hit : ℕ → Bool) (fuel limit : ℕ) :
    ∀ d lo, checkRangeHit stepFn hit fuel limit d lo = true →
      ∀ i < 2 ^ d, 1 ≤ lo + i → lo + i ≤ limit → ∃ r ≤ 4 * fuel, hit (f^[r] (lo + i)) = true := by
  intro d
  induction d with
  | zero =>
    intro lo h i hi h1 hle
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [add_zero] at h1 hle ⊢
    simp only [checkRangeHit] at h
    have hb1 : Nat.ble 1 lo = true := Nat.ble_eq_true_of_le h1
    have hb2 : Nat.ble lo limit = true := Nat.ble_eq_true_of_le hle
    simp only [hb1, hb2, Bool.and_self, ↓reduceIte] at h
    exact entersHit_sound stepFn hsound hit fuel lo h
  | succ d ih =>
    intro lo h i hi h1 hle
    simp only [checkRangeHit, Bool.and_eq_true] at h
    by_cases hhalf : i < 2 ^ d
    · exact ih lo h.1 i hhalf h1 hle
    · have hi' : i - 2 ^ d < 2 ^ d := by rw [pow_succ] at hi; omega
      have heq : lo + 2 ^ d + (i - 2 ^ d) = lo + i := by omega
      have hres := ih (lo + 2 ^ d) h.2 (i - 2 ^ d) hi' (by omega) (by omega)
      rwa [heq] at hres

/-- Every start `n ∈ [1, 200]` under `T_ceil3` (OEIS A264789) enters one of the four cycles with
least members `1, 3, 19, 37` (lengths `2, 2, 18, 9`) within `240` steps. -/
theorem Tceil3_le_200_enters_four_cycles :
    ∀ n : ℕ, 1 ≤ n → n ≤ 200 → ∃ r ≤ 240, T_ceil3^[r] n ∈ ceil3CycleNodes := by
  have htree := checkRangeHit_sound stepCeil3Fast (fun _ _ => stepCeil3Fast_sound)
    isCeil3Hit 60 200 8 1 (by decide)
  intro n hn1 hn200
  have h := htree (n - 1) (by omega) (by omega) (by omega)
  rw [show 1 + (n - 1) = n by omega] at h
  rcases h with ⟨r, hr, hhit⟩
  exact ⟨r, hr, isCeil3Hit_sound hhit⟩

/-- Every start `n ∈ [1, 200]` under `T_round3` enters one of the two cycles with least members
`1, 49` (lengths `2, 52`) within `280` steps. -/
theorem Tround3_le_200_enters_two_cycles :
    ∀ n : ℕ, 1 ≤ n → n ≤ 200 → ∃ r ≤ 280, T_round3^[r] n ∈ round3CycleNodes := by
  have htree := checkRangeHit_sound stepRound3Fast (fun _ _ => stepRound3Fast_sound)
    isRound3Hit 70 200 8 1 (by decide)
  intro n hn1 hn200
  have h := htree (n - 1) (by omega) (by omega) (by omega)
  rw [show 1 + (n - 1) = n by omega] at h
  rcases h with ⟨r, hr, hhit⟩
  exact ⟨r, hr, isRound3Hit_sound hhit⟩

/-! ## Section 3: Scalar-Inequality Feasibility Witness `(53, 42)` and Open Conjecture Implications -/

/-- Feasibility witness for the scalar Proposition 5 logarithmic inequality relaxation at
`n_min = 29,308`: `(a, b) = (53, 42)` has sum `95 ≤ 400`, obeys `2^(2 * 42) < 3^53`, and
satisfies Proposition 5's scalar log inequality at `n_min = 29,308` (whereas `n_min = 29,309`
fails it; this witnesses tightness of the scalar inequality cutoff, not existence of a cycle). -/
theorem pair_53_42_survives_prop5 :
    53 + 42 = 95 ∧
    2 ^ (2 * 42) < 3 ^ 53 ∧
    0 < (53 : ℝ) * Real.log (Real.sqrt 3) - (42 : ℝ) * Real.log 2 ∧
    (53 : ℝ) * Real.log (Real.sqrt 3) - (42 : ℝ) * Real.log 2 <
      (53 : ℝ) / (Real.sqrt 3 * (29308 : ℝ) - 1) := by
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds
  obtain ⟨h3lo, h3hi⟩ := log_three_bounds
  obtain ⟨hs3lo, hs3hi⟩ := sqrt_three_bounds
  have hlogs3 : Real.log (Real.sqrt 3) = Real.log 3 / 2 := Real.log_sqrt (by norm_num)
  rw [hlogs3]
  refine ⟨by decide, by decide, by linarith, ?_⟩
  have hden_pos : 0 < Real.sqrt 3 * (29308 : ℝ) - 1 := by nlinarith
  rw [lt_div_iff₀ hden_pos]
  have hgap_hi : (53 : ℝ) * (Real.log 3 / 2) - (42 : ℝ) * Real.log 2 ≤
      (53 : ℝ) * ((10986122886681098 : ℝ) / 10 ^ 16 / 2) -
        (42 : ℝ) * ((6931471805599452 : ℝ) / 10 ^ 16) := by linarith
  have hden_hi : Real.sqrt 3 * (29308 : ℝ) - 1 <
      (17320509 : ℝ) / 10 ^ 7 * 29308 - 1 := by nlinarith
  have hgap_pos : 0 < (53 : ℝ) * (Real.log 3 / 2) - (42 : ℝ) * Real.log 2 := by linarith
  have hnum : ((53 : ℝ) * ((10986122886681098 : ℝ) / 10 ^ 16 / 2) -
      (42 : ℝ) * ((6931471805599452 : ℝ) / 10 ^ 16)) *
      ((17320509 : ℝ) / 10 ^ 7 * 29308 - 1) < 53 := by norm_num
  nlinarith

/-- If the open conjecture `FloorRoot3Conjecture` holds, then `{1}` is the unique cycle of `T`. -/
theorem conjecture_implies_unique_cycle (hconj : FloorRoot3Conjecture) : FloorRoot3UniqueCycle := by
  intro C hC
  rcases hC.1 with ⟨x, hx⟩
  obtain ⟨r, hr⟩ := hconj x (hC.2.1 x hx)
  exact isCycle_eq_singleton_one_of_reaches_one T_one hC ⟨x, hx, r, hr⟩

/-- If the open conjecture `FloorRoot3Conjecture` holds, then every orbit of `T` is eventually
constant at `1`. -/
theorem conjecture_implies_eventually_one (hconj : FloorRoot3Conjecture) :
    ∀ n : ℕ, 1 ≤ n → ∃ R : ℕ, ∀ t ≥ R, T^[t] n = 1 := by
  intro n hn
  obtain ⟨R, hR⟩ := hconj n hn
  refine ⟨R, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm R d, Function.iterate_add_apply, hR, T_iterate_one]

/-! ## Section 4: Six 1-to-1 Paper Headline Alignment Bundles -/

/-- **Paper Theorem 1 (`thm:double-odd`):** For every odd `n ≥ 1` with `T n` odd, `{n√3} ≠ 1/√3`,
`T (T n) = 3n - 1` if `{n√3} < 1/√3` and `3n - 2` otherwise; `3n - 1` is even and halves to
`(3n - 1) / 2`, while `3n - 2` is odd. -/
theorem paper_thm1_double_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    Int.fract ((n : ℝ) * Real.sqrt 3) ≠ 1 / Real.sqrt 3 ∧
    T (T n) = (if Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3
               then 3 * n - 1 else 3 * n - 2) ∧
    (3 * n - 1) % 2 = 0 ∧
    T (3 * n - 1) = (3 * n - 1) / 2 ∧
    (3 * n - 2) % 2 = 1 :=
  ⟨fract_mul_sqrt_three_ne_inv (by omega), thm_double_odd hn hy,
   three_mul_sub_one_even hn, T_three_mul_sub_one hn, three_mul_sub_two_odd hn⟩

/-- **Paper Theorem 2 (`thm:no-all-odd`):** No orbit of `T` other than one hitting `1` remains odd
for all sufficiently large steps; along `2k + 1` consecutive odd iterates from odd `n₀ > 1`
(`k ≥ 1`, `a = n₀ - 1`), parts (1)–(4) hold verbatim. -/
theorem paper_thm2_no_all_odd :
    (∀ n, 1 ≤ n → (∃ N, ∀ t ≥ N, (T^[t] n) % 2 = 1) → ∃ r, T^[r] n = 1) ∧
    (∀ n₀ k, 1 < n₀ → 1 ≤ k → (∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) →
      let a := n₀ - 1
      (∀ j ≤ k, T^[2 * j] n₀ = 3 ^ j * a + 1) ∧
      (∀ j < k,
        Int.fract ((3 : ℝ) ^ j * (a : ℝ) * Real.sqrt 3) < 2 - Real.sqrt 3 ∨
        2 - 2 / Real.sqrt 3 < Int.fract ((3 : ℝ) ^ j * (a : ℝ) * Real.sqrt 3)) ∧
      (∀ m, 1 ≤ m → m ≤ k → ternaryDigit ((a : ℝ) * Real.sqrt 3) m ≠ 1) ∧
      (2 ≤ k →
        (∀ m, 1 ≤ m → m ≤ k - 1 → ternaryDigit ((a : ℝ) * Real.sqrt 3) m = 0) ∨
        (∀ m, 1 ≤ m → m ≤ k - 1 → ternaryDigit ((a : ℝ) * Real.sqrt 3) m = 2)) ∧
      3 ^ (k - 1) < 4 * a ∧
      (k : ℝ) < Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 ∧
      Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 < Real.logb 3 (4 * (a : ℝ)) + 1) := by
  refine ⟨fun n hn hev => thm_no_all_odd hn hev, fun n₀ k hn0 hk hall => ?_⟩
  have h1 := oddRun_even_index_eq hn0 hall
  have h2 := oddRun_fract_window hn0 hall
  have h3 := oddRun_ternary_digits hn0 hall
  have h4 := oddRun_bound hn0 hk hall
  exact ⟨h1, h2, h3.1, h3.2, h4.2.1, h4.2.2.1, h4.2.2.2⟩

/-- **Paper Theorem 3 (`thm:block-bound`):** Every chain of `m` consecutive `3v - 1` blocks
satisfies `m ≤ 4` and advances `T^[3*j] v = blockNext^[j] v`; the bound is sharp and minimal at
`v₀ = 1,793`, yielding `1,793 → 2,689 → 4,033 → 6,049 → 9,073` (the shorter least starts `1, 3, 17, 241`
are proved separately in `least_block_starts`). -/
theorem paper_thm3_block_bound :
    (∀ v m, HasConsecutiveBlocks v m → m ≤ 4 ∧ ∀ j ≤ m, T^[3 * j] v = blockNext^[j] v) ∧
    (HasConsecutiveBlocks 1793 4 ∧ ∀ v < 1793, ¬ HasConsecutiveBlocks v 4) ∧
    (blockNext 1793 = 2689 ∧ blockNext 2689 = 4033 ∧ blockNext 4033 = 6049 ∧
     blockNext 6049 = 9073 ∧ ¬ IsBlock 9073) ∧
    (T 1793 = 3105 ∧ T 3105 = 5378 ∧ T 5378 = 2689 ∧
     T 2689 = 4657 ∧ T 4657 = 8066 ∧ T 8066 = 4033 ∧
     T 4033 = 6985 ∧ T 6985 = 12098 ∧ T 12098 = 6049 ∧
     T 6049 = 10477 ∧ T 10477 = 18146 ∧ T 18146 = 9073) :=
  ⟨fun _ _ h => ⟨thm_block_bound h, T_three_mul_of_hasConsecutiveBlocks h⟩,
   least_four_blocks_is_1793,
   block_chain_1793.2,
   orbit_block_chain_1793⟩

/-- **Paper Theorem 4 (`thm:sqrt2-descent`):** Every odd `x > 1` drops strictly below `x` under
`F`, every `n ≥ 1` reaches `1` under `F`, and `{1}` is the unique cycle of `F`. -/
theorem paper_thm4_sqrt2_descent :
    (∀ x : ℕ, 1 < x → x % 2 = 1 → ∃ r : ℕ, 1 ≤ r ∧ F^[r] x < x) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, F^[r] n = 1) ∧
    (∀ C : Finset ℕ, IsCycle F C → C = {1}) :=
  ⟨fun _ hgt hodd => thm_sqrt2_odd_descends hgt hodd,
   thm_sqrt2_descent,
   fun _ hC => thm_sqrt2_unique_cycle hC⟩

/-- **Paper Proposition 5 (`prop:cycle-ineq`):** Product and logarithmic inequalities for every
non-trivial cycle `C ≠ {1}` of `T`. -/
theorem paper_prop5_cycle_ineq {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    let a := cycleOddCount C
    let b := cycleEvenCount C
    let nmin := C.min' hC.1
    3 ≤ nmin ∧ nmin % 2 = 1 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b = C.card ∧
    2 ^ (2 * b) < 3 ^ a ∧
    0 < Real.sqrt 3 - (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) ∧
    Real.sqrt 3 - (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) < 1 / (nmin : ℝ) ∧
    0 < (a : ℝ) * Real.log (Real.sqrt 3) - (b : ℝ) * Real.log 2 ∧
    (a : ℝ) * Real.log (Real.sqrt 3) - (b : ℝ) * Real.log 2 <
      (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) :=
  prop_cycle_ineq hC hne

/-- **Paper Proposition 6 (`prop:cycle-exclusion`):** Pure-kernel local convergence (`1 ≤ n ≤ 29,697`),
worked orbits (`7, 9, 11, 17, 27, 31`, `n ≤ 40`, companion `F` from `11`), sibling rounding cycles
and `n ≤ 200` completeness (`T_ceil3`, `T_round3`), unconditional exclusion of every non-trivial
cycle of length `L < 1,192` (with upper bound `n_min ≤ 29,309`; subrange `L ≤ 400`), and
conditional length bound `L ≥ 398,655` whenever `n_min ≥ 5.07 × 10^9` (including the stronger
hypothesis `n_min > 1.2 × 10^10`), together with verification that the mediant pair
`(222,404, 176,251)` satisfies both inequalities of Proposition 5 at `n_min = 1.2 × 10^10`. -/
theorem paper_prop6_cycle_exclusion :
    (∀ n : ℕ, 1 ≤ n → n ≤ 29697 → ∃ r : ℕ, T^[r] n = 1) ∧
    ((T^[8] 7 = 1 ∧ ∀ i < 8, T^[i] 7 ≠ 1) ∧
     (T^[12] 9 = 1 ∧ ∀ i < 12, T^[i] 9 ≠ 1) ∧
     (T^[7] 11 = 1 ∧ ∀ i < 7, T^[i] 11 ≠ 1) ∧
     (T^[13] 17 = 1 ∧ ∀ i < 13, T^[i] 17 ≠ 1) ∧
     (T^[19] 27 = 1 ∧ ∀ i < 19, T^[i] 27 ≠ 1) ∧
     (T^[89] 31 = 1 ∧ (∀ i < 89, T^[i] 31 ≠ 1) ∧
      (∀ i ≤ 89, T^[i] 31 ≤ 3836) ∧ T^[36] 31 = 3836 ∧
      T^[70] 31 = 27 ∧ (∀ i < 70, 31 ≤ T^[i] 31) ∧
      ((Finset.range 89).filter (fun i => (T^[i] 31) % 2 = 1)).card = 47)) ∧
    ((∀ n, 1 ≤ n → n ≤ 40 → n ≠ 31 → ∃ r ≤ 21, T^[r] n = 1) ∧
     F^[9] 11 = 10 ∧ F^[18] 11 = 1) ∧
    ((let c1 : List ℕ := [1, 2]
      let c3 : List ℕ := [3, 6]
      let c19 : List ℕ :=
        [19, 33, 58, 29, 51, 89, 155, 269, 466, 233, 404, 202, 101, 175, 304, 152, 76, 38]
      let c37 : List ℕ := [37, 65, 113, 196, 98, 49, 85, 148, 74]
      (IsCycle T_ceil3 c1.toFinset ∧ c1.toFinset.card = 2 ∧ ∀ x ∈ c1.toFinset, 1 ≤ x) ∧
      (IsCycle T_ceil3 c3.toFinset ∧ c3.toFinset.card = 2 ∧ ∀ x ∈ c3.toFinset, 3 ≤ x) ∧
      (IsCycle T_ceil3 c19.toFinset ∧ c19.toFinset.card = 18 ∧ ∀ x ∈ c19.toFinset, 19 ≤ x) ∧
      (IsCycle T_ceil3 c37.toFinset ∧ c37.toFinset.card = 9 ∧ ∀ x ∈ c37.toFinset, 37 ≤ x)) ∧
     (let r1 : List ℕ := [1, 2]
      let r49 : List ℕ :=
        [49, 85, 147, 255, 442, 221, 383, 663, 1148, 574, 287, 497, 861, 1491, 2582, 1291, 2236,
         1118, 559, 968, 484, 242, 121, 210, 105, 182, 91, 158, 79, 137, 237, 410, 205, 355, 615,
         1065, 1845, 3196, 1598, 799, 1384, 692, 346, 173, 300, 150, 75, 130, 65, 113, 196, 98]
      (IsCycle T_round3 r1.toFinset ∧ r1.toFinset.card = 2 ∧ ∀ x ∈ r1.toFinset, 1 ≤ x) ∧
      (IsCycle T_round3 r49.toFinset ∧ r49.toFinset.card = 52 ∧ ∀ x ∈ r49.toFinset, 49 ≤ x)) ∧
     (∀ n, 1 ≤ n → n ≤ 200 → ∃ r ≤ 240, T_ceil3^[r] n ∈ ceil3CycleNodes) ∧
     (∀ n, 1 ≤ n → n ≤ 200 → ∃ r ≤ 280, T_round3^[r] n ∈ round3CycleNodes)) ∧
    ((∀ (C : Finset ℕ) (hC : IsCycle T C), C ≠ {1} → C.card < 1192 → C.min' hC.1 ≤ 29309) ∧
     (∀ C : Finset ℕ, IsCycle T C → C.card < 1192 → C = {1}) ∧
     (∀ C : Finset ℕ, IsCycle T C → C.card ≤ 400 → C = {1})) ∧
    ((∀ C : Finset ℕ, IsCycle T C → C ≠ {1} → (∀ x ∈ C, 5070000000 ≤ x) → 398655 ≤ C.card) ∧
     (∀ C : Finset ℕ, IsCycle T C → C ≠ {1} → (∀ x ∈ C, 12000000000 < x) → 398655 ≤ C.card) ∧
     (222404 + 176251 = 398655 ∧
      0 < Real.sqrt 3 - (2 : ℝ) ^ ((176251 : ℝ) / (222404 : ℝ)) ∧
      Real.sqrt 3 - (2 : ℝ) ^ ((176251 : ℝ) / (222404 : ℝ)) < 1 / (12000000000 : ℝ) ∧
      0 < (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 ∧
      (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 <
        (222404 : ℝ) / (Real.sqrt 3 * (12000000000 : ℝ) - 1))) := by
  refine ⟨reaches_one_le_29697, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨worked_orbit_7.2.1, worked_orbit_7.2.2.1⟩,
      ⟨worked_orbit_9.2.1, worked_orbit_9.2.2.1⟩,
      ⟨worked_orbit_11.2.1, worked_orbit_11.2.2.1⟩,
      ⟨worked_orbit_17.2.1, worked_orbit_17.2.2.1⟩,
      ⟨worked_orbit_27.1, worked_orbit_27.2.1⟩,
      worked_orbit_31⟩
  · exact ⟨small_starts_le_40.1, companion_F_orbit_11.2.1, companion_F_orbit_11.2.2⟩
  · exact ⟨sibling_ceil3_cycles, sibling_round3_cycles,
      Tceil3_le_200_enters_four_cycles, Tround3_le_200_enters_two_cycles⟩
  · exact ⟨fun _ hC hne hL => cycle_min_le_29309_of_card_lt_1192 hC hne hL,
      fun _ hC hL => no_nontrivial_cycle_lt_1192 hC hL,
      fun _ hC hL => no_nontrivial_cycle_le_400 hC hL⟩
  · refine ⟨?_, fun _ hC hne hmin => conditional_cycle_length_ge_398655 hC hne hmin, ?_⟩
    · intro C hC hne hmin
      by_contra hlt
      have hlt_min := cycle_min_lt_507e7_of_card_lt_398655 hC hne (by omega)
      have hge_min := hmin (C.min' hC.1) (Finset.min'_mem C hC.1)
      omega
    · have hpow :
          0 < Real.sqrt 3 - (2 : ℝ) ^ ((176251 : ℝ) / (222404 : ℝ)) ∧
          Real.sqrt 3 - (2 : ℝ) ^ ((176251 : ℝ) / (222404 : ℝ)) < 1 / (12000000000 : ℝ) := by
        obtain ⟨h2lo, _⟩ := log_two_bounds
        obtain ⟨_, h3hi⟩ := log_three_bounds
        obtain ⟨hs3lo, hs3hi⟩ := sqrt_three_bounds
        have hs3_pos : (0 : ℝ) < Real.sqrt 3 := by linarith
        set d : ℝ := Real.log (Real.sqrt 3) - ((176251 : ℝ) / (222404 : ℝ)) * Real.log 2
        have hlogs3 : Real.log (Real.sqrt 3) = Real.log 3 / 2 := Real.log_sqrt (by norm_num)
        have hd_pos : 0 < d := by
          have h := pair_222404_176251_survives_prop5.2.1
          have : (222404 : ℝ) * d =
              (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 := by
            unfold d; ring
          linarith
        have hd_hi : d < 1 / (60000000000 : ℝ) := by
          have hbound :
              ((10986122886681098 : ℝ) / 10 ^ 16 / 2) -
                ((176251 : ℝ) / (222404 : ℝ)) * ((6931471805599452 : ℝ) / 10 ^ 16) <
                1 / (60000000000 : ℝ) := by norm_num
          have hle : d ≤ ((10986122886681098 : ℝ) / 10 ^ 16 / 2) -
              ((176251 : ℝ) / (222404 : ℝ)) * ((6931471805599452 : ℝ) / 10 ^ 16) := by
            unfold d; rw [hlogs3]; linarith
          linarith
        have hrpow : (2 : ℝ) ^ ((176251 : ℝ) / (222404 : ℝ)) = Real.sqrt 3 * Real.exp (-d) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          conv_rhs => rw [← Real.exp_log hs3_pos, ← Real.exp_add]
          congr 1
          unfold d
          ring
        have hdiff : Real.sqrt 3 - (2 : ℝ) ^ ((176251 : ℝ) / (222404 : ℝ)) =
            Real.sqrt 3 * (1 - Real.exp (-d)) := by
          rw [hrpow]; ring
        rw [hdiff]
        have hexp_lt : Real.exp (-d) < 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_lt_exp.mpr (by linarith)
        have hexp_ge : 1 - d ≤ Real.exp (-d) := by
          linarith [Real.add_one_le_exp (-d)]
        refine ⟨mul_pos hs3_pos (by linarith), ?_⟩
        have hmul1 : Real.sqrt 3 * (1 - Real.exp (-d)) ≤ Real.sqrt 3 * d :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs3_pos)
        have hmul2 : Real.sqrt 3 * d < ((17320509 : ℝ) / 10 ^ 7) * (1 / (60000000000 : ℝ)) := by
          nlinarith
        have hmul3 : ((17320509 : ℝ) / 10 ^ 7) * (1 / (60000000000 : ℝ)) < 1 / (12000000000 : ℝ) := by
          norm_num
        linarith
      exact ⟨pair_222404_176251_survives_prop5.1, hpow.1, hpow.2,
        pair_222404_176251_survives_prop5.2.1, pair_222404_176251_survives_prop5.2.2⟩

end FloorRoot3Map
