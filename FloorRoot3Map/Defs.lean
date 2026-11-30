/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Tactic

/-!
# Core Definitions, Exact Integer Equivalence, and Foundational Primitives for `FloorRoot3Map`

Formalizes the core definitions, exact integer arithmetic equivalences, irrationality lemmas,
distance-to-integer and base-3 digit primitives, cycle predicate, and unsettled open conjecture
for *Structural Bounds and Evidence for the Floor-√3 Halving Map* (`floor-root-3-map`, T8-2).

## Main definitions
- `T`: the floor-`√3` halving map (`n / 2` if even, `Nat.sqrt (3 * n ^ 2)` if odd).
- `F`: the companion floor-`√2` halving map (`n / 2` if even, `Nat.sqrt (2 * n ^ 2)` if odd).
- `T_ceil3`: the ceiling-`√3` sibling (OEIS A264789).
- `T_round3`: the round-to-nearest-`√3` sibling.
- `IsCycle`: finite periodic orbit predicate on `ℤ_{≥ 1}`.
- `FloorRoot3Conjecture`, `FloorRoot3UniqueCycle`: faithful statement of the open convergence
  conjecture and its cycle-uniqueness consequence (neither claimed proved).
- `distToInt`: distance `‖x‖ = min_{m ∈ ℤ} |x - m|` to the nearest integer.
- `ternaryDigit0`, `ternaryDigit`: base-3 fractional digits of `Int.fract x`.
-/

@[expose] public section

namespace FloorRoot3Map

/-! ## Section 1: Core Map Definitions and Open Conjecture -/

/-- The floor-`√3` halving map `T : ℕ → ℕ`: halve even numbers, send odd `n` to
`⌊n√3⌋ = Nat.sqrt (3 * n ^ 2)`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else Nat.sqrt (3 * n ^ 2)

/-- The companion floor-`√2` halving map `F : ℕ → ℕ`: halve even numbers, send odd `n` to
`⌊n√2⌋ = Nat.sqrt (2 * n ^ 2)`. -/
def F (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else Nat.sqrt (2 * n ^ 2)

/-- The ceiling-`√3` sibling map (OEIS A264789): halve even numbers, send odd `n` to
`⌈n√3⌉ = Nat.sqrt (3 * n ^ 2) + 1`. -/
def T_ceil3 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else Nat.sqrt (3 * n ^ 2) + 1

/-- The round-to-nearest-`√3` sibling map: halve even numbers, send odd `n` to
`round(n√3) = (Nat.sqrt (12 * n ^ 2) + 1) / 2`. -/
def T_round3 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (Nat.sqrt (12 * n ^ 2) + 1) / 2

/-- A nonempty finite set `C ⊆ ℤ_{≥ 1}` is a cycle of `f` if `f` maps `C` into `C` and every
element of `C` reaches every other element of `C` under forward iteration of `f`. -/
def IsCycle (f : ℕ → ℕ) (C : Finset ℕ) : Prop :=
  C.Nonempty ∧ (∀ x ∈ C, 1 ≤ x) ∧ (∀ x ∈ C, f x ∈ C) ∧
    (∀ x ∈ C, ∀ y ∈ C, ∃ k : ℕ, f^[k] x = y)

/-- **Open Conjecture (`floor-root-3-map`, Conjecture 7):** every positive integer `n ≥ 1`
reaches `1` under `T`. Stated faithfully; NOT claimed proved. -/
def FloorRoot3Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, T^[r] n = 1

/-- Cycle-uniqueness consequence of the open conjecture (`{1}` is the unique cycle of
`T`). Stated faithfully; NOT claimed proved. -/
def FloorRoot3UniqueCycle : Prop :=
  ∀ C : Finset ℕ, IsCycle T C → C = {1}

/-! ## Section 2: Basic Map Evaluations and Positivity -/

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  unfold T; simp [h]

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = Nat.sqrt (3 * n ^ 2) := by
  unfold T; simp [h]

theorem F_even {n : ℕ} (h : n % 2 = 0) : F n = n / 2 := by
  unfold F; simp [h]

theorem F_odd {n : ℕ} (h : n % 2 = 1) : F n = Nat.sqrt (2 * n ^ 2) := by
  unfold F; simp [h]

/-- Pure-kernel characterization of `Nat.sqrt m = k` via two exact square inequalities. -/
theorem natSqrt_eq_of_bounds {m k : ℕ} (hlo : k * k ≤ m) (hhi : m < (k + 1) * (k + 1)) :
    Nat.sqrt m = k :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [sq] using hhi)))
    (Nat.le_sqrt.mpr hlo)

theorem T_zero : T 0 = 0 := by decide

theorem T_one : T 1 = 1 := by
  rw [T_odd (by decide)]
  exact natSqrt_eq_of_bounds (by decide) (by decide)

theorem T_iterate_one (r : ℕ) : T^[r] 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, T_one]

theorem F_zero : F 0 = 0 := by decide

theorem F_one : F 1 = 1 := by
  rw [F_odd (by decide)]
  exact natSqrt_eq_of_bounds (by decide) (by decide)

theorem F_iterate_one (r : ℕ) : F^[r] 1 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, F_one]

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  by_cases h : n % 2 = 0
  · rw [T_even h]; omega
  · have hodd : n % 2 = 1 := by omega
    rw [T_odd hodd]
    rw [Nat.le_sqrt]
    nlinarith

theorem T_iterate_pos {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : 1 ≤ T^[r] n := by
  induction r with
  | zero => exact hn
  | succ r ih => rw [Function.iterate_succ_apply']; exact T_pos ih

theorem F_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ F n := by
  by_cases h : n % 2 = 0
  · rw [F_even h]; omega
  · have hodd : n % 2 = 1 := by omega
    rw [F_odd hodd]
    rw [Nat.le_sqrt]
    nlinarith

theorem T_gt_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) : n < T n := by
  rw [T_odd hodd]
  exact Nat.lt_iff_add_one_le.mpr (Nat.le_sqrt.mpr (by nlinarith))

theorem T_ge_of_odd {n : ℕ} (hodd : n % 2 = 1) : n ≤ T n := by
  rw [T_odd hodd, Nat.le_sqrt]
  nlinarith

theorem T_lt_two_mul_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) : T n < 2 * n := by
  rw [T_odd hodd, Nat.sqrt_lt']
  nlinarith

theorem F_lt_two_mul_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) : F n < 2 * n := by
  rw [F_odd hodd, Nat.sqrt_lt']
  nlinarith

/-! ## Section 3: Irrationality of `√3` and `√2`, Exact Integer Square Root Equivalence -/

theorem irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  have hp : Nat.Prime 3 := by decide
  simpa using hp.irrational_sqrt

theorem irrational_sqrt_two : Irrational (Real.sqrt 2) := by
  have hp : Nat.Prime 2 := by decide
  simpa using hp.irrational_sqrt

theorem not_sq_three_mul_sq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : k ^ 2 ≠ 3 * n ^ 2 := by
  intro h
  have hreal : (k : ℝ) ^ 2 = 3 * (n : ℝ) ^ 2 := by exact_mod_cast h
  have hsq : Real.sqrt 3 = (k : ℝ) / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h1 : (Real.sqrt 3 * (n : ℝ)) ^ 2 = (k : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have h2 : Real.sqrt 3 * (n : ℝ) = (k : ℝ) := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (Nat.cast_nonneg (α := ℝ) n),
        Nat.cast_nonneg (α := ℝ) k]
    field_simp [hn0]
    linarith
  have hrat : ¬ Irrational (Real.sqrt 3) := by
    rw [hsq]
    exact fun hirr => hirr ⟨(k : ℚ) / (n : ℚ), by push_cast; rfl⟩
  exact hrat irrational_sqrt_three

theorem not_sq_two_mul_sq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : k ^ 2 ≠ 2 * n ^ 2 := by
  intro h
  have hreal : (k : ℝ) ^ 2 = 2 * (n : ℝ) ^ 2 := by exact_mod_cast h
  have hsq : Real.sqrt 2 = (k : ℝ) / (n : ℝ) := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h1 : (Real.sqrt 2 * (n : ℝ)) ^ 2 = (k : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have h2 : Real.sqrt 2 * (n : ℝ) = (k : ℝ) := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg (α := ℝ) n),
        Nat.cast_nonneg (α := ℝ) k]
    field_simp [hn0]
    linarith
  have hrat : ¬ Irrational (Real.sqrt 2) := by
    rw [hsq]
    exact fun hirr => hirr ⟨(k : ℚ) / (n : ℚ), by push_cast; rfl⟩
  exact hrat FloorRoot3Map.irrational_sqrt_two

theorem not_int_mul_sqrt_three {m : ℤ} (hm : m ≠ 0) (k : ℤ) : (m : ℝ) * Real.sqrt 3 ≠ (k : ℝ) := by
  intro h
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hsq : Real.sqrt 3 = ((k : ℚ) / (m : ℚ) : ℚ) := by
    push_cast
    field_simp [hmR]
    linarith
  exact irrational_sqrt_three ⟨(k : ℚ) / (m : ℚ), hsq.symm⟩

theorem not_int_mul_sqrt_two {m : ℤ} (hm : m ≠ 0) (k : ℤ) : (m : ℝ) * Real.sqrt 2 ≠ (k : ℝ) := by
  intro h
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hsq : Real.sqrt 2 = ((k : ℚ) / (m : ℚ) : ℚ) := by
    push_cast
    field_simp [hmR]
    linarith
  exact FloorRoot3Map.irrational_sqrt_two ⟨(k : ℚ) / (m : ℚ), hsq.symm⟩

theorem natSqrt_mul_sq_eq_floor (c n : ℕ) :
    Nat.sqrt (c * n ^ 2) = ⌊(n : ℝ) * Real.sqrt c⌋₊ := by
  symm
  rw [Nat.floor_eq_iff (by positivity)]
  set k := Nat.sqrt (c * n ^ 2)
  have hlo : k * k ≤ c * n ^ 2 := Nat.sqrt_le (c * n ^ 2)
  have hhi : c * n ^ 2 < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (c * n ^ 2)
  have hloR : (k : ℝ) ^ 2 ≤ ((n : ℝ) * Real.sqrt c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg c)]
    have : (k : ℝ) * (k : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hlo
    nlinarith
  have hhiR : ((n : ℝ) * Real.sqrt c) ^ 2 < ((k : ℝ) + 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg c)]
    have : (c : ℝ) * (n : ℝ) ^ 2 < ((k : ℝ) + 1) * ((k : ℝ) + 1) := by exact_mod_cast hhi
    nlinarith
  have hprod_nonneg : 0 ≤ (n : ℝ) * Real.sqrt c := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem natSqrt_three_mul_sq_eq_floor (n : ℕ) :
    Nat.sqrt (3 * n ^ 2) = ⌊(n : ℝ) * Real.sqrt 3⌋₊ := by
  simpa using natSqrt_mul_sq_eq_floor 3 n

theorem natSqrt_two_mul_sq_eq_floor (n : ℕ) :
    Nat.sqrt (2 * n ^ 2) = ⌊(n : ℝ) * Real.sqrt 2⌋₊ := by
  simpa using natSqrt_mul_sq_eq_floor 2 n

theorem T_odd_eq_floor {n : ℕ} (hodd : n % 2 = 1) :
    T n = ⌊(n : ℝ) * Real.sqrt 3⌋₊ := by
  rw [T_odd hodd, natSqrt_three_mul_sq_eq_floor]

theorem F_odd_eq_floor {n : ℕ} (hodd : n % 2 = 1) :
    F n = ⌊(n : ℝ) * Real.sqrt 2⌋₊ := by
  rw [F_odd hodd, natSqrt_two_mul_sq_eq_floor]

theorem T_ceil3_odd_eq_ceil {n : ℕ} (hodd : n % 2 = 1) :
    T_ceil3 n = ⌈(n : ℝ) * Real.sqrt 3⌉₊ := by
  unfold T_ceil3
  have hne0 : n % 2 ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  have hn : 1 ≤ n := by omega
  have hfl := natSqrt_three_mul_sq_eq_floor n
  rw [hfl]
  symm
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
  have hnonneg : 0 ≤ (n : ℝ) * Real.sqrt 3 := by positivity
  have hle : (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℝ) ≤ (n : ℝ) * Real.sqrt 3 := Nat.floor_le hnonneg
  have hlt : (n : ℝ) * Real.sqrt 3 < (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hne : ((⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℤ) : ℝ) ≠ (n : ℝ) * Real.sqrt 3 := by
    intro heq
    exact not_int_mul_sqrt_three (m := (n : ℤ)) (by omega) (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℤ)
      (by exact_mod_cast heq.symm)
  push_cast at hne ⊢
  constructor
  · exact lt_of_le_of_ne hle hne
  · exact le_of_lt hlt

theorem T_odd_add_fract {n : ℕ} (hodd : n % 2 = 1) :
    (T n : ℝ) + Int.fract ((n : ℝ) * Real.sqrt 3) = (n : ℝ) * Real.sqrt 3 := by
  rw [T_odd_eq_floor hodd, Int.fract]
  have hnonneg : 0 ≤ (n : ℝ) * Real.sqrt 3 := by positivity
  rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnonneg,
    by exact_mod_cast Nat.lt_floor_add_one _⟩]
  push_cast
  ring

theorem F_odd_add_fract {n : ℕ} (hodd : n % 2 = 1) :
    (F n : ℝ) + Int.fract ((n : ℝ) * Real.sqrt 2) = (n : ℝ) * Real.sqrt 2 := by
  rw [F_odd_eq_floor hodd, Int.fract]
  have hnonneg : 0 ≤ (n : ℝ) * Real.sqrt 2 := by positivity
  rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnonneg,
    by exact_mod_cast Nat.lt_floor_add_one _⟩]
  push_cast
  ring

theorem fract_mul_sqrt_three_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Int.fract ((n : ℝ) * Real.sqrt 3) := by
  have hge := Int.fract_nonneg ((n : ℝ) * Real.sqrt 3)
  refine lt_of_le_of_ne hge (fun h => ?_)
  have h0 : Int.fract ((n : ℝ) * Real.sqrt 3) = 0 := h.symm
  rw [Int.fract_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  exact not_int_mul_sqrt_three (m := (n : ℤ)) (by omega) k (by exact_mod_cast hk.symm)

theorem fract_mul_sqrt_two_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Int.fract ((n : ℝ) * Real.sqrt 2) := by
  have hge := Int.fract_nonneg ((n : ℝ) * Real.sqrt 2)
  refine lt_of_le_of_ne hge (fun h => ?_)
  have h0 : Int.fract ((n : ℝ) * Real.sqrt 2) = 0 := h.symm
  rw [Int.fract_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  exact not_int_mul_sqrt_two (m := (n : ℤ)) (by omega) k (by exact_mod_cast hk.symm)

theorem fract_mul_sqrt_three_ne_inv {n : ℕ} (hn : 1 ≤ n) :
    Int.fract ((n : ℝ) * Real.sqrt 3) ≠ 1 / Real.sqrt 3 := by
  intro h
  set y : ℤ := ⌊(n : ℝ) * Real.sqrt 3⌋
  have h1 : (n : ℝ) * Real.sqrt 3 - (y : ℝ) = 1 / Real.sqrt 3 := h
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have h2 : ((y : ℝ)) * Real.sqrt 3 = (3 * n - 1 : ℤ) := by
    have hmul : ((n : ℝ) * Real.sqrt 3 - (y : ℝ)) * Real.sqrt 3 = 1 := by
      rw [h1]; field_simp [hs3]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    push_cast
    nlinarith
  have hy0 : y ≠ 0 := by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) * Real.sqrt 3 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hs1 : (1 : ℝ) ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith
    have : (1 : ℤ) ≤ y := Int.le_floor.mpr (by exact_mod_cast hge1)
    omega
  exact not_int_mul_sqrt_three hy0 (3 * (n : ℤ) - 1) h2

theorem fract_mul_sqrt_two_ne_inv {n : ℕ} (hn : 1 ≤ n) :
    Int.fract ((n : ℝ) * Real.sqrt 2) ≠ 1 / Real.sqrt 2 := by
  intro h
  set y : ℤ := ⌊(n : ℝ) * Real.sqrt 2⌋
  have h1 : (n : ℝ) * Real.sqrt 2 - (y : ℝ) = 1 / Real.sqrt 2 := h
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : ((y : ℝ)) * Real.sqrt 2 = (2 * n - 1 : ℤ) := by
    have hmul : ((n : ℝ) * Real.sqrt 2 - (y : ℝ)) * Real.sqrt 2 = 1 := by
      rw [h1]; field_simp [hs2]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast
    nlinarith
  have hy0 : y ≠ 0 := by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) * Real.sqrt 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith
    have : (1 : ℤ) ≤ y := Int.le_floor.mpr (by exact_mod_cast hge1)
    omega
  exact not_int_mul_sqrt_two hy0 (2 * (n : ℤ) - 1) h2

/-! ## Section 4: Distance to Nearest Integer `distToInt` -/

/-- Distance from a real number `x` to the nearest integer: `‖x‖ = min({x}, 1 - {x})`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := by
  unfold distToInt
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  unfold distToInt
  by_cases h : Int.fract x ≤ 1 / 2
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

theorem distToInt_le_abs_sub (x : ℝ) (m : ℤ) : distToInt x ≤ |x - (m : ℝ)| := by
  unfold distToInt
  set k := ⌊x⌋
  have hf : Int.fract x = x - (k : ℝ) := rfl
  by_cases hmk : m ≤ k
  · have hmkR : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    have hge : 0 ≤ x - (m : ℝ) := by linarith [Int.fract_nonneg x]
    rw [abs_of_nonneg hge]
    exact le_trans (min_le_left _ _) (by linarith)
  · have hkm1 : k + 1 ≤ m := by omega
    have hkm1R : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
    have hle : x - (m : ℝ) ≤ 0 := by linarith [Int.fract_lt_one x]
    rw [abs_of_nonpos hle]
    exact le_trans (min_le_right _ _) (by linarith)

theorem exists_nearest_int (x : ℝ) :
    ∃ m : ℤ, distToInt x = |x - (m : ℝ)| ∧ (m : ℝ) ≤ x + 1 / 2 := by
  unfold distToInt
  set k := ⌊x⌋
  have hf : Int.fract x = x - (k : ℝ) := rfl
  by_cases h : Int.fract x ≤ 1 / 2
  · refine ⟨k, ?_, ?_⟩
    · rw [min_eq_left (by linarith), hf, abs_of_nonneg (by linarith [Int.fract_nonneg x])]
    · linarith [Int.fract_nonneg x]
  · refine ⟨k + 1, ?_, ?_⟩
    · rw [min_eq_right (by linarith), hf]
      push_cast
      rw [abs_of_nonpos (by linarith [Int.fract_lt_one x])]
      ring
    · push_cast; linarith

/-! ## Section 5: Base-3 Fractional Digits `ternaryDigit0` / `ternaryDigit` -/

/-- The `j`-th (0-indexed) ternary digit after the radix point of `Int.fract x`:
`d_{j+1} = ⌊3 * {3^j * x}⌋ ∈ {0, 1, 2}`. -/
noncomputable def ternaryDigit0 (x : ℝ) (j : ℕ) : ℕ :=
  ⌊(3 : ℝ) * Int.fract ((3 : ℝ) ^ j * x)⌋₊

/-- The `m`-th (1-indexed, `m ≥ 1`) ternary digit after the radix point of `Int.fract x`. -/
noncomputable def ternaryDigit (x : ℝ) (m : ℕ) : ℕ :=
  ternaryDigit0 x (m - 1)

theorem ternaryDigit0_lt_three (x : ℝ) (j : ℕ) : ternaryDigit0 x j < 3 := by
  unfold ternaryDigit0
  rw [Nat.floor_lt (mul_nonneg (by norm_num) (Int.fract_nonneg _))]
  push_cast
  linarith [Int.fract_lt_one ((3 : ℝ) ^ j * x)]

theorem ternaryDigit_lt_three (x : ℝ) (m : ℕ) : ternaryDigit x m < 3 :=
  ternaryDigit0_lt_three x (m - 1)

theorem fract_three_mul_eq (u : ℝ) (hu0 : 0 ≤ u) :
    Int.fract (3 * u) = 3 * u - (⌊3 * u⌋₊ : ℝ) := by
  rw [Int.fract]
  congr 1
  have hnonneg : 0 ≤ 3 * u := by linarith
  exact_mod_cast (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnonneg,
    by exact_mod_cast Nat.lt_floor_add_one _⟩)

theorem fract_three_pow_succ (x : ℝ) (j : ℕ) :
    Int.fract ((3 : ℝ) ^ (j + 1) * x) = Int.fract (3 * Int.fract ((3 : ℝ) ^ j * x)) := by
  have h1 : (3 : ℝ) ^ (j + 1) * x =
      3 * Int.fract ((3 : ℝ) ^ j * x) + ((3 * ⌊(3 : ℝ) ^ j * x⌋ : ℤ) : ℝ) := by
    rw [pow_succ', Int.fract]
    push_cast
    ring
  rw [h1, Int.fract_add_intCast]

theorem fract_three_pow_step (x : ℝ) (j : ℕ) :
    Int.fract ((3 : ℝ) ^ j * x) =
      (ternaryDigit0 x j : ℝ) / 3 + Int.fract ((3 : ℝ) ^ (j + 1) * x) / 3 := by
  rw [fract_three_pow_succ, fract_three_mul_eq _ (Int.fract_nonneg _)]
  unfold ternaryDigit0
  ring

theorem fract_eq_sum_ternaryDigits_add (x : ℝ) (N : ℕ) :
    Int.fract x =
      (∑ j ∈ Finset.range N, (ternaryDigit0 x j : ℝ) / (3 : ℝ) ^ (j + 1)) +
        Int.fract ((3 : ℝ) ^ N * x) / (3 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, fract_three_pow_step x N]
    rw [pow_succ]
    ring

theorem fract_three_pow_eq_sum_add (x : ℝ) (j N : ℕ) :
    Int.fract ((3 : ℝ) ^ j * x) =
      (∑ i ∈ Finset.range N, (ternaryDigit0 x (j + i) : ℝ) / (3 : ℝ) ^ (i + 1)) +
        Int.fract ((3 : ℝ) ^ (j + N) * x) / (3 : ℝ) ^ N := by
  have h := fract_eq_sum_ternaryDigits_add ((3 : ℝ) ^ j * x) N
  have hdig : ∀ i, ternaryDigit0 ((3 : ℝ) ^ j * x) i = ternaryDigit0 x (j + i) := by
    intro i
    unfold ternaryDigit0
    congr 2
    rw [← mul_assoc, ← pow_add, add_comm i j]
  simp only [hdig] at h
  rw [← mul_assoc, ← pow_add, add_comm N j] at h
  exact h

theorem hasSum_ternaryDigits (x : ℝ) :
    HasSum (fun j : ℕ => (ternaryDigit0 x j : ℝ) / (3 : ℝ) ^ (j + 1)) (Int.fract x) := by
  have hlim : Filter.Tendsto
      (fun N : ℕ => Int.fract ((3 : ℝ) ^ N * x) / (3 : ℝ) ^ N)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (g := fun N => (1 / 3 : ℝ) ^ N)
      (fun N => div_nonneg (Int.fract_nonneg _) (by positivity))
      (fun N => ?_) ?_
    · calc Int.fract ((3 : ℝ) ^ N * x) / (3 : ℝ) ^ N
          ≤ 1 / (3 : ℝ) ^ N := by
            gcongr; exact le_of_lt (Int.fract_lt_one _)
        _ = (1 / 3 : ℝ) ^ N := by rw [one_div_pow]
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsub : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, (ternaryDigit0 x j : ℝ) / (3 : ℝ) ^ (j + 1)) =
        Int.fract x - Int.fract ((3 : ℝ) ^ N * x) / (3 : ℝ) ^ N := by
    intro N; linarith [fract_eq_sum_ternaryDigits_add x N]
  have ht : Filter.Tendsto
      (fun N : ℕ => ∑ j ∈ Finset.range N, (ternaryDigit0 x j : ℝ) / (3 : ℝ) ^ (j + 1))
      Filter.atTop (nhds (Int.fract x)) := by
    simp only [hsub]
    simpa using tendsto_const_nhds.sub hlim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity) _).mpr ht

/-! ## Section 6: Basic Cycle Lemmas -/

theorem isCycle_singleton_one_T : IsCycle T {1} := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx; simp at hx; omega
  · intro x hx; simp at hx; subst hx; simp [T_one]
  · intro x hx y hy; simp at hx hy; subst hx; subst hy; exact ⟨0, rfl⟩

theorem isCycle_singleton_one_F : IsCycle F {1} := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx; simp at hx; omega
  · intro x hx; simp at hx; subst hx; simp [F_one]
  · intro x hx y hy; simp at hx hy; subst hx; subst hy; exact ⟨0, rfl⟩

theorem isCycle_iterate_mem {f : ℕ → ℕ} {C : Finset ℕ} (hC : IsCycle f C)
    {x : ℕ} (hx : x ∈ C) (k : ℕ) : f^[k] x ∈ C := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hC.2.2.1 _ ih

theorem isCycle_surjOn {f : ℕ → ℕ} {C : Finset ℕ} (hC : IsCycle f C) :
    Set.SurjOn f C C := by
  intro y hy
  by_cases hcard : C.card = 1
  · rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
    have hya : y = a := Finset.mem_singleton.mp hy
    subst hya
    refine ⟨y, Finset.mem_singleton_self y, ?_⟩
    exact Finset.mem_singleton.mp (hC.2.2.1 y (Finset.mem_singleton_self y))
  · have hge2 : 2 ≤ C.card := by
      have hpos : 0 < C.card := Finset.Nonempty.card_pos hC.1
      omega
    obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) y
    obtain ⟨k, hk⟩ := hC.2.2.2 z hz y hy
    cases k with
    | zero => exact absurd hk hzy
    | succ k =>
      refine ⟨f^[k] z, isCycle_iterate_mem hC hz k, ?_⟩
      simpa [Function.iterate_succ_apply'] using hk

theorem isCycle_bijOn {f : ℕ → ℕ} {C : Finset ℕ} (hC : IsCycle f C) :
    Set.BijOn f C C := by
  have hmaps : Set.MapsTo f (C : Set ℕ) (C : Set ℕ) := fun x hx => hC.2.2.1 x hx
  have hsurj : Set.SurjOn f (C : Set ℕ) (C : Set ℕ) := isCycle_surjOn hC
  have himg : C.image f = C := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hC.2.2.1 x hx
    · intro hy; exact hsurj hy
  have hinj : Set.InjOn f (C : Set ℕ) :=
    Finset.injOn_of_card_image_eq (by rw [himg])
  exact ⟨hmaps, hinj, hsurj⟩

/-! ## Section 7: Pure-Kernel Verified Step Evaluators (`Tcheck`, `Fcheck`) -/

/-- Exact 90-bit scale `2 ^ 90`. -/
def scale90 : ℕ := 1237940039285380274899124224

/-- Exact fixed-point multiplier `⌊√3 · 2^90⌋` for fast pure-kernel `T` evaluation. -/
def sqrt3Mul90 : ℕ := 2144175044766090587538837685

/-- Exact fixed-point multiplier `⌊√2 · 2^90⌋` for fast pure-kernel `F` evaluation. -/
def sqrt2Mul90 : ℕ := 1750711592962066872460373069

/-- Pure-kernel verified evaluator for `T n`: avoids `Nat.sqrt` reduction by computing
`y = (n * sqrt3Mul90) / 2^90` and checking `y^2 ≤ 3 n^2 < (y + 1)^2` using GMP primitives. -/
def Tcheck (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then some (n / 2)
  else
    let y := (n * sqrt3Mul90) / scale90
    if y * y ≤ 3 * n * n ∧ 3 * n * n < (y + 1) * (y + 1) then some y else none

/-- Pure-kernel verified evaluator for `F n`. -/
def Fcheck (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then some (n / 2)
  else
    let y := (n * sqrt2Mul90) / scale90
    if y * y ≤ 2 * n * n ∧ 2 * n * n < (y + 1) * (y + 1) then some y else none

theorem Tcheck_eq_some {n y : ℕ} (h : Tcheck n = some y) : T n = y := by
  unfold Tcheck at h
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte, Option.some.injEq] at h
    rw [T_even he, h]
  · simp only [he, ↓reduceIte] at h
    set z := (n * sqrt3Mul90) / scale90
    by_cases hbd : z * z ≤ 3 * n * n ∧ 3 * n * n < (z + 1) * (z + 1)
    · simp only [hbd, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [T_odd (by omega)]
      refine natSqrt_eq_of_bounds ?_ ?_
      · simpa [sq, mul_assoc] using hbd.1
      · simpa [sq, mul_assoc] using hbd.2
    · simp only [hbd, ↓reduceIte, reduceCtorEq] at h

theorem Fcheck_eq_some {n y : ℕ} (h : Fcheck n = some y) : F n = y := by
  unfold Fcheck at h
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte, Option.some.injEq] at h
    rw [F_even he, h]
  · simp only [he, ↓reduceIte] at h
    set z := (n * sqrt2Mul90) / scale90
    by_cases hbd : z * z ≤ 2 * n * n ∧ 2 * n * n < (z + 1) * (z + 1)
    · simp only [hbd, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [F_odd (by omega)]
      refine natSqrt_eq_of_bounds ?_ ?_
      · simpa [sq, mul_assoc] using hbd.1
      · simpa [sq, mul_assoc] using hbd.2
    · simp only [hbd, ↓reduceIte, reduceCtorEq] at h

theorem isCycle_eq_singleton_one_of_reaches_one {f : ℕ → ℕ} (hf1 : f 1 = 1)
    {C : Finset ℕ} (hC : IsCycle f C)
    (hreach : ∃ x ∈ C, ∃ r : ℕ, f^[r] x = 1) : C = {1} := by
  rcases hreach with ⟨x, hx, r, hr⟩
  have h1mem : 1 ∈ C := hr ▸ isCycle_iterate_mem hC hx r
  have hf1iter : ∀ k : ℕ, f^[k] 1 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hf1]
  ext y
  simp only [Finset.mem_singleton]
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := hC.2.2.2 1 h1mem y hy
    rw [hf1iter k] at hk
    exact hk.symm
  · rintro rfl; exact h1mem

end FloorRoot3Map
