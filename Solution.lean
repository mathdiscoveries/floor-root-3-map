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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import FloorRoot3Map.PaperDraft2

/-!
# Palomar Challenge: The Floor-√3 Halving Map (`144` Compared Theorems)

Self-contained Lean 4.35 + Mathlib specification of the floor-`√3` halving map
`T(n) = n / 2` (even `n`) and `T(n) = ⌊n√3⌋ = Nat.sqrt (3 * n ^ 2)` (odd `n`), covering
100% of all six proved main results (Theorems 1–4 and Propositions 5–6):
1. Double-odd step identity (`T(T(n)) ∈ {3n - 1, 3n - 2}`).
2. No non-trivial all-odd orbit and quantitative base-3 odd-run bound (`k < log₃(4a) + 1`).
3. At most `4` consecutive `3v - 1` halving blocks, sharp and minimal at `v = 1,793`.
4. Complete global convergence and unique cycle `{1}` for the companion floor-`√2` map `F`.
5. Cycle-product and logarithmic inequalities for any non-trivial cycle `C ≠ {1}` of `T`.
6. Pure-kernel convergence sweep (`n ≤ 29,697`), worked orbits (`7, 9, 11, 17, 27, 31`, `n ≤ 40`),
   sibling rounding cycles and `n ≤ 200` completeness (`T_ceil3`, `T_round3`), unconditional cycle
   exclusion (`L < 1,192`, hence `L ≤ 400`), and conditional length lower bound (`L ≥ 398,655`
   whenever `n_min ≥ 5.07 × 10^9`, with mediant `(222,404, 176,251)` surviving both Proposition 5 inequalities at `n_min = 1.2 × 10^10`).

Conjecture 7 (`FloorRoot3Conjecture`, `FloorRoot3UniqueCycle`) remains explicitly open.
-/

@[expose] public section

namespace FloorRoot3MapChallenge

/-! ### Core Definitions -/

def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else Nat.sqrt (3 * n ^ 2)

def F (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else Nat.sqrt (2 * n ^ 2)

def T_ceil3 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else Nat.sqrt (3 * n ^ 2) + 1

def T_round3 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (Nat.sqrt (12 * n ^ 2) + 1) / 2

def IsCycle (f : ℕ → ℕ) (C : Finset ℕ) : Prop :=
  C.Nonempty ∧ (∀ x ∈ C, 1 ≤ x) ∧ (∀ x ∈ C, f x ∈ C) ∧
    (∀ x ∈ C, ∀ y ∈ C, ∃ k : ℕ, f^[k] x = y)

def FloorRoot3Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, T^[r] n = 1

def FloorRoot3UniqueCycle : Prop :=
  ∀ C : Finset ℕ, IsCycle T C → C = {1}

noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

noncomputable def ternaryDigit0 (x : ℝ) (j : ℕ) : ℕ :=
  ⌊(3 : ℝ) * Int.fract ((3 : ℝ) ^ j * x)⌋₊

noncomputable def ternaryDigit (x : ℝ) (m : ℕ) : ℕ :=
  ternaryDigit0 x (m - 1)

def IsBlock (v : ℕ) : Prop :=
  v % 2 = 1 ∧ (T v) % 2 = 1 ∧ T (T v) = 3 * v - 1

def blockNext (v : ℕ) : ℕ :=
  (3 * v - 1) / 2

def HasConsecutiveBlocks (v m : ℕ) : Prop :=
  ∀ j < m, IsBlock (blockNext^[j] v)

noncomputable def blockShift (v : ℕ) : ℝ :=
  Int.fract ((v : ℝ) * Real.sqrt 3) - (Real.sqrt 3 - 1)

noncomputable def blockL : ℝ :=
  -(2 * (Real.sqrt 3 - 1) / 3)

noncomputable def blockU : ℝ :=
  1 - 2 / Real.sqrt 3

def cycleOdd (C : Finset ℕ) : Finset ℕ :=
  C.filter (fun x => x % 2 = 1)

def cycleEven (C : Finset ℕ) : Finset ℕ :=
  C.filter (fun x => x % 2 = 0)

def cycleOddCount (C : Finset ℕ) : ℕ :=
  (cycleOdd C).card

def cycleEvenCount (C : Finset ℕ) : ℕ :=
  (cycleEven C).card

noncomputable def artanhSum (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)

def ceil3CycleNodes : List ℕ :=
  [1, 2, 3, 6,
   19, 33, 58, 29, 51, 89, 155, 269, 466, 233, 404, 202, 101, 175, 304, 152, 76, 38,
   37, 65, 113, 196, 98, 49, 85, 148, 74]

def round3CycleNodes : List ℕ :=
  [1, 2,
   49, 85, 147, 255, 442, 221, 383, 663, 1148, 574, 287, 497, 861, 1491, 2582, 1291, 2236,
   1118, 559, 968, 484, 242, 121, 210, 105, 182, 91, 158, 79, 137, 237, 410, 205, 355, 615,
   1065, 1845, 3196, 1598, 799, 1384, 692, 346, 173, 300, 150, 75, 130, 65, 113, 196, 98]

/-! ### Core Properties (`Defs`) -/

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by
  exact @FloorRoot3Map.T_even n h

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = Nat.sqrt (3 * n ^ 2) := by
  exact @FloorRoot3Map.T_odd n h

theorem F_even {n : ℕ} (h : n % 2 = 0) : F n = n / 2 := by
  exact @FloorRoot3Map.F_even n h

theorem F_odd {n : ℕ} (h : n % 2 = 1) : F n = Nat.sqrt (2 * n ^ 2) := by
  exact @FloorRoot3Map.F_odd n h

theorem natSqrt_eq_of_bounds {m k : ℕ} (hlo : k * k ≤ m) (hhi : m < (k + 1) * (k + 1)) :
    Nat.sqrt m = k := by
  exact @FloorRoot3Map.natSqrt_eq_of_bounds m k hlo hhi

theorem T_zero : T 0 = 0 := by
  exact FloorRoot3Map.T_zero

theorem T_one : T 1 = 1 := by
  exact FloorRoot3Map.T_one

theorem T_iterate_one (r : ℕ) : T^[r] 1 = 1 := by
  exact @FloorRoot3Map.T_iterate_one r

theorem F_zero : F 0 = 0 := by
  exact FloorRoot3Map.F_zero

theorem F_one : F 1 = 1 := by
  exact FloorRoot3Map.F_one

theorem F_iterate_one (r : ℕ) : F^[r] 1 = 1 := by
  exact @FloorRoot3Map.F_iterate_one r

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  exact @FloorRoot3Map.T_pos n hn

theorem T_iterate_pos {n : ℕ} (hn : 1 ≤ n) (r : ℕ) : 1 ≤ T^[r] n := by
  exact @FloorRoot3Map.T_iterate_pos n hn r

theorem F_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ F n := by
  exact @FloorRoot3Map.F_pos n hn

theorem T_gt_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) : n < T n := by
  exact @FloorRoot3Map.T_gt_of_odd n hn hodd

theorem T_ge_of_odd {n : ℕ} (hodd : n % 2 = 1) : n ≤ T n := by
  exact @FloorRoot3Map.T_ge_of_odd n hodd

theorem T_lt_two_mul_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) : T n < 2 * n := by
  exact @FloorRoot3Map.T_lt_two_mul_of_odd n hn hodd

theorem F_lt_two_mul_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : n % 2 = 1) : F n < 2 * n := by
  exact @FloorRoot3Map.F_lt_two_mul_of_odd n hn hodd

theorem irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  exact FloorRoot3Map.irrational_sqrt_three

theorem irrational_sqrt_two : Irrational (Real.sqrt 2) := by
  exact FloorRoot3Map.irrational_sqrt_two

theorem not_sq_three_mul_sq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : k ^ 2 ≠ 3 * n ^ 2 := by
  exact @FloorRoot3Map.not_sq_three_mul_sq n hn k

theorem not_sq_two_mul_sq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : k ^ 2 ≠ 2 * n ^ 2 := by
  exact @FloorRoot3Map.not_sq_two_mul_sq n hn k

theorem not_int_mul_sqrt_three {m : ℤ} (hm : m ≠ 0) (k : ℤ) :
    (m : ℝ) * Real.sqrt 3 ≠ (k : ℝ) := by
  exact @FloorRoot3Map.not_int_mul_sqrt_three m hm k

theorem not_int_mul_sqrt_two {m : ℤ} (hm : m ≠ 0) (k : ℤ) :
    (m : ℝ) * Real.sqrt 2 ≠ (k : ℝ) := by
  exact @FloorRoot3Map.not_int_mul_sqrt_two m hm k

theorem natSqrt_mul_sq_eq_floor (c n : ℕ) :
    Nat.sqrt (c * n ^ 2) = ⌊(n : ℝ) * Real.sqrt c⌋₊ := by
  exact @FloorRoot3Map.natSqrt_mul_sq_eq_floor c n

theorem natSqrt_three_mul_sq_eq_floor (n : ℕ) :
    Nat.sqrt (3 * n ^ 2) = ⌊(n : ℝ) * Real.sqrt 3⌋₊ := by
  exact @FloorRoot3Map.natSqrt_three_mul_sq_eq_floor n

theorem natSqrt_two_mul_sq_eq_floor (n : ℕ) :
    Nat.sqrt (2 * n ^ 2) = ⌊(n : ℝ) * Real.sqrt 2⌋₊ := by
  exact @FloorRoot3Map.natSqrt_two_mul_sq_eq_floor n

theorem T_odd_eq_floor {n : ℕ} (hodd : n % 2 = 1) :
    T n = ⌊(n : ℝ) * Real.sqrt 3⌋₊ := by
  exact @FloorRoot3Map.T_odd_eq_floor n hodd

theorem F_odd_eq_floor {n : ℕ} (hodd : n % 2 = 1) :
    F n = ⌊(n : ℝ) * Real.sqrt 2⌋₊ := by
  exact @FloorRoot3Map.F_odd_eq_floor n hodd

theorem T_ceil3_odd_eq_ceil {n : ℕ} (hodd : n % 2 = 1) :
    T_ceil3 n = ⌈(n : ℝ) * Real.sqrt 3⌉₊ := by
  exact @FloorRoot3Map.T_ceil3_odd_eq_ceil n hodd

theorem T_odd_add_fract {n : ℕ} (hodd : n % 2 = 1) :
    (T n : ℝ) + Int.fract ((n : ℝ) * Real.sqrt 3) = (n : ℝ) * Real.sqrt 3 := by
  exact @FloorRoot3Map.T_odd_add_fract n hodd

theorem F_odd_add_fract {n : ℕ} (hodd : n % 2 = 1) :
    (F n : ℝ) + Int.fract ((n : ℝ) * Real.sqrt 2) = (n : ℝ) * Real.sqrt 2 := by
  exact @FloorRoot3Map.F_odd_add_fract n hodd

theorem fract_mul_sqrt_three_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Int.fract ((n : ℝ) * Real.sqrt 3) := by
  exact @FloorRoot3Map.fract_mul_sqrt_three_pos n hn

theorem fract_mul_sqrt_two_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < Int.fract ((n : ℝ) * Real.sqrt 2) := by
  exact @FloorRoot3Map.fract_mul_sqrt_two_pos n hn

theorem fract_mul_sqrt_three_ne_inv {n : ℕ} (hn : 1 ≤ n) :
    Int.fract ((n : ℝ) * Real.sqrt 3) ≠ 1 / Real.sqrt 3 := by
  exact @FloorRoot3Map.fract_mul_sqrt_three_ne_inv n hn

theorem fract_mul_sqrt_two_ne_inv {n : ℕ} (hn : 1 ≤ n) :
    Int.fract ((n : ℝ) * Real.sqrt 2) ≠ 1 / Real.sqrt 2 := by
  exact @FloorRoot3Map.fract_mul_sqrt_two_ne_inv n hn

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := by
  exact @FloorRoot3Map.distToInt_nonneg x

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  exact @FloorRoot3Map.distToInt_le_half x

theorem distToInt_le_abs_sub (x : ℝ) (m : ℤ) : distToInt x ≤ |x - (m : ℝ)| := by
  exact @FloorRoot3Map.distToInt_le_abs_sub x m

theorem exists_nearest_int (x : ℝ) :
    ∃ m : ℤ, distToInt x = |x - (m : ℝ)| ∧ (m : ℝ) ≤ x + 1 / 2 := by
  exact @FloorRoot3Map.exists_nearest_int x

theorem ternaryDigit0_lt_three (x : ℝ) (j : ℕ) : ternaryDigit0 x j < 3 := by
  exact @FloorRoot3Map.ternaryDigit0_lt_three x j

theorem ternaryDigit_lt_three (x : ℝ) (m : ℕ) : ternaryDigit x m < 3 := by
  exact @FloorRoot3Map.ternaryDigit_lt_three x m

theorem fract_three_mul_eq (u : ℝ) (hu0 : 0 ≤ u) :
    Int.fract (3 * u) = 3 * u - (⌊3 * u⌋₊ : ℝ) := by
  exact @FloorRoot3Map.fract_three_mul_eq u hu0

theorem fract_three_pow_succ (x : ℝ) (j : ℕ) :
    Int.fract ((3 : ℝ) ^ (j + 1) * x) = Int.fract (3 * Int.fract ((3 : ℝ) ^ j * x)) := by
  exact @FloorRoot3Map.fract_three_pow_succ x j

theorem fract_three_pow_step (x : ℝ) (j : ℕ) :
    Int.fract ((3 : ℝ) ^ j * x) =
      (ternaryDigit0 x j : ℝ) / 3 + Int.fract ((3 : ℝ) ^ (j + 1) * x) / 3 := by
  exact @FloorRoot3Map.fract_three_pow_step x j

theorem fract_eq_sum_ternaryDigits_add (x : ℝ) (N : ℕ) :
    Int.fract x =
      (∑ j ∈ Finset.range N, (ternaryDigit0 x j : ℝ) / (3 : ℝ) ^ (j + 1)) +
        Int.fract ((3 : ℝ) ^ N * x) / (3 : ℝ) ^ N := by
  exact @FloorRoot3Map.fract_eq_sum_ternaryDigits_add x N

theorem fract_three_pow_eq_sum_add (x : ℝ) (j N : ℕ) :
    Int.fract ((3 : ℝ) ^ j * x) =
      (∑ i ∈ Finset.range N, (ternaryDigit0 x (j + i) : ℝ) / (3 : ℝ) ^ (i + 1)) +
        Int.fract ((3 : ℝ) ^ (j + N) * x) / (3 : ℝ) ^ N := by
  exact @FloorRoot3Map.fract_three_pow_eq_sum_add x j N

theorem hasSum_ternaryDigits (x : ℝ) :
    HasSum (fun j : ℕ => (ternaryDigit0 x j : ℝ) / (3 : ℝ) ^ (j + 1)) (Int.fract x) := by
  exact @FloorRoot3Map.hasSum_ternaryDigits x

theorem isCycle_singleton_one_T : IsCycle T {1} := by
  exact FloorRoot3Map.isCycle_singleton_one_T

theorem isCycle_singleton_one_F : IsCycle F {1} := by
  exact FloorRoot3Map.isCycle_singleton_one_F

theorem isCycle_iterate_mem {f : ℕ → ℕ} {C : Finset ℕ} (hC : IsCycle f C)
    {x : ℕ} (hx : x ∈ C) (k : ℕ) : f^[k] x ∈ C := by
  exact @FloorRoot3Map.isCycle_iterate_mem f C hC x hx k

theorem isCycle_surjOn {f : ℕ → ℕ} {C : Finset ℕ} (hC : IsCycle f C) :
    Set.SurjOn f C C := by
  exact @FloorRoot3Map.isCycle_surjOn f C hC

theorem isCycle_bijOn {f : ℕ → ℕ} {C : Finset ℕ} (hC : IsCycle f C) :
    Set.BijOn f C C := by
  exact @FloorRoot3Map.isCycle_bijOn f C hC

theorem isCycle_eq_singleton_one_of_reaches_one {f : ℕ → ℕ} (hf1 : f 1 = 1)
    {C : Finset ℕ} (hC : IsCycle f C)
    (hreach : ∃ x ∈ C, ∃ r : ℕ, f^[r] x = 1) : C = {1} := by
  exact @FloorRoot3Map.isCycle_eq_singleton_one_of_reaches_one f hf1 C hC hreach


/-! ### Theorem 1: Double-Odd Step Identity (`DoubleOdd`) -/

theorem thm_double_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = if Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3
              then 3 * n - 1 else 3 * n - 2 := by
  exact @FloorRoot3Map.thm_double_odd n hn hy

theorem T_T_eq_three_mul_sub_one_iff {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = 3 * n - 1 ↔ Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3 := by
  exact @FloorRoot3Map.T_T_eq_three_mul_sub_one_iff n hn hy

theorem T_T_eq_three_mul_sub_two_iff {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = 3 * n - 2 ↔ 1 / Real.sqrt 3 < Int.fract ((n : ℝ) * Real.sqrt 3) := by
  exact @FloorRoot3Map.T_T_eq_three_mul_sub_two_iff n hn hy

theorem T_T_mem_pair {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = 3 * n - 1 ∨ T (T n) = 3 * n - 2 := by
  exact @FloorRoot3Map.T_T_mem_pair n hn hy

theorem fract_lt_inv_sqrt_three_iff_sq {n : ℕ} (hn : n % 2 = 1) :
    Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3 ↔
      (3 * n - 1) ^ 2 < 3 * (T n) ^ 2 := by
  exact @FloorRoot3Map.fract_lt_inv_sqrt_three_iff_sq n hn

theorem three_mul_sub_one_even {n : ℕ} (hn : n % 2 = 1) : (3 * n - 1) % 2 = 0 := by
  exact @FloorRoot3Map.three_mul_sub_one_even n hn

theorem three_mul_sub_two_odd {n : ℕ} (hn : n % 2 = 1) : (3 * n - 2) % 2 = 1 := by
  exact @FloorRoot3Map.three_mul_sub_two_odd n hn

theorem T_three_mul_sub_one {n : ℕ} (hn : n % 2 = 1) :
    T (3 * n - 1) = (3 * n - 1) / 2 := by
  exact @FloorRoot3Map.T_three_mul_sub_one n hn

theorem T_T_eq_three_mul_sub_two_of_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1)
    (hz : (T (T n)) % 2 = 1) :
    T (T n) = 3 * n - 2 ∧ 1 / Real.sqrt 3 < Int.fract ((n : ℝ) * Real.sqrt 3) := by
  exact @FloorRoot3Map.T_T_eq_three_mul_sub_two_of_odd n hn hy hz


/-! ### Theorem 2: No Non-Trivial All-Odd Orbit and Ternary Run Bound (`NoAllOdd`) -/

theorem oddRun_even_index_eq {n₀ k : ℕ} (hn0_gt : 1 < n₀)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    ∀ j ≤ k, T^[2 * j] n₀ = 3 ^ j * (n₀ - 1) + 1 := by
  exact @FloorRoot3Map.oddRun_even_index_eq n₀ k hn0_gt hall

theorem oddRun_fract_window {n₀ k : ℕ} (hn0_gt : 1 < n₀)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    ∀ j < k,
      Int.fract ((3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3) < 2 - Real.sqrt 3 ∨
      2 - 2 / Real.sqrt 3 < Int.fract ((3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3) := by
  exact @FloorRoot3Map.oddRun_fract_window n₀ k hn0_gt hall

theorem oddRun_ternary_digits {n₀ k : ℕ} (hn0_gt : 1 < n₀)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    let x := ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3
    (∀ m, 1 ≤ m → m ≤ k → ternaryDigit x m ≠ 1) ∧
    (2 ≤ k →
      (∀ m, 1 ≤ m → m ≤ k - 1 → ternaryDigit x m = 0) ∨
      (∀ m, 1 ≤ m → m ≤ k - 1 → ternaryDigit x m = 2)) := by
  exact @FloorRoot3Map.oddRun_ternary_digits n₀ k hn0_gt hall

theorem inv_four_mul_lt_distToInt_sqrt_three {a : ℕ} (ha : 2 ≤ a) :
    1 / (4 * (a : ℝ)) < distToInt ((a : ℝ) * Real.sqrt 3) := by
  exact @FloorRoot3Map.inv_four_mul_lt_distToInt_sqrt_three a ha

theorem oddRun_bound {n₀ k : ℕ} (hn0_gt : 1 < n₀) (hk : 1 ≤ k)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    let a := n₀ - 1
    distToInt ((a : ℝ) * Real.sqrt 3) < 1 / (3 : ℝ) ^ (k - 1) ∧
    3 ^ (k - 1) < 4 * a ∧
    (k : ℝ) < Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 ∧
    Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 <
      Real.logb 3 (4 * (a : ℝ)) + 1 := by
  exact @FloorRoot3Map.oddRun_bound n₀ k hn0_gt hk hall

theorem thm_no_all_odd_of_gt_one {n : ℕ} (hn : 1 < n) :
    ¬ (∀ t : ℕ, (T^[t] n) % 2 = 1) := by
  exact @FloorRoot3Map.thm_no_all_odd_of_gt_one n hn

theorem thm_no_all_odd {n : ℕ} (hn : 1 ≤ n)
    (hevent : ∃ N : ℕ, ∀ t ≥ N, (T^[t] n) % 2 = 1) :
    ∃ r : ℕ, T^[r] n = 1 := by
  exact @FloorRoot3Map.thm_no_all_odd n hn hevent


/-! ### Theorem 3: At Most Four Consecutive `3v - 1` Blocks (`BlockBound`) -/

theorem T_three_of_isBlock {v : ℕ} (hv : IsBlock v) : T^[3] v = blockNext v := by
  exact @FloorRoot3Map.T_three_of_isBlock v hv

theorem T_three_mul_of_hasConsecutiveBlocks {v m : ℕ} (h : HasConsecutiveBlocks v m) :
    ∀ j ≤ m, T^[3 * j] v = blockNext^[j] v := by
  exact @FloorRoot3Map.T_three_mul_of_hasConsecutiveBlocks v m h

theorem blockU_neg : blockU < 0 := by
  exact FloorRoot3Map.blockU_neg

theorem blockL_neg : blockL < 0 := by
  exact FloorRoot3Map.blockL_neg

theorem blockL_div_blockU : blockL / blockU = 2 + 2 / Real.sqrt 3 := by
  exact FloorRoot3Map.blockL_div_blockU

theorem block_ratio_bracket :
    (3 / 2 : ℝ) ^ 2 < 2 + 2 / Real.sqrt 3 ∧ 2 + 2 / Real.sqrt 3 < (3 / 2 : ℝ) ^ 3 := by
  exact FloorRoot3Map.block_ratio_bracket

theorem blockShift_step {v : ℕ} (hv : IsBlock v) (hv' : IsBlock (blockNext v)) :
    blockL < blockShift v ∧ blockShift v < blockU ∧
      blockShift (blockNext v) = (3 / 2 : ℝ) * blockShift v := by
  exact @FloorRoot3Map.blockShift_step v hv hv'

theorem not_hasConsecutiveBlocks_five (v : ℕ) : ¬ HasConsecutiveBlocks v 5 := by
  exact @FloorRoot3Map.not_hasConsecutiveBlocks_five v

theorem thm_block_bound {v m : ℕ} (h : HasConsecutiveBlocks v m) : m ≤ 4 := by
  exact @FloorRoot3Map.thm_block_bound v m h

theorem block_chain_1793 :
    HasConsecutiveBlocks 1793 4 ∧
    blockNext 1793 = 2689 ∧
    blockNext 2689 = 4033 ∧
    blockNext 4033 = 6049 ∧
    blockNext 6049 = 9073 ∧
    ¬ IsBlock 9073 := by
  exact FloorRoot3Map.block_chain_1793

theorem orbit_block_chain_1793 :
    T 1793 = 3105 ∧ T 3105 = 5378 ∧ T 5378 = 2689 ∧
    T 2689 = 4657 ∧ T 4657 = 8066 ∧ T 8066 = 4033 ∧
    T 4033 = 6985 ∧ T 6985 = 12098 ∧ T 12098 = 6049 ∧
    T 6049 = 10477 ∧ T 10477 = 18146 ∧ T 18146 = 9073 := by
  exact FloorRoot3Map.orbit_block_chain_1793

theorem least_four_blocks_is_1793 :
    HasConsecutiveBlocks 1793 4 ∧ ∀ v < 1793, ¬ HasConsecutiveBlocks v 4 := by
  exact FloorRoot3Map.least_four_blocks_is_1793

theorem least_block_starts :
    (¬ IsBlock 1) ∧
    (HasConsecutiveBlocks 3 1 ∧ ∀ v < 3, ¬ HasConsecutiveBlocks v 1) ∧
    (HasConsecutiveBlocks 17 2 ∧ ∀ v < 17, ¬ HasConsecutiveBlocks v 2) ∧
    (HasConsecutiveBlocks 241 3 ∧ ∀ v < 241, ¬ HasConsecutiveBlocks v 3) ∧
    (HasConsecutiveBlocks 1793 4 ∧ ∀ v < 1793, ¬ HasConsecutiveBlocks v 4) := by
  exact FloorRoot3Map.least_block_starts


/-! ### Theorem 4: Companion Floor-`√2` Map (`Sqrt2Descent`) -/

theorem F_double_odd {u : ℕ} (hu : u % 2 = 1) (hv : (F u) % 2 = 1) :
    F (F u) = if Int.fract ((u : ℝ) * Real.sqrt 2) < 1 / Real.sqrt 2
              then 2 * u - 1 else 2 * u - 2 := by
  exact @FloorRoot3Map.F_double_odd u hu hv

theorem F_iterate_two_pow_mul (k q : ℕ) : F^[k] (2 ^ k * q) = q := by
  exact @FloorRoot3Map.F_iterate_two_pow_mul k q

theorem thm_sqrt2_odd_descends {x : ℕ} (hx_gt : 1 < x) (hx_odd : x % 2 = 1) :
    ∃ r : ℕ, 1 ≤ r ∧ F^[r] x < x := by
  exact @FloorRoot3Map.thm_sqrt2_odd_descends x hx_gt hx_odd

theorem thm_sqrt2_descent : ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, F^[r] n = 1 := by
  exact FloorRoot3Map.thm_sqrt2_descent

theorem thm_sqrt2_unique_cycle {C : Finset ℕ} (hC : IsCycle F C) : C = {1} := by
  exact @FloorRoot3Map.thm_sqrt2_unique_cycle C hC


/-! ### Proposition 5: Cycle Product Inequality (`CycleIneq`) -/

theorem cycleOdd_disjoint_cycleEven (C : Finset ℕ) :
    Disjoint (cycleOdd C) (cycleEven C) := by
  exact @FloorRoot3Map.cycleOdd_disjoint_cycleEven C

theorem cycleOdd_union_cycleEven (C : Finset ℕ) :
    cycleOdd C ∪ cycleEven C = C := by
  exact @FloorRoot3Map.cycleOdd_union_cycleEven C

theorem cycleOddCount_add_cycleEvenCount (C : Finset ℕ) :
    cycleOddCount C + cycleEvenCount C = C.card := by
  exact @FloorRoot3Map.cycleOddCount_add_cycleEvenCount C

theorem cycle_min_ge_three_and_odd {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    3 ≤ C.min' hC.1 ∧ (C.min' hC.1) % 2 = 1 := by
  exact @FloorRoot3Map.cycle_min_ge_three_and_odd C hC hne

theorem cycle_odd_even_pos {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    1 ≤ cycleOddCount C ∧ 1 ≤ cycleEvenCount C := by
  exact @FloorRoot3Map.cycle_odd_even_pos C hC hne

theorem cycle_prod_T_eq {C : Finset ℕ} (hC : IsCycle T C) :
    (∏ x ∈ C, (T x : ℝ)) = ∏ x ∈ C, (x : ℝ) := by
  exact @FloorRoot3Map.cycle_prod_T_eq C hC

theorem cycle_prod_ratio_eq_one {C : Finset ℕ} (hC : IsCycle T C) :
    (∏ x ∈ C, ((T x : ℝ) / (x : ℝ))) = 1 := by
  exact @FloorRoot3Map.cycle_prod_ratio_eq_one C hC

theorem cycle_prod_factorization {C : Finset ℕ} (hC : IsCycle T C) :
    (2 : ℝ) ^ (cycleEvenCount C) / (Real.sqrt 3) ^ (cycleOddCount C) =
      ∏ x ∈ cycleOdd C, (1 - Int.fract ((x : ℝ) * Real.sqrt 3) / ((x : ℝ) * Real.sqrt 3)) := by
  exact @FloorRoot3Map.cycle_prod_factorization C hC

theorem cycle_ratio_bracket {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    (1 - 1 / (Real.sqrt 3 * (C.min' hC.1 : ℝ))) ^ (cycleOddCount C) <
      (2 : ℝ) ^ (cycleEvenCount C) / (Real.sqrt 3) ^ (cycleOddCount C) ∧
    (2 : ℝ) ^ (cycleEvenCount C) / (Real.sqrt 3) ^ (cycleOddCount C) < 1 := by
  exact @FloorRoot3Map.cycle_ratio_bracket C hC hne

theorem neg_log_one_sub_lt {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    -Real.log (1 - z) < z / (1 - z) := by
  exact @FloorRoot3Map.neg_log_one_sub_lt z hz0 hz1

theorem prop_cycle_ineq {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    let a := cycleOddCount C
    let b := cycleEvenCount C
    let nmin := C.min' hC.1
    3 ≤ nmin ∧ nmin % 2 = 1 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b = C.card ∧
    2 ^ (2 * b) < 3 ^ a ∧
    0 < Real.sqrt 3 - (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) ∧
    Real.sqrt 3 - (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) < 1 / (nmin : ℝ) ∧
    0 < (a : ℝ) * Real.log (Real.sqrt 3) - (b : ℝ) * Real.log 2 ∧
    (a : ℝ) * Real.log (Real.sqrt 3) - (b : ℝ) * Real.log 2 <
      (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
  exact @FloorRoot3Map.prop_cycle_ineq C hC hne

theorem prop_cycle_ineq_log3 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    let a := cycleOddCount C
    let b := cycleEvenCount C
    let nmin := C.min' hC.1
    0 < (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 ∧
    (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 <
      2 * (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
  exact @FloorRoot3Map.prop_cycle_ineq_log3 C hC hne


/-! ### Proposition 6: Pure-Kernel Sweep, Worked Orbits, and Cycle Exclusions -/

theorem odd_descends_le_29697 {n : ℕ} (hn3 : 3 ≤ n) (hn_le : n ≤ 29697) (hodd : n % 2 = 1) :
    ∃ r : ℕ, T^[r] n < n := by
  exact @FloorRoot3Map.odd_descends_le_29697 n hn3 hn_le hodd

theorem reaches_one_le_29697 : ∀ n : ℕ, 1 ≤ n → n ≤ 29697 → ∃ r : ℕ, T^[r] n = 1 := by
  exact FloorRoot3Map.reaches_one_le_29697

theorem reaches_one_le_29309 : ∀ n : ℕ, 1 ≤ n → n ≤ 29309 → ∃ r : ℕ, T^[r] n = 1 := by
  exact FloorRoot3Map.reaches_one_le_29309

theorem worked_orbit_7 :
    let xs := [7, 12, 6, 3, 5, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 7 = xs[i]) ∧
    T^[8] 7 = 1 ∧ (∀ i < 8, T^[i] 7 ≠ 1) ∧
    (∀ i ≤ 8, T^[i] 7 ≤ 12) ∧ T^[1] 7 = 12 ∧
    ((Finset.range 8).filter (fun i => (T^[i] 7) % 2 = 1)).card = 3 := by
  exact FloorRoot3Map.worked_orbit_7

theorem worked_orbit_11 :
    let xs := [11, 19, 32, 16, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 11 = xs[i]) ∧
    T^[7] 11 = 1 ∧ (∀ i < 7, T^[i] 11 ≠ 1) ∧
    (∀ i ≤ 7, T^[i] 11 ≤ 32) ∧ T^[2] 11 = 32 ∧
    ((Finset.range 7).filter (fun i => (T^[i] 11) % 2 = 1)).card = 2 := by
  exact FloorRoot3Map.worked_orbit_11

theorem worked_orbit_9 :
    let xs := [9, 15, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 9 = xs[i]) ∧
    T^[12] 9 = 1 ∧ (∀ i < 12, T^[i] 9 ≠ 1) ∧
    (∀ i ≤ 12, T^[i] 9 ≤ 74) ∧ T^[4] 9 = 74 ∧
    ((Finset.range 12).filter (fun i => (T^[i] 9) % 2 = 1)).card = 5 := by
  exact FloorRoot3Map.worked_orbit_9

theorem worked_orbit_17 :
    let xs := [17, 29, 50, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 17 = xs[i]) ∧
    T^[13] 17 = 1 ∧ (∀ i < 13, T^[i] 17 ≠ 1) ∧
    (∀ i ≤ 13, T^[i] 17 ≤ 74) ∧ T^[5] 17 = 74 := by
  exact FloorRoot3Map.worked_orbit_17

theorem worked_orbit_27 :
    T^[19] 27 = 1 ∧ (∀ i < 19, T^[i] 27 ≠ 1) ∧
    (∀ i ≤ 19, T^[i] 27 ≤ 116) ∧ (∃ i ≤ 19, T^[i] 27 = 116) := by
  exact FloorRoot3Map.worked_orbit_27

theorem worked_orbit_31 :
    T^[89] 31 = 1 ∧ (∀ i < 89, T^[i] 31 ≠ 1) ∧
    (∀ i ≤ 89, T^[i] 31 ≤ 3836) ∧ T^[36] 31 = 3836 ∧
    T^[70] 31 = 27 ∧ (∀ i < 70, 31 ≤ T^[i] 31) ∧
    ((Finset.range 89).filter (fun i => (T^[i] 31) % 2 = 1)).card = 47 := by
  exact FloorRoot3Map.worked_orbit_31

theorem small_starts_le_40 :
    (∀ n, 1 ≤ n → n ≤ 40 → n ≠ 31 → ∃ r ≤ 21, T^[r] n = 1) ∧
    (T^[12] 29 = 1 ∧ ∀ i < 12, T^[i] 29 ≠ 1) ∧
    (T^[12] 30 = 1 ∧ ∀ i < 12, T^[i] 30 ≠ 1) ∧
    (T^[89] 31 = 1 ∧ ∀ i < 89, T^[i] 31 ≠ 1) ∧
    (T^[5] 32 = 1 ∧ ∀ i < 5, T^[i] 32 ≠ 1) ∧
    (T^[21] 33 = 1 ∧ ∀ i < 21, T^[i] 33 ≠ 1) := by
  exact FloorRoot3Map.small_starts_le_40

theorem companion_F_orbit_11 :
    let xs := [11, 15, 21, 29, 41, 57, 80, 40, 20, 10, 5, 7, 9, 12, 6, 3, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), F^[i] 11 = xs[i]) ∧
    F^[9] 11 = 10 ∧ F^[18] 11 = 1 := by
  exact FloorRoot3Map.companion_F_orbit_11

theorem sibling_ceil3_cycles :
    let c1 : List ℕ := [1, 2]
    let c3 : List ℕ := [3, 6]
    let c19 : List ℕ :=
      [19, 33, 58, 29, 51, 89, 155, 269, 466, 233, 404, 202, 101, 175, 304, 152, 76, 38]
    let c37 : List ℕ := [37, 65, 113, 196, 98, 49, 85, 148, 74]
    (IsCycle T_ceil3 c1.toFinset ∧ c1.toFinset.card = 2 ∧ ∀ x ∈ c1.toFinset, 1 ≤ x) ∧
    (IsCycle T_ceil3 c3.toFinset ∧ c3.toFinset.card = 2 ∧ ∀ x ∈ c3.toFinset, 3 ≤ x) ∧
    (IsCycle T_ceil3 c19.toFinset ∧ c19.toFinset.card = 18 ∧ ∀ x ∈ c19.toFinset, 19 ≤ x) ∧
    (IsCycle T_ceil3 c37.toFinset ∧ c37.toFinset.card = 9 ∧ ∀ x ∈ c37.toFinset, 37 ≤ x) := by
  exact FloorRoot3Map.sibling_ceil3_cycles

theorem sibling_round3_cycles :
    let r1 : List ℕ := [1, 2]
    let r49 : List ℕ :=
      [49, 85, 147, 255, 442, 221, 383, 663, 1148, 574, 287, 497, 861, 1491, 2582, 1291, 2236,
       1118, 559, 968, 484, 242, 121, 210, 105, 182, 91, 158, 79, 137, 237, 410, 205, 355, 615,
       1065, 1845, 3196, 1598, 799, 1384, 692, 346, 173, 300, 150, 75, 130, 65, 113, 196, 98]
    (IsCycle T_round3 r1.toFinset ∧ r1.toFinset.card = 2 ∧ ∀ x ∈ r1.toFinset, 1 ≤ x) ∧
    (IsCycle T_round3 r49.toFinset ∧ r49.toFinset.card = 52 ∧ ∀ x ∈ r49.toFinset, 49 ≤ x) := by
  exact FloorRoot3Map.sibling_round3_cycles

theorem log_one_add_div_one_sub_bounds (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * artanhSum N r ≤ Real.log ((1 + r) / (1 - r)) ∧
    Real.log ((1 + r) / (1 - r)) ≤
      2 * artanhSum N r + 2 * r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) := by
  exact @FloorRoot3Map.log_one_add_div_one_sub_bounds N r hr0 hr1

theorem log_two_bounds :
    (6931471805599452 : ℝ) / 10 ^ 16 ≤ Real.log 2 ∧
    Real.log 2 ≤ (6931471805599454 : ℝ) / 10 ^ 16 := by
  exact FloorRoot3Map.log_two_bounds

theorem log_three_bounds :
    (10986122886681095 : ℝ) / 10 ^ 16 ≤ Real.log 3 ∧
    Real.log 3 ≤ (10986122886681098 : ℝ) / 10 ^ 16 := by
  exact FloorRoot3Map.log_three_bounds

theorem sqrt_three_bounds :
    (17320508 : ℝ) / 10 ^ 7 < Real.sqrt 3 ∧ Real.sqrt 3 < (17320509 : ℝ) / 10 ^ 7 := by
  exact FloorRoot3Map.sqrt_three_bounds

theorem farey_le_of_sum_lt {p₀ q₀ p₁ q₁ a b : ℕ} {α : ℝ}
    (hdet : p₁ * q₀ = p₀ * q₁ + 1) (hq₁ : 1 ≤ q₁) (ha : 1 ≤ a)
    (hα_hi : α < (p₁ : ℝ) / (q₁ : ℝ))
    (hba_lt : (b : ℝ) / (a : ℝ) < α)
    (hsum_lt : a + b < (p₀ + p₁) + (q₀ + q₁)) :
    q₀ * b ≤ p₀ * a := by
  exact @FloorRoot3Map.farey_le_of_sum_lt p₀ q₀ p₁ q₁ a b α hdet hq₁ ha hα_hi hba_lt hsum_lt

theorem cycle_min_le_29309_of_card_lt_1192 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1})
    (hL : C.card < 1192) : C.min' hC.1 ≤ 29309 := by
  exact @FloorRoot3Map.cycle_min_le_29309_of_card_lt_1192 C hC hne hL

theorem no_nontrivial_cycle_lt_1192 {C : Finset ℕ} (hC : IsCycle T C) (hL : C.card < 1192) :
    C = {1} := by
  exact @FloorRoot3Map.no_nontrivial_cycle_lt_1192 C hC hL

theorem no_nontrivial_cycle_le_400 {C : Finset ℕ} (hC : IsCycle T C) (hL : C.card ≤ 400) :
    C = {1} := by
  exact @FloorRoot3Map.no_nontrivial_cycle_le_400 C hC hL

theorem cycle_min_lt_507e7_of_card_lt_398655 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1})
    (hL : C.card < 398655) : C.min' hC.1 < 5070000000 := by
  exact @FloorRoot3Map.cycle_min_lt_507e7_of_card_lt_398655 C hC hne hL

theorem conditional_cycle_length_ge_398655 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1})
    (hmin : ∀ x ∈ C, 12000000000 < x) : 398655 ≤ C.card := by
  exact @FloorRoot3Map.conditional_cycle_length_ge_398655 C hC hne hmin

theorem pair_222404_176251_survives_prop5 :
    222404 + 176251 = 398655 ∧
    0 < (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 ∧
    (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 <
      (222404 : ℝ) / (Real.sqrt 3 * (12000000000 : ℝ) - 1) := by
  exact FloorRoot3Map.pair_222404_176251_survives_prop5


/-! ### Flagship Main Entrypoints (`Main`) and Paper Headline Bundles (`PaperDraft2`) -/

theorem main_double_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = if Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3
              then 3 * n - 1 else 3 * n - 2 := by
  exact @FloorRoot3Map.main_double_odd n hn hy

theorem main_no_all_odd :
    (∀ n, 1 ≤ n → (∃ N, ∀ t ≥ N, (T^[t] n) % 2 = 1) → ∃ r, T^[r] n = 1) ∧
    (∀ n₀ k, 1 < n₀ → 1 ≤ k → (∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) →
      let a := n₀ - 1
      (∀ j ≤ k, T^[2 * j] n₀ = 3 ^ j * a + 1) ∧
      (∀ m, 1 ≤ m → m ≤ k → ternaryDigit ((a : ℝ) * Real.sqrt 3) m ≠ 1) ∧
      (2 ≤ k →
        (∀ m, 1 ≤ m → m ≤ k - 1 → ternaryDigit ((a : ℝ) * Real.sqrt 3) m = 0) ∨
        (∀ m, 1 ≤ m → m ≤ k - 1 → ternaryDigit ((a : ℝ) * Real.sqrt 3) m = 2)) ∧
      3 ^ (k - 1) < 4 * a ∧
      (k : ℝ) < Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 ∧
      Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 <
        Real.logb 3 (4 * (a : ℝ)) + 1) := by
  exact FloorRoot3Map.main_no_all_odd

theorem main_block_bound :
    (∀ v m, HasConsecutiveBlocks v m → m ≤ 4) ∧
    HasConsecutiveBlocks 1793 4 ∧
    (∀ v < 1793, ¬ HasConsecutiveBlocks v 4) := by
  exact FloorRoot3Map.main_block_bound

theorem main_sqrt2_descent :
    (∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, F^[r] n = 1) ∧
    (∀ C : Finset ℕ, IsCycle F C → C = {1}) := by
  exact FloorRoot3Map.main_sqrt2_descent

theorem main_cycle_ineq {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    let a := cycleOddCount C
    let b := cycleEvenCount C
    let nmin := C.min' hC.1
    3 ≤ nmin ∧ nmin % 2 = 1 ∧ 1 ≤ a ∧ 1 ≤ b ∧ a + b = C.card ∧
    2 ^ (2 * b) < 3 ^ a ∧
    0 < Real.sqrt 3 - (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) ∧
    Real.sqrt 3 - (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) < 1 / (nmin : ℝ) ∧
    0 < (a : ℝ) * Real.log (Real.sqrt 3) - (b : ℝ) * Real.log 2 ∧
    (a : ℝ) * Real.log (Real.sqrt 3) - (b : ℝ) * Real.log 2 <
      (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
  exact @FloorRoot3Map.main_cycle_ineq C hC hne

theorem main_unconditional_cycle_exclusion :
    (∀ n, 1 ≤ n → n ≤ 29697 → ∃ r, T^[r] n = 1) ∧
    (∀ C : Finset ℕ, IsCycle T C → C.card < 1192 → C = {1}) ∧
    (∀ C : Finset ℕ, IsCycle T C → C.card ≤ 400 → C = {1}) := by
  exact FloorRoot3Map.main_unconditional_cycle_exclusion

theorem main_conditional_cycle_length_bound :
    (∀ C : Finset ℕ, IsCycle T C → C ≠ {1} → (∀ x ∈ C, 12000000000 < x) → 398655 ≤ C.card) ∧
    (222404 + 176251 = 398655 ∧
     0 < (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 ∧
     (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 <
       (222404 : ℝ) / (Real.sqrt 3 * (12000000000 : ℝ) - 1)) := by
  exact FloorRoot3Map.main_conditional_cycle_length_bound

theorem T_round3_odd_eq_round {n : ℕ} (hodd : n % 2 = 1) :
    |((T_round3 n : ℕ) : ℝ) - (n : ℝ) * Real.sqrt 3| < 1 / 2 := by
  exact @FloorRoot3Map.T_round3_odd_eq_round n hodd

theorem T_round3_odd_unique_nearest_int {n : ℕ} (hodd : n % 2 = 1)
    (m : ℤ) (hm : m ≠ (T_round3 n : ℤ)) :
    |((T_round3 n : ℕ) : ℝ) - (n : ℝ) * Real.sqrt 3| < |(m : ℝ) - (n : ℝ) * Real.sqrt 3| := by
  exact @FloorRoot3Map.T_round3_odd_unique_nearest_int n hodd m hm

theorem Tceil3_le_200_enters_four_cycles :
    ∀ n : ℕ, 1 ≤ n → n ≤ 200 → ∃ r ≤ 240, T_ceil3^[r] n ∈ ceil3CycleNodes := by
  exact FloorRoot3Map.Tceil3_le_200_enters_four_cycles

theorem Tround3_le_200_enters_two_cycles :
    ∀ n : ℕ, 1 ≤ n → n ≤ 200 → ∃ r ≤ 280, T_round3^[r] n ∈ round3CycleNodes := by
  exact FloorRoot3Map.Tround3_le_200_enters_two_cycles

theorem pair_53_42_survives_prop5 :
    53 + 42 = 95 ∧
    2 ^ (2 * 42) < 3 ^ 53 ∧
    0 < (53 : ℝ) * Real.log (Real.sqrt 3) - (42 : ℝ) * Real.log 2 ∧
    (53 : ℝ) * Real.log (Real.sqrt 3) - (42 : ℝ) * Real.log 2 <
      (53 : ℝ) / (Real.sqrt 3 * (29308 : ℝ) - 1) := by
  exact FloorRoot3Map.pair_53_42_survives_prop5

theorem conjecture_implies_unique_cycle (hconj : FloorRoot3Conjecture) :
    FloorRoot3UniqueCycle := by
  exact @FloorRoot3Map.conjecture_implies_unique_cycle hconj

theorem conjecture_implies_eventually_one (hconj : FloorRoot3Conjecture) :
    ∀ n : ℕ, 1 ≤ n → ∃ R : ℕ, ∀ t ≥ R, T^[t] n = 1 := by
  exact @FloorRoot3Map.conjecture_implies_eventually_one hconj

theorem paper_thm1_double_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    Int.fract ((n : ℝ) * Real.sqrt 3) ≠ 1 / Real.sqrt 3 ∧
    T (T n) = (if Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3
               then 3 * n - 1 else 3 * n - 2) ∧
    (3 * n - 1) % 2 = 0 ∧
    T (3 * n - 1) = (3 * n - 1) / 2 ∧
    (3 * n - 2) % 2 = 1 := by
  exact @FloorRoot3Map.paper_thm1_double_odd n hn hy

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
      Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 <
        Real.logb 3 (4 * (a : ℝ)) + 1) := by
  exact FloorRoot3Map.paper_thm2_no_all_odd

theorem paper_thm3_block_bound :
    (∀ v m, HasConsecutiveBlocks v m → m ≤ 4 ∧ ∀ j ≤ m, T^[3 * j] v = blockNext^[j] v) ∧
    (HasConsecutiveBlocks 1793 4 ∧ ∀ v < 1793, ¬ HasConsecutiveBlocks v 4) ∧
    (blockNext 1793 = 2689 ∧ blockNext 2689 = 4033 ∧ blockNext 4033 = 6049 ∧
     blockNext 6049 = 9073 ∧ ¬ IsBlock 9073) ∧
    (T 1793 = 3105 ∧ T 3105 = 5378 ∧ T 5378 = 2689 ∧
     T 2689 = 4657 ∧ T 4657 = 8066 ∧ T 8066 = 4033 ∧
     T 4033 = 6985 ∧ T 6985 = 12098 ∧ T 12098 = 6049 ∧
     T 6049 = 10477 ∧ T 10477 = 18146 ∧ T 18146 = 9073) := by
  exact FloorRoot3Map.paper_thm3_block_bound

theorem paper_thm4_sqrt2_descent :
    (∀ x : ℕ, 1 < x → x % 2 = 1 → ∃ r : ℕ, 1 ≤ r ∧ F^[r] x < x) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, F^[r] n = 1) ∧
    (∀ C : Finset ℕ, IsCycle F C → C = {1}) := by
  exact FloorRoot3Map.paper_thm4_sqrt2_descent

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
      (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
  exact @FloorRoot3Map.paper_prop5_cycle_ineq C hC hne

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
  exact FloorRoot3Map.paper_prop6_cycle_exclusion

end FloorRoot3MapChallenge
