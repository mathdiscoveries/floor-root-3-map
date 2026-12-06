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
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-!
# Statement-First Specification for `FloorRoot3Map`

Structural bounds for the floor-`√3` halving map `T` (`n ↦ n / 2` for even `n`,
`n ↦ ⌊n√3⌋` for odd `n`) and complete convergence of its floor-`√2` companion `F`.

Every definition below is copied verbatim from the proved `FloorRoot3Map` library (same names,
same namespace, same bodies). Every theorem is stated exactly as in the library and left as
`sorry`; the library proves each one with zero `sorry`, zero `native_decide`, and the
standard three axioms only.
-/

@[expose] public section

namespace FloorRoot3Map

/-! ### Definitions: the maps `T`, `F`, their rounding siblings, and cycles -/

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

/-! ### Definitions: distance to the nearest integer and base-3 digits -/

/-- Distance from a real number `x` to the nearest integer: `‖x‖ = min({x}, 1 - {x})`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

/-- The `j`-th (0-indexed) ternary digit after the radix point of `Int.fract x`:
`d_{j+1} = ⌊3 * {3^j * x}⌋ ∈ {0, 1, 2}`. -/
noncomputable def ternaryDigit0 (x : ℝ) (j : ℕ) : ℕ :=
  ⌊(3 : ℝ) * Int.fract ((3 : ℝ) ^ j * x)⌋₊

/-- The `m`-th (1-indexed, `m ≥ 1`) ternary digit after the radix point of `Int.fract x`. -/
noncomputable def ternaryDigit (x : ℝ) (m : ℕ) : ℕ :=
  ternaryDigit0 x (m - 1)

/-! ### Exact floor forms, irrationality, and the trivial cycle -/

theorem T_odd_eq_floor {n : ℕ} (hodd : n % 2 = 1) :
    T n = ⌊(n : ℝ) * Real.sqrt 3⌋₊ := by
  sorry

theorem F_odd_eq_floor {n : ℕ} (hodd : n % 2 = 1) :
    F n = ⌊(n : ℝ) * Real.sqrt 2⌋₊ := by
  sorry

theorem T_ceil3_odd_eq_ceil {n : ℕ} (hodd : n % 2 = 1) :
    T_ceil3 n = ⌈(n : ℝ) * Real.sqrt 3⌉₊ := by
  sorry

theorem fract_mul_sqrt_three_ne_inv {n : ℕ} (hn : 1 ≤ n) :
    Int.fract ((n : ℝ) * Real.sqrt 3) ≠ 1 / Real.sqrt 3 := by
  sorry

theorem hasSum_ternaryDigits (x : ℝ) :
    HasSum (fun j : ℕ => (ternaryDigit0 x j : ℝ) / (3 : ℝ) ^ (j + 1)) (Int.fract x) := by
  sorry

theorem isCycle_singleton_one_T : IsCycle T {1} := by
  sorry

theorem isCycle_singleton_one_F : IsCycle F {1} := by
  sorry

/-! ### Theorem 1: the double-odd step identity -/

/-- **Theorem 1 (`thm_double_odd`, real fractional-part form):** for every odd `n ≥ 1` with
`T n` odd, `T (T n) = 3 * n - 1` if `{n√3} < 1 / √3`, and `T (T n) = 3 * n - 2` otherwise. -/
theorem thm_double_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = if Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3
              then 3 * n - 1 else 3 * n - 2 := by
  sorry

/-- Two-value dichotomy of Theorem 1: two odd steps always give `3n - 1` or `3n - 2`. -/
theorem T_T_mem_pair {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = 3 * n - 1 ∨ T (T n) = 3 * n - 2 := by
  sorry

theorem T_three_mul_sub_one {n : ℕ} (hn : n % 2 = 1) :
    T (3 * n - 1) = (3 * n - 1) / 2 := by
  sorry

/-- If `n`, `T n`, and `T (T n)` are all odd, then necessarily `T (T n) = 3 * n - 2` and
`1 / √3 < {n√3}`. -/
theorem T_T_eq_three_mul_sub_two_of_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1)
    (hz : (T (T n)) % 2 = 1) :
    T (T n) = 3 * n - 2 ∧ 1 / Real.sqrt 3 < Int.fract ((n : ℝ) * Real.sqrt 3) := by
  sorry

/-- Pure-integer square criterion equivalent to `{n√3} < 1 / √3` (for odd `n` with `T n` odd):
`(3n - 1)^2 < 3 * (T n)^2`. -/
theorem fract_lt_inv_sqrt_three_iff_sq {n : ℕ} (hn : n % 2 = 1) :
    Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3 ↔
      (3 * n - 1) ^ 2 < 3 * (T n) ^ 2 := by
  sorry

/-! ### Theorem 2: no non-trivial all-odd orbit and the ternary run bound -/

/-- **Theorem 2, Part 1:** along an odd stretch `n₀, …, n_{2k}`, the even-indexed iterates
grow geometrically as `T^[2 * j] n₀ = 3 ^ j * (n₀ - 1) + 1`. -/
theorem oddRun_even_index_eq {n₀ k : ℕ} (hn0_gt : 1 < n₀)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    ∀ j ≤ k, T^[2 * j] n₀ = 3 ^ j * (n₀ - 1) + 1 := by
  sorry

/-- **Theorem 2, Part 2:** for every `0 ≤ j < k`, the fractional part
`u_j = {3^j * (n₀ - 1) * √3}` lies in `(0, 2 - √3) ∪ (2 - 2/√3, 1)`. -/
theorem oddRun_fract_window {n₀ k : ℕ} (hn0_gt : 1 < n₀)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    ∀ j < k,
      Int.fract ((3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3) < 2 - Real.sqrt 3 ∨
      2 - 2 / Real.sqrt 3 < Int.fract ((3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3) := by
  sorry

/-- **Theorem 2, Part 3:** along an odd stretch of length `2k + 1` from odd `n₀ > 1`
(with `a = n₀ - 1`), the base-3 digits `d₁, …, d_k` of `{a√3}` avoid `1`, and for `k ≥ 2`
the prefix `(d₁, …, d_{k-1})` is uniformly all `0` or uniformly all `2`. -/
theorem oddRun_ternary_digits {n₀ k : ℕ} (hn0_gt : 1 < n₀)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    let x := ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3
    (∀ m, 1 ≤ m → m ≤ k → ternaryDigit x m ≠ 1) ∧
    (2 ≤ k →
      (∀ m, 1 ≤ m → m ≤ k - 1 → ternaryDigit x m = 0) ∨
      (∀ m, 1 ≤ m → m ≤ k - 1 → ternaryDigit x m = 2)) := by
  sorry

/-- Diophantine lower bound: for every integer `a ≥ 2`, `1 / (4 * a) < ‖a√3‖`. -/
theorem inv_four_mul_lt_distToInt_sqrt_three {a : ℕ} (ha : 2 ≤ a) :
    1 / (4 * (a : ℝ)) < distToInt ((a : ℝ) * Real.sqrt 3) := by
  sorry

/-- **Theorem 2, Part 4 (distance, integer, and log bounds):** along an odd stretch of length
`2k + 1` (`k ≥ 1`) starting at odd `n₀ > 1` with `a = n₀ - 1 ≥ 2`:
- `‖a√3‖ < 3^{-(k-1)}`,
- `3 ^ (k - 1) < 4 * a`,
- `k < log_3(1 / ‖a√3‖) + 1 < log_3(4 * a) + 1`. -/
theorem oddRun_bound {n₀ k : ℕ} (hn0_gt : 1 < n₀) (hk : 1 ≤ k)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    let a := n₀ - 1
    distToInt ((a : ℝ) * Real.sqrt 3) < 1 / (3 : ℝ) ^ (k - 1) ∧
    3 ^ (k - 1) < 4 * a ∧
    (k : ℝ) < Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 ∧
    Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 <
      Real.logb 3 (4 * (a : ℝ)) + 1 := by
  sorry

/-- **Theorem 2 (qualitative form):** no orbit starting at an integer `n > 1` stays odd
forever. -/
theorem thm_no_all_odd_of_gt_one {n : ℕ} (hn : 1 < n) :
    ¬ (∀ t : ℕ, (T^[t] n) % 2 = 1) := by
  sorry

/-- **Theorem 2 (`thm_no_all_odd`, full qualitative statement):** no orbit of `T` other than
one that eventually hits `1` (the fixed orbit `1 → 1 → …`) stays odd for all sufficiently
large steps. -/
theorem thm_no_all_odd {n : ℕ} (hn : 1 ≤ n)
    (hevent : ∃ N : ℕ, ∀ t ≥ N, (T^[t] n) % 2 = 1) :
    ∃ r : ℕ, T^[r] n = 1 := by
  sorry

/-! ### Theorem 3: at most four consecutive `3v - 1` blocks, sharp at `1,793` -/

/-- A `3v - 1` block occurs at `v` iff `v` is odd, `T v` is odd, and `T (T v) = 3 * v - 1`. -/
def IsBlock (v : ℕ) : Prop :=
  v % 2 = 1 ∧ (T v) % 2 = 1 ∧ T (T v) = 3 * v - 1

/-- The target integer reached after one three-step `3v - 1` block: `(3v - 1) / 2`. -/
def blockNext (v : ℕ) : ℕ :=
  (3 * v - 1) / 2

/-- `v` initiates `m` consecutive `3v - 1` blocks. -/
def HasConsecutiveBlocks (v m : ℕ) : Prop :=
  ∀ j < m, IsBlock (blockNext^[j] v)

/-- A `3v - 1` block advances three steps of `T` to `blockNext v = (3v - 1) / 2`. -/
theorem T_three_of_isBlock {v : ℕ} (hv : IsBlock v) : T^[3] v = blockNext v := by
  sorry

/-- Iterating `m` consecutive blocks advances `3 * j` steps of `T` to `blockNext^[j] v`. -/
theorem T_three_mul_of_hasConsecutiveBlocks {v m : ℕ} (h : HasConsecutiveBlocks v m) :
    ∀ j ≤ m, T^[3 * j] v = blockNext^[j] v := by
  sorry

/-- Shifted fractional part `d(v) = {v√3} - (√3 - 1)`. -/
noncomputable def blockShift (v : ℕ) : ℝ :=
  Int.fract ((v : ℝ) * Real.sqrt 3) - (Real.sqrt 3 - 1)

/-- Lower endpoint of the continuation window: `L = -2(√3 - 1) / 3`. -/
noncomputable def blockL : ℝ :=
  -(2 * (Real.sqrt 3 - 1) / 3)

/-- Upper endpoint of the continuation window: `U = 1 - 2 / √3`. -/
noncomputable def blockU : ℝ :=
  1 - 2 / Real.sqrt 3

/-- **Core scaling lemma:** if both `v` and `blockNext v` execute `3v - 1` blocks, then
`d(v) ∈ (L, U)` and `d(blockNext v) = (3 / 2) * d(v)`. -/
theorem blockShift_step {v : ℕ} (hv : IsBlock v) (hv' : IsBlock (blockNext v)) :
    blockL < blockShift v ∧ blockShift v < blockU ∧
      blockShift (blockNext v) = (3 / 2 : ℝ) * blockShift v := by
  sorry

/-- **Theorem 3 (`thm_block_bound`, negation of 5 consecutive blocks):** no orbit of `T`
executes five consecutive `3v - 1` blocks. -/
theorem not_hasConsecutiveBlocks_five (v : ℕ) : ¬ HasConsecutiveBlocks v 5 := by
  sorry

/-- **Theorem 3 (`thm_block_bound`, numeric bound):** any run of `m` consecutive `3v - 1` blocks
has length `m ≤ 4`. -/
theorem thm_block_bound {v m : ℕ} (h : HasConsecutiveBlocks v m) : m ≤ 4 := by
  sorry

/-- The explicit 4-block chain `1793 → 2689 → 4033 → 6049 → 9073` under `blockNext`
(12 steps of `T`). -/
theorem block_chain_1793 :
    HasConsecutiveBlocks 1793 4 ∧
    blockNext 1793 = 2689 ∧
    blockNext 2689 = 4033 ∧
    blockNext 4033 = 6049 ∧
    blockNext 6049 = 9073 ∧
    ¬ IsBlock 9073 := by
  sorry

/-- Full 12-step trajectory of `T` along the four consecutive blocks from `1793`. -/
theorem orbit_block_chain_1793 :
    T 1793 = 3105 ∧ T 3105 = 5378 ∧ T 5378 = 2689 ∧
    T 2689 = 4657 ∧ T 4657 = 8066 ∧ T 8066 = 4033 ∧
    T 4033 = 6985 ∧ T 6985 = 12098 ∧ T 12098 = 6049 ∧
    T 6049 = 10477 ∧ T 10477 = 18146 ∧ T 18146 = 9073 := by
  sorry

/-- `1793` is the least start attaining 4 consecutive `3v - 1` blocks. -/
theorem least_four_blocks_is_1793 :
    HasConsecutiveBlocks 1793 4 ∧ ∀ v < 1793, ¬ HasConsecutiveBlocks v 4 := by
  sorry

/-- Least odd starts attaining exactly `0, 1, 2, 3, 4` consecutive blocks are
`1, 3, 17, 241, 1793`. -/
theorem least_block_starts :
    (¬ IsBlock 1) ∧
    (HasConsecutiveBlocks 3 1 ∧ ∀ v < 3, ¬ HasConsecutiveBlocks v 1) ∧
    (HasConsecutiveBlocks 17 2 ∧ ∀ v < 17, ¬ HasConsecutiveBlocks v 2) ∧
    (HasConsecutiveBlocks 241 3 ∧ ∀ v < 241, ¬ HasConsecutiveBlocks v 3) ∧
    (HasConsecutiveBlocks 1793 4 ∧ ∀ v < 1793, ¬ HasConsecutiveBlocks v 4) := by
  sorry

/-! ### Theorem 4: complete convergence of the companion floor-`√2` map -/

/-- Double-odd identity for the companion `floor-√2` map `F`: if `u` and `F u` are odd, then
`F (F u) = 2u - 1` if `{u√2} < 1 / √2` and `2u - 2` otherwise. -/
theorem F_double_odd {u : ℕ} (hu : u % 2 = 1) (hv : (F u) % 2 = 1) :
    F (F u) = if Int.fract ((u : ℝ) * Real.sqrt 2) < 1 / Real.sqrt 2
              then 2 * u - 1 else 2 * u - 2 := by
  sorry

/-- `k` consecutive halvings of `2^k * q` under `F` land at `q`. -/
theorem F_iterate_two_pow_mul (k q : ℕ) : F^[k] (2 ^ k * q) = q := by
  sorry

/-- **Theorem 4 (odd descent lemma):** every odd integer `x > 1` reaches an integer strictly
smaller than `x` under forward iteration of `F`. -/
theorem thm_sqrt2_odd_descends {x : ℕ} (hx_gt : 1 < x) (hx_odd : x % 2 = 1) :
    ∃ r : ℕ, 1 ≤ r ∧ F^[r] x < x := by
  sorry

/-- **Theorem 4 (`thm_sqrt2_descent`):** every positive integer `n ≥ 1` reaches `1` under
iteration of the companion floor-`√2` map `F`. -/
theorem thm_sqrt2_descent : ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, F^[r] n = 1 := by
  sorry

/-- **Theorem 4 (cycle uniqueness):** `{1}` is the unique cycle of the companion floor-`√2`
map `F`. -/
theorem thm_sqrt2_unique_cycle {C : Finset ℕ} (hC : IsCycle F C) : C = {1} := by
  sorry

/-! ### Proposition 5: product inequalities for non-trivial cycles -/

/-- The odd elements of a finite set `C ⊆ ℕ`. -/
def cycleOdd (C : Finset ℕ) : Finset ℕ :=
  C.filter (fun x => x % 2 = 1)

/-- The even elements of a finite set `C ⊆ ℕ`. -/
def cycleEven (C : Finset ℕ) : Finset ℕ :=
  C.filter (fun x => x % 2 = 0)

/-- Number of odd elements in `C`. -/
def cycleOddCount (C : Finset ℕ) : ℕ :=
  (cycleOdd C).card

/-- Number of even elements in `C`. -/
def cycleEvenCount (C : Finset ℕ) : ℕ :=
  (cycleEven C).card

theorem cycleOddCount_add_cycleEvenCount (C : Finset ℕ) :
    cycleOddCount C + cycleEvenCount C = C.card := by
  sorry

/-- Every non-trivial cycle of `T` has odd minimum `n_min ≥ 3`. -/
theorem cycle_min_ge_three_and_odd {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    3 ≤ C.min' hC.1 ∧ (C.min' hC.1) % 2 = 1 := by
  sorry

/-- Every non-trivial cycle of `T` contains at least one odd element and at least one even
element. -/
theorem cycle_odd_even_pos {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    1 ≤ cycleOddCount C ∧ 1 ≤ cycleEvenCount C := by
  sorry

/-- The product of step ratios `T(x) / x` around any cycle `C` of `T` equals `1`. -/
theorem cycle_prod_ratio_eq_one {C : Finset ℕ} (hC : IsCycle T C) :
    (∏ x ∈ C, ((T x : ℝ) / (x : ℝ))) = 1 := by
  sorry

/-- Exact cycle product identity:
`2^b / (√3)^a = ∏_{x ∈ C_odd} (1 - {x√3} / (x√3))`. -/
theorem cycle_prod_factorization {C : Finset ℕ} (hC : IsCycle T C) :
    (2 : ℝ) ^ (cycleEvenCount C) / (Real.sqrt 3) ^ (cycleOddCount C) =
      ∏ x ∈ cycleOdd C, (1 - Int.fract ((x : ℝ) * Real.sqrt 3) / ((x : ℝ) * Real.sqrt 3)) := by
  sorry

/-- Strict two-sided power bracket for a non-trivial cycle `C`:
`(1 - 1 / (√3 * n_min))^a < 2^b / (√3)^a < 1`. -/
theorem cycle_ratio_bracket {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    (1 - 1 / (Real.sqrt 3 * (C.min' hC.1 : ℝ))) ^ (cycleOddCount C) <
      (2 : ℝ) ^ (cycleEvenCount C) / (Real.sqrt 3) ^ (cycleOddCount C) ∧
    (2 : ℝ) ^ (cycleEvenCount C) / (Real.sqrt 3) ^ (cycleOddCount C) < 1 := by
  sorry

/-- **Proposition 5 (`prop_cycle_ineq`):** every non-trivial cycle `C ≠ {1}` of `T` with
`a` odd elements, `b` even elements, and minimum `n_min = min C` satisfies:
1. `n_min ≥ 3` is odd, `a ≥ 1`, `b ≥ 1`, and `a + b = C.card`;
2. `2 ^ (2 * b) < 3 ^ a`;
3. `0 < √3 - 2 ^ (b / a) < 1 / n_min`;
4. `0 < a * ln(√3) - b * ln(2) < a / (√3 * n_min - 1)`. -/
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
  sorry

/-- Convenient `log 3` form of Proposition 5:
`0 < a * ln 3 - 2 * b * ln 2 < 2 * a / (√3 * n_min - 1)`. -/
theorem prop_cycle_ineq_log3 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    let a := cycleOddCount C
    let b := cycleEvenCount C
    let nmin := C.min' hC.1
    0 < (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 ∧
    (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 <
      2 * (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
  sorry

/-! ### Proposition 6: convergence sweep, worked orbits, and sibling cycles -/

/-- Every odd integer `n ∈ [3, 29,697]` strictly drops below `n` under forward iteration of `T`. -/
theorem odd_descends_le_29697 {n : ℕ} (hn3 : 3 ≤ n) (hn_le : n ≤ 29697) (hodd : n % 2 = 1) :
    ∃ r : ℕ, T^[r] n < n := by
  sorry

/-- **Unconditional local convergence (`n ≤ 29,697`):** every positive integer `n ∈ [1, 29,697]`
reaches `1` under `T`. -/
theorem reaches_one_le_29697 : ∀ n : ℕ, 1 ≤ n → n ≤ 29697 → ∃ r : ℕ, T^[r] n = 1 := by
  sorry

/-- Immediate specialization to `n ≤ 29,309` (the exact maximum `n_min` allowed by Proposition 5
for any non-trivial cycle of length `L < 1,192`, and in particular `L ≤ 400`). -/
theorem reaches_one_le_29309 : ∀ n : ℕ, 1 ≤ n → n ≤ 29309 → ∃ r : ℕ, T^[r] n = 1 := by
  sorry

/-- Worked orbit of `7`: `7 → 12 → 6 → 3 → 5 → 8 → 4 → 2 → 1` (`8` steps: `3` odd, `5` even;
peak `12` at step `1`). -/
theorem worked_orbit_7 :
    let xs := [7, 12, 6, 3, 5, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 7 = xs[i]) ∧
    T^[8] 7 = 1 ∧ (∀ i < 8, T^[i] 7 ≠ 1) ∧
    (∀ i ≤ 8, T^[i] 7 ≤ 12) ∧ T^[1] 7 = 12 ∧
    ((Finset.range 8).filter (fun i => (T^[i] 7) % 2 = 1)).card = 3 := by
  sorry

/-- Worked orbit of `11`: `11 → 19 → 32 → 16 → 8 → 4 → 2 → 1` (`7` steps: `2` odd, `5` even;
peak `32 = 3 * 11 - 1` at step `2`). -/
theorem worked_orbit_11 :
    let xs := [11, 19, 32, 16, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 11 = xs[i]) ∧
    T^[7] 11 = 1 ∧ (∀ i < 7, T^[i] 11 ≠ 1) ∧
    (∀ i ≤ 7, T^[i] 11 ≤ 32) ∧ T^[2] 11 = 32 ∧
    ((Finset.range 7).filter (fun i => (T^[i] 11) % 2 = 1)).card = 2 := by
  sorry

/-- Worked orbit of `9`: `9 → 15 → 25 → 43 → 74 → 37 → 64 → 32 → 16 → 8 → 4 → 2 → 1`
(`12` steps: `5` odd, `7` even; peak `74` at step `4`). -/
theorem worked_orbit_9 :
    let xs := [9, 15, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 9 = xs[i]) ∧
    T^[12] 9 = 1 ∧ (∀ i < 12, T^[i] 9 ≠ 1) ∧
    (∀ i ≤ 12, T^[i] 9 ≤ 74) ∧ T^[4] 9 = 74 ∧
    ((Finset.range 12).filter (fun i => (T^[i] 9) % 2 = 1)).card = 5 := by
  sorry

/-- Worked orbit of `17`: `17 → 29 → 50 → 25 → 43 → 74 → 37 → 64 → 32 → 16 → 8 → 4 → 2 → 1`
(`13` steps, peak `74` at step `5`). -/
theorem worked_orbit_17 :
    let xs := [17, 29, 50, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 17 = xs[i]) ∧
    T^[13] 17 = 1 ∧ (∀ i < 13, T^[i] 17 ≠ 1) ∧
    (∀ i ≤ 13, T^[i] 17 ≤ 74) ∧ T^[5] 17 = 74 := by
  sorry

/-- Worked orbit of `27`: reaches `1` in `19` steps with peak `116`. -/
theorem worked_orbit_27 :
    T^[19] 27 = 1 ∧ (∀ i < 19, T^[i] 27 ≠ 1) ∧
    (∀ i ≤ 19, T^[i] 27 ≤ 116) ∧ (∃ i ≤ 19, T^[i] 27 = 116) := by
  sorry

/-- Worked orbit of `31`: `89` steps (`47` odd, `42` even), peak `3,836` at step `36`,
earliest drop below `31` at `27` on step `70`. -/
theorem worked_orbit_31 :
    T^[89] 31 = 1 ∧ (∀ i < 89, T^[i] 31 ≠ 1) ∧
    (∀ i ≤ 89, T^[i] 31 ≤ 3836) ∧ T^[36] 31 = 3836 ∧
    T^[70] 31 = 27 ∧ (∀ i < 70, 31 ≤ T^[i] 31) ∧
    ((Finset.range 89).filter (fun i => (T^[i] 31) % 2 = 1)).card = 47 := by
  sorry

/-- Every `n ∈ [1, 40]` reaches `1` under `T`; every `n ∈ [1, 40] \ {31}` needs at most `21`
steps, and neighbours `29, 30, 31, 32, 33` need exactly `12, 12, 89, 5, 21` steps. -/
theorem small_starts_le_40 :
    (∀ n, 1 ≤ n → n ≤ 40 → n ≠ 31 → ∃ r ≤ 21, T^[r] n = 1) ∧
    (T^[12] 29 = 1 ∧ ∀ i < 12, T^[i] 29 ≠ 1) ∧
    (T^[12] 30 = 1 ∧ ∀ i < 12, T^[i] 30 ≠ 1) ∧
    (T^[89] 31 = 1 ∧ ∀ i < 89, T^[i] 31 ≠ 1) ∧
    (T^[5] 32 = 1 ∧ ∀ i < 5, T^[i] 32 ≠ 1) ∧
    (T^[21] 33 = 1 ∧ ∀ i < 21, T^[i] 33 ≠ 1) := by
  sorry

/-- Worked orbit of `11` under the companion floor-`√2` map `F`:
`11 → 15 → 21 → 29 → 41 → 57 → 80 → 40 → 20 → 10 → 5 → 7 → 9 → 12 → 6 → 3 → 4 → 2 → 1`. -/
theorem companion_F_orbit_11 :
    let xs := [11, 15, 21, 29, 41, 57, 80, 40, 20, 10, 5, 7, 9, 12, 6, 3, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), F^[i] 11 = xs[i]) ∧
    F^[9] 11 = 10 ∧ F^[18] 11 = 1 := by
  sorry

/-- Sibling ceiling-`√3` map (`T_ceil3`, OEIS A264789) has four cycles with least members
`1, 3, 19, 37` and lengths `2, 2, 18, 9`. -/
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
  sorry

/-- Sibling round-to-nearest-`√3` map (`T_round3`) has two cycles with least members `1, 49`
and lengths `2, 52`. -/
theorem sibling_round3_cycles :
    let r1 : List ℕ := [1, 2]
    let r49 : List ℕ :=
      [49, 85, 147, 255, 442, 221, 383, 663, 1148, 574, 287, 497, 861, 1491, 2582, 1291, 2236,
       1118, 559, 968, 484, 242, 121, 210, 105, 182, 91, 158, 79, 137, 237, 410, 205, 355, 615,
       1065, 1845, 3196, 1598, 799, 1384, 692, 346, 173, 300, 150, 75, 130, 65, 113, 196, 98]
    (IsCycle T_round3 r1.toFinset ∧ r1.toFinset.card = 2 ∧ ∀ x ∈ r1.toFinset, 1 ≤ x) ∧
    (IsCycle T_round3 r49.toFinset ∧ r49.toFinset.card = 52 ∧ ∀ x ∈ r49.toFinset, 49 ≤ x) := by
  sorry

/-! ### Proposition 6: unconditional and conditional cycle-length bounds -/

/-- Partial sum `∑_{k=0}^{N-1} t^(2k+1) / (2k+1)` of `artanh(t)` over `ℝ`. -/
noncomputable def artanhSum (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)

/-- Two-sided `artanh` Taylor bracket for `log((1 + r) / (1 - r))` (`0 < r < 1`, any `N : ℕ`). -/
theorem log_one_add_div_one_sub_bounds (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * artanhSum N r ≤ Real.log ((1 + r) / (1 - r)) ∧
    Real.log ((1 + r) / (1 - r)) ≤
      2 * artanhSum N r + 2 * r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) := by
  sorry

/-- **Unimodular Farey separation lemma:** if `p₁ * q₀ = p₀ * q₁ + 1` (`q₁ ≥ 1`), and positive
integers `(a, b)` satisfy `b / a < α < p₁ / q₁` and `a + b < (p₀ + p₁) + (q₀ + q₁)`, then
`q₀ * b ≤ p₀ * a` (i.e., `b / a ≤ p₀ / q₀`). -/
theorem farey_le_of_sum_lt {p₀ q₀ p₁ q₁ a b : ℕ} {α : ℝ}
    (hdet : p₁ * q₀ = p₀ * q₁ + 1) (hq₁ : 1 ≤ q₁) (ha : 1 ≤ a)
    (hα_hi : α < (p₁ : ℝ) / (q₁ : ℝ))
    (hba_lt : (b : ℝ) / (a : ℝ) < α)
    (hsum_lt : a + b < (p₀ + p₁) + (q₀ + q₁)) :
    q₀ * b ≤ p₀ * a := by
  sorry

/-- Any non-trivial cycle of `T` with length `C.card < 1,192` has minimum element `n_min ≤ 29,309`. -/
theorem cycle_min_le_29309_of_card_lt_1192 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1})
    (hL : C.card < 1192) : C.min' hC.1 ≤ 29309 := by
  sorry

/-- **Unconditional cycle exclusion (`L < 1,192`):** `{1}` is the unique cycle of `T` of total
length strictly less than `1,192`. -/
theorem no_nontrivial_cycle_lt_1192 {C : Finset ℕ} (hC : IsCycle T C) (hL : C.card < 1192) :
    C = {1} := by
  sorry

/-- **Proposition 6, Part 3 (unconditional `L ≤ 400` cycle exclusion):** `{1}` is unconditionally
the unique cycle of `T` of total length `L ≤ 400`. -/
theorem no_nontrivial_cycle_le_400 {C : Finset ℕ} (hC : IsCycle T C) (hL : C.card ≤ 400) :
    C = {1} := by
  sorry

/-- Any non-trivial cycle of `T` with length `C.card < 398,655` has minimum element
`n_min < 5,070,000,000`. -/
theorem cycle_min_lt_507e7_of_card_lt_398655 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1})
    (hL : C.card < 398655) : C.min' hC.1 < 5070000000 := by
  sorry

/-- **Proposition 6, Part 4 (conditional cycle length bound `L ≥ 398,655`):**
if every element of a non-trivial cycle `C ≠ {1}` exceeds `1.2 × 10^10` (in fact even
`5.07 × 10^9`), then `C` has length `C.card ≥ 398,655`. -/
theorem conditional_cycle_length_ge_398655 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1})
    (hmin : ∀ x ∈ C, 12000000000 < x) : 398655 ≤ C.card := by
  sorry

/-! ### Main theorems (`FloorRoot3Map.Main`) -/

/-- **Main Theorem 1 (Double-Odd Step Identity):** for odd `n ≥ 1` with `T n` odd,
`T (T n) = 3n - 1` iff `{n√3} < 1/√3` and `3n - 2` otherwise. -/
theorem main_double_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = if Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3
              then 3 * n - 1 else 3 * n - 2 := by
  sorry

/-- **Main Theorem 2 (No Non-Trivial All-Odd Orbit & Ternary Run Bound):**
(a) any eventually all-odd orbit of `T` hits `1`;
(b) along `2k + 1` consecutive odd iterates from odd `n₀ > 1` (`k ≥ 1`, `a = n₀ - 1`),
`T^[2j] n₀ = 3^j a + 1`, the ternary digits `(d₁, …, d_k)` of `{a√3}` avoid `1` and have
uniform `0` or `2` prefix `(d₁, …, d_{k-1})`, and `k < log₃(1/‖a√3‖) + 1 < log₃(4a) + 1`. -/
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
      Real.logb 3 (1 / distToInt ((a : ℝ) * Real.sqrt 3)) + 1 < Real.logb 3 (4 * (a : ℝ)) + 1) := by
  sorry

/-- **Main Theorem 3 (At Most Four Consecutive `3v - 1` Blocks, Sharp at `1,793`):**
no orbit executes `5` consecutive `3v - 1` blocks (`m ≤ 4`), and `v = 1,793` is the least
start attaining `4` consecutive blocks (`1793 → 2689 → 4033 → 6049 → 9073`). -/
theorem main_block_bound :
    (∀ v m, HasConsecutiveBlocks v m → m ≤ 4) ∧
    HasConsecutiveBlocks 1793 4 ∧
    (∀ v < 1793, ¬ HasConsecutiveBlocks v 4) := by
  sorry

/-- **Main Theorem 4 (Complete Convergence of Companion Floor-`√2` Map):**
every positive integer `n ≥ 1` reaches `1` under `F`, and `{1}` is the unique cycle of `F`. -/
theorem main_sqrt2_descent :
    (∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, F^[r] n = 1) ∧
    (∀ C : Finset ℕ, IsCycle F C → C = {1}) := by
  sorry

/-- **Main Proposition 5 (Product Inequality for Non-Trivial Cycles):**
every non-trivial cycle `C ≠ {1}` of `T` with `a` odd elements, `b` even elements, and minimum
`n_min` satisfies `n_min ≥ 3` odd, `2^(2b) < 3^a`, `0 < √3 - 2^(b/a) < 1 / n_min`, and
`0 < a ln(√3) - b ln 2 < a / (√3 n_min - 1)`. -/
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
  sorry

/-- **Main Proposition 6A (Unconditional Cycle Exclusion `L ≤ 400`, Strengthened to `L < 1,192`):**
every `n ∈ [1, 29,697]` reaches `1` under `T`, and `{1}` is unconditionally the unique cycle of
`T` of length `L < 1,192` (and in particular of length `L ≤ 400`). -/
theorem main_unconditional_cycle_exclusion :
    (∀ n, 1 ≤ n → n ≤ 29697 → ∃ r, T^[r] n = 1) ∧
    (∀ C : Finset ℕ, IsCycle T C → C.card < 1192 → C = {1}) ∧
    (∀ C : Finset ℕ, IsCycle T C → C.card ≤ 400 → C = {1}) := by
  sorry

/-- **Main Proposition 6B (Conditional Cycle Length Lower Bound `L ≥ 398,655`):**
every non-trivial cycle `C ≠ {1}` with `n_min > 1.2 × 10^10` (indeed even `n_min ≥ 5.07 × 10^9`)
has length `C.card ≥ 398,655`, and `(a, b) = (222,404, 176,251)` of length `398,655` is the
sharp surviving pair under Proposition 5 at `n_min = 1.2 × 10^10`. -/
theorem main_conditional_cycle_length_bound :
    (∀ C : Finset ℕ, IsCycle T C → C ≠ {1} → (∀ x ∈ C, 12000000000 < x) → 398655 ≤ C.card) ∧
    (222404 + 176251 = 398655 ∧
     0 < (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 ∧
     (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 <
       (222404 : ℝ) / (Real.sqrt 3 * (12000000000 : ℝ) - 1)) := by
  sorry

end FloorRoot3Map
