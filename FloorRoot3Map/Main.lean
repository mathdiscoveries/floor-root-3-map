/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.DoubleOdd
public import FloorRoot3Map.NoAllOdd
public import FloorRoot3Map.BlockBound
public import FloorRoot3Map.Sqrt2Descent
public import FloorRoot3Map.CycleIneq
public import FloorRoot3Map.WorkedOrbits
public import FloorRoot3Map.DescentSweep
public import FloorRoot3Map.CycleExclusion

/-!
# Main Theorems for the Floor-√3 Halving Map (`FloorRoot3Map`)

Summary entrypoint re-exposing all flagship 100% unconditional pure-kernel Lean 4 theorems for
*Structural Bounds and Evidence for the Floor-√3 Halving Map* (`floor-root-3-map`):
1. **Theorem 1 (`main_double_odd`):** Double-odd step identity `T (T n) ∈ {3n - 1, 3n - 2}`.
2. **Theorem 2 (`main_no_all_odd`):** No non-trivial all-odd orbit and quantitative ternary
   run bound `n_{2j} = 3^j a + 1`, uniform `0/2` ternary prefix, `k < log₃(1/‖a√3‖) + 1 < log₃(4a) + 1`.
3. **Theorem 3 (`main_block_bound`):** At most `4` consecutive `3v - 1` blocks, sharp and
   minimal at `v = 1,793`.
4. **Theorem 4 (`main_sqrt2_descent`):** Complete convergence to `1` and unique cycle `{1}`
   for the companion floor-`√2` halving map `F`.
5. **Proposition 5 (`main_cycle_ineq`):** Cycle-product inequalities `2^(2b) < 3^a`,
   `0 < √3 - 2^(b/a) < 1 / n_min`, and `0 < a ln(√3) - b ln 2 < a / (√3 n_min - 1)`.
6. **Proposition 6 (`main_unconditional_cycle_exclusion`, `main_conditional_cycle_length_bound`):**
   Unconditional exclusion of every non-trivial cycle of length `L < 1,192` (hence `L ≤ 400`),
   and conditional length lower bound `L ≥ 398,655` given `n_min > 1.2 × 10^10` (with
   `(a, b) = (222,404, 176,251)` surviving the scalar Proposition 5 inequality relaxation at
   `n_min = 1.2 × 10^10`; this witnesses feasibility of the numerical relaxation, not existence
   of an actual cycle of `T`).
7. **Conjecture 7 (`FloorRoot3Conjecture`, `FloorRoot3UniqueCycle`):** Faithful formal
   statements of the unsettled global convergence conjecture (NOT claimed proved).
-/

@[expose] public section

namespace FloorRoot3Map

/-- **Main Theorem 1 (Double-Odd Step Identity):** for odd `n ≥ 1` with `T n` odd,
`T (T n) = 3n - 1` iff `{n√3} < 1/√3` and `3n - 2` otherwise. -/
theorem main_double_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = if Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3
              then 3 * n - 1 else 3 * n - 2 :=
  thm_double_odd hn hy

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
  refine ⟨fun n hn hev => thm_no_all_odd hn hev, fun n₀ k hn0 hk hall => ?_⟩
  have h1 := oddRun_even_index_eq hn0 hall
  have h3 := oddRun_ternary_digits hn0 hall
  have h4 := oddRun_bound hn0 hk hall
  exact ⟨h1, h3.1, h3.2, h4.2.1, h4.2.2.1, h4.2.2.2⟩

/-- **Main Theorem 3 (At Most Four Consecutive `3v - 1` Blocks, Sharp at `1,793`):**
no orbit executes `5` consecutive `3v - 1` blocks (`m ≤ 4`), and `v = 1,793` is the least
start attaining `4` consecutive blocks (`1793 → 2689 → 4033 → 6049 → 9073`). -/
theorem main_block_bound :
    (∀ v m, HasConsecutiveBlocks v m → m ≤ 4) ∧
    HasConsecutiveBlocks 1793 4 ∧
    (∀ v < 1793, ¬ HasConsecutiveBlocks v 4) :=
  ⟨fun _ _ h => thm_block_bound h, least_four_blocks_is_1793.1, least_four_blocks_is_1793.2⟩

/-- **Main Theorem 4 (Complete Convergence of Companion Floor-`√2` Map):**
every positive integer `n ≥ 1` reaches `1` under `F`, and `{1}` is the unique cycle of `F`. -/
theorem main_sqrt2_descent :
    (∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, F^[r] n = 1) ∧
    (∀ C : Finset ℕ, IsCycle F C → C = {1}) :=
  ⟨thm_sqrt2_descent, fun _ hC => thm_sqrt2_unique_cycle hC⟩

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
      (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) :=
  prop_cycle_ineq hC hne

/-- **Main Proposition 6A (Unconditional Cycle Exclusion `L ≤ 400`, Strengthened to `L < 1,192`):**
every `n ∈ [1, 29,697]` reaches `1` under `T`, and `{1}` is unconditionally the unique cycle of
`T` of length `L < 1,192` (and in particular of length `L ≤ 400`). -/
theorem main_unconditional_cycle_exclusion :
    (∀ n, 1 ≤ n → n ≤ 29697 → ∃ r, T^[r] n = 1) ∧
    (∀ C : Finset ℕ, IsCycle T C → C.card < 1192 → C = {1}) ∧
    (∀ C : Finset ℕ, IsCycle T C → C.card ≤ 400 → C = {1}) :=
  ⟨reaches_one_le_29697, fun _ hC hL => no_nontrivial_cycle_lt_1192 hC hL,
    fun _ hC hL => no_nontrivial_cycle_le_400 hC hL⟩

/-- **Main Proposition 6B (Conditional Cycle Length Lower Bound `L ≥ 398,655`):**
every non-trivial cycle `C ≠ {1}` with `n_min > 1.2 × 10^10` (indeed even `n_min ≥ 5.07 × 10^9`)
has length `C.card ≥ 398,655`, and the mediant pair `(a, b) = (222,404, 176,251)` of sum
`398,655` survives the scalar Proposition 5 inequality relaxation at `n_min = 1.2 × 10^10`
(demonstrating feasibility of the scalar inequality bound, not existence of a cycle of `T`). -/
theorem main_conditional_cycle_length_bound :
    (∀ C : Finset ℕ, IsCycle T C → C ≠ {1} → (∀ x ∈ C, 12000000000 < x) → 398655 ≤ C.card) ∧
    (222404 + 176251 = 398655 ∧
     0 < (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 ∧
     (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 <
       (222404 : ℝ) / (Real.sqrt 3 * (12000000000 : ℝ) - 1)) :=
  ⟨fun _ hC hne hmin => conditional_cycle_length_ge_398655 hC hne hmin,
    pair_222404_176251_survives_prop5⟩

end FloorRoot3Map
