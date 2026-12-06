/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Logic.Function.Iterate

/-!
# Palomar Challenge: The Floor-√3 Halving Map (6 Headline Theorems)

Self-contained Lean 4.35 + Mathlib specification of the floor-`√3` halving map
`T(n) = n / 2` (even `n`), `T(n) = ⌊n√3⌋` (odd `n`) and its companion floor-`√2`
map `F`, comparing all 6 proved headline results:
1. `paper_thm1_double_odd` — double-odd step dichotomy `{3n - 1, 3n - 2}`;
2. `paper_thm2_no_all_odd` — no non-trivial all-odd orbit and base-3 odd-run bound;
3. `paper_thm3_block_bound` — sharp 4-block upper bound minimal at `1,793`;
4. `paper_thm4_sqrt2_descent` — global convergence and unique cycle `{1}` of `F`;
5. `paper_prop5_cycle_ineq` — product and logarithmic inequalities for any cycle `C ≠ {1}`;
6. `paper_prop6_cycle_exclusion` — convergence through `29,697`, worked orbits, sibling cycles,
   unconditional exclusion `L < 1,192`, and conditional bound `L ≥ 398,655` for `n_min ≥ 5.07 × 10^9`.
-/

@[expose] public section

namespace FloorRoot3Map

/-! ### Core Definitions -/

/-- The floor-`√3` halving map `T : ℕ → ℕ`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else Nat.sqrt (3 * n ^ 2)

/-- The companion floor-`√2` halving map `F : ℕ → ℕ`. -/
def F (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else Nat.sqrt (2 * n ^ 2)

/-- The ceiling-`√3` sibling map `T_ceil3 : ℕ → ℕ`. -/
def T_ceil3 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else Nat.sqrt (3 * n ^ 2) + 1

/-- The round-to-nearest-`√3` sibling map `T_round3 : ℕ → ℕ`. -/
def T_round3 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (Nat.sqrt (12 * n ^ 2) + 1) / 2

/-- A nonempty finite set `C ⊆ ℤ_{≥ 1}` is a cycle of `f` if `f` maps `C` into `C` and every
element of `C` reaches every other element of `C` under forward iteration of `f`. -/
def IsCycle (f : ℕ → ℕ) (C : Finset ℕ) : Prop :=
  C.Nonempty ∧ (∀ x ∈ C, 1 ≤ x) ∧ (∀ x ∈ C, f x ∈ C) ∧
    (∀ x ∈ C, ∀ y ∈ C, ∃ k : ℕ, f^[k] x = y)

/-- Open global convergence conjecture: every positive integer reaches `1` under `T`. -/
def FloorRoot3Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, T^[r] n = 1

/-- Open cycle-uniqueness conjecture: `{1}` is the unique cycle of `T`. -/
def FloorRoot3UniqueCycle : Prop :=
  ∀ C : Finset ℕ, IsCycle T C → C = {1}

/-- Distance from a real number `x` to the nearest integer: `‖x‖ = min({x}, 1 - {x})`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

/-- The `j`-th (0-indexed) ternary digit after the radix point of `Int.fract x`. -/
noncomputable def ternaryDigit0 (x : ℝ) (j : ℕ) : ℕ :=
  ⌊(3 : ℝ) * Int.fract ((3 : ℝ) ^ j * x)⌋₊

/-- The `m`-th (1-indexed, `m ≥ 1`) ternary digit after the radix point of `Int.fract x`. -/
noncomputable def ternaryDigit (x : ℝ) (m : ℕ) : ℕ :=
  ternaryDigit0 x (m - 1)

/-- `v` starts a three-step `3v - 1` halving block of `T`. -/
def IsBlock (v : ℕ) : Prop :=
  v % 2 = 1 ∧ (T v) % 2 = 1 ∧ T (T v) = 3 * v - 1

/-- The target integer reached after one three-step `3v - 1` block: `(3v - 1) / 2`. -/
def blockNext (v : ℕ) : ℕ :=
  (3 * v - 1) / 2

/-- `v` initiates `m` consecutive `3v - 1` blocks. -/
def HasConsecutiveBlocks (v m : ℕ) : Prop :=
  ∀ j < m, IsBlock (blockNext^[j] v)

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

/-- Canonical list of all `31` members of the four cycles of `T_ceil3`. -/
def ceil3CycleNodes : List ℕ :=
  [1, 2, 3, 6,
   19, 33, 58, 29, 51, 89, 155, 269, 466, 233, 404, 202, 101, 175, 304, 152, 76, 38,
   37, 65, 113, 196, 98, 49, 85, 148, 74]

/-- Canonical list of all `54` members of the two cycles of `T_round3`. -/
def round3CycleNodes : List ℕ :=
  [1, 2,
   49, 85, 147, 255, 442, 221, 383, 663, 1148, 574, 287, 497, 861, 1491, 2582, 1291, 2236,
   1118, 559, 968, 484, 242, 121, 210, 105, 182, 91, 158, 79, 137, 237, 410, 205, 355, 615,
   1065, 1845, 3196, 1598, 799, 1384, 692, 346, 173, 300, 150, 75, 130, 65, 113, 196, 98]

/-! ### Compared Headline Theorem Statements -/

theorem paper_thm1_double_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    Int.fract ((n : ℝ) * Real.sqrt 3) ≠ 1 / Real.sqrt 3 ∧
    T (T n) = (if Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3
               then 3 * n - 1 else 3 * n - 2) ∧
    (3 * n - 1) % 2 = 0 ∧
    T (3 * n - 1) = (3 * n - 1) / 2 ∧
    (3 * n - 2) % 2 = 1 := by
  sorry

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
  sorry

theorem paper_thm3_block_bound :
    (∀ v m, HasConsecutiveBlocks v m → m ≤ 4 ∧ ∀ j ≤ m, T^[3 * j] v = blockNext^[j] v) ∧
    (HasConsecutiveBlocks 1793 4 ∧ ∀ v < 1793, ¬ HasConsecutiveBlocks v 4) ∧
    (blockNext 1793 = 2689 ∧ blockNext 2689 = 4033 ∧ blockNext 4033 = 6049 ∧
     blockNext 6049 = 9073 ∧ ¬ IsBlock 9073) ∧
    (T 1793 = 3105 ∧ T 3105 = 5378 ∧ T 5378 = 2689 ∧
     T 2689 = 4657 ∧ T 4657 = 8066 ∧ T 8066 = 4033 ∧
     T 4033 = 6985 ∧ T 6985 = 12098 ∧ T 12098 = 6049 ∧
     T 6049 = 10477 ∧ T 10477 = 18146 ∧ T 18146 = 9073) := by
  sorry

theorem paper_thm4_sqrt2_descent :
    (∀ x : ℕ, 1 < x → x % 2 = 1 → ∃ r : ℕ, 1 ≤ r ∧ F^[r] x < x) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, F^[r] n = 1) ∧
    (∀ C : Finset ℕ, IsCycle F C → C = {1}) := by
  sorry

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
  sorry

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
  sorry

end FloorRoot3Map
