/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

import Mathlib.Tactic

/-!
# Sanity and Hypothesis-Satisfiability Calibration Suite for `FloorRoot3Map`

Self-contained pure-kernel hypothesis-satisfiability witness, open-problem conditional equivalence
receipt, and affirmative/negative definition calibration tests checking the declarations
specified in `Challenge.lean` (which intentionally holds 6 `sorry` specification placeholders
per the Palomar Comparator interface). All theorems in this file, `Solution.lean`, and the
`FloorRoot3Map` library compile with zero `sorry` and standard axioms only.
-/

@[expose] public section

namespace FloorRoot3MapSanity

open FloorRoot3Map

/-! ### Hypothesis-Satisfiability Witness and Open-Problem Conditional Receipt -/

theorem paper_thm1_double_odd_nonvacuous :
    ∃ (n : ℕ) (_ : n % 2 = 1) (_ : (T n) % 2 = 1), True :=
  ⟨3, rfl, by norm_num [T], trivial⟩

/-- Conditional hypothesis-satisfiability equivalence receipt for `paper_prop5_cycle_ineq`:
a non-trivial cycle `C ≠ {1}` of `T` exists if and only if the open cycle-uniqueness
problem `FloorRoot3UniqueCycle` fails. -/
theorem paper_prop5_cycle_ineq_cond :
    (∃ (C : Finset ℕ) (_ : IsCycle T C) (_ : C ≠ {1}), True) ↔ ¬ FloorRoot3UniqueCycle := by
  constructor
  · rintro ⟨C, hC, hne, _⟩ huniq
    exact hne (huniq C hC)
  · intro hne
    by_contra h
    apply hne
    intro C hC
    by_contra hCne
    exact h ⟨C, hC, hCne, trivial⟩

/-! ### Affirmative and Negative Definition Calibration Tests -/

theorem T_pos : T 3 = 5 := by norm_num [T]
theorem T_neg : T 3 ≠ 6 := by norm_num [T]

theorem F_pos : F 3 = 4 := by norm_num [F]
theorem F_neg : F 3 ≠ 5 := by norm_num [F]

theorem T_ceil3_pos : T_ceil3 3 = 6 := by norm_num [T_ceil3]
theorem T_ceil3_neg : T_ceil3 3 ≠ 5 := by norm_num [T_ceil3]

theorem T_round3_pos : T_round3 3 = 5 := by norm_num [T_round3]
theorem T_round3_neg : T_round3 3 ≠ 6 := by norm_num [T_round3]

theorem isCycle_pos : IsCycle T ({1} : Finset ℕ) := by
  refine ⟨⟨1, by simp⟩, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    omega
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    simp only [Finset.mem_singleton]
    norm_num [T]
  · intro x hx y hy
    simp only [Finset.mem_singleton] at hx hy
    subst hx
    subst hy
    exact ⟨0, rfl⟩

theorem isCycle_neg : ¬ IsCycle T (∅ : Finset ℕ) := by
  rintro ⟨hne, _⟩
  exact Finset.not_nonempty_empty hne

theorem distToInt_pos : distToInt (0 : ℝ) = 0 := by
  simp [distToInt]

theorem distToInt_neg : distToInt ((1 : ℝ) / 4) ≠ 0 := by
  unfold distToInt
  have hf : Int.fract ((1 : ℝ) / 4) = (1 : ℝ) / 4 := by
    rw [Int.fract_eq_self]
    constructor <;> norm_num
  rw [hf]
  norm_num

theorem ternaryDigit0_pos : ternaryDigit0 ((1 : ℝ) / 2) 0 = 1 := by
  unfold ternaryDigit0
  have hf : Int.fract ((3 : ℝ) ^ 0 * ((1 : ℝ) / 2)) = (1 : ℝ) / 2 := by
    rw [pow_zero, one_mul, Int.fract_eq_self]
    constructor <;> norm_num
  rw [hf, Nat.floor_eq_iff (by norm_num)]
  constructor <;> norm_num

theorem ternaryDigit0_neg : ternaryDigit0 ((1 : ℝ) / 2) 0 ≠ 0 := by
  rw [ternaryDigit0_pos]
  decide

theorem ternaryDigit_pos : ternaryDigit ((1 : ℝ) / 2) 1 = 1 :=
  ternaryDigit0_pos

theorem ternaryDigit_neg : ternaryDigit ((1 : ℝ) / 2) 1 ≠ 0 :=
  ternaryDigit0_neg

theorem isBlock_pos : IsBlock 3 := by
  norm_num [IsBlock, T]

theorem isBlock_neg : ¬ IsBlock 1 := by
  norm_num [IsBlock, T]

theorem blockNext_pos : blockNext 1793 = 2689 := by decide
theorem blockNext_neg : blockNext 1793 ≠ 2690 := by decide

theorem hasConsecutiveBlocks_pos : HasConsecutiveBlocks 3 1 := by
  intro j hj
  interval_cases j
  simpa using isBlock_pos

theorem hasConsecutiveBlocks_neg : ¬ HasConsecutiveBlocks 1 1 := by
  intro h
  have h0 := h 0 (by decide)
  simpa using isBlock_neg h0

theorem cycleOdd_pos : cycleOdd ({1, 2, 3} : Finset ℕ) = {1, 3} := by decide
theorem cycleOdd_neg : cycleOdd ({1, 2, 3} : Finset ℕ) ≠ {2} := by decide

theorem cycleEven_pos : cycleEven ({1, 2, 3} : Finset ℕ) = {2} := by decide
theorem cycleEven_neg : cycleEven ({1, 2, 3} : Finset ℕ) ≠ {1, 3} := by decide

theorem cycleOddCount_pos : cycleOddCount ({1, 2, 3} : Finset ℕ) = 2 := by decide
theorem cycleOddCount_neg : cycleOddCount ({1, 2, 3} : Finset ℕ) ≠ 1 := by decide

theorem cycleEvenCount_pos : cycleEvenCount ({1, 2, 3} : Finset ℕ) = 1 := by decide
theorem cycleEvenCount_neg : cycleEvenCount ({1, 2, 3} : Finset ℕ) ≠ 2 := by decide

theorem ceil3CycleNodes_pos : 19 ∈ ceil3CycleNodes := by decide
theorem ceil3CycleNodes_neg : 0 ∉ ceil3CycleNodes := by decide

theorem round3CycleNodes_pos : 49 ∈ round3CycleNodes := by decide
theorem round3CycleNodes_neg : 0 ∉ round3CycleNodes := by decide

end FloorRoot3MapSanity
