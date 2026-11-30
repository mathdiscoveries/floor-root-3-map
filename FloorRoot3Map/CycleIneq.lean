/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic

/-!
# Proposition 5: Product Inequality for Non-Trivial Cycles (`prop_cycle_ineq`)

Formalizes Proposition 5 of *Structural Bounds and Evidence for the Floor-√3 Halving Map*:
suppose `C ⊆ ℤ_{≥ 1}` is a finite cycle of `T` other than `{1}`, with `a` odd elements, `b`
even elements (total length `L = a + b = C.card`), and minimum element `n_min = min C`. Then:
1. `n_min ≥ 3` is odd, `a ≥ 1`, and `b ≥ 1`;
2. `2 ^ (2 * b) < 3 ^ a`;
3. `0 < √3 - 2 ^ (b / a) < 1 / n_min`; and
4. `0 < a * ln(√3) - b * ln(2) < a / (√3 * n_min - 1)`.
-/

@[expose] public section

namespace FloorRoot3Map

/-! ## Section 1: Odd/Even Cycle Partition and Minimum/Count Properties -/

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

theorem cycleOdd_disjoint_cycleEven (C : Finset ℕ) :
    Disjoint (cycleOdd C) (cycleEven C) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [cycleOdd, cycleEven, Finset.mem_filter] at hx1 hx2
  omega

theorem cycleOdd_union_cycleEven (C : Finset ℕ) :
    cycleOdd C ∪ cycleEven C = C := by
  ext x
  simp only [cycleOdd, cycleEven, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    by_cases h : x % 2 = 1
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, by omega⟩

theorem cycleOddCount_add_cycleEvenCount (C : Finset ℕ) :
    cycleOddCount C + cycleEvenCount C = C.card := by
  unfold cycleOddCount cycleEvenCount
  rw [← Finset.card_union_of_disjoint (cycleOdd_disjoint_cycleEven C), cycleOdd_union_cycleEven]

/-- Every non-trivial cycle of `T` has odd minimum `n_min ≥ 3`. -/
theorem cycle_min_ge_three_and_odd {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    3 ≤ C.min' hC.1 ∧ (C.min' hC.1) % 2 = 1 := by
  set nmin := C.min' hC.1
  have hmem : nmin ∈ C := Finset.min'_mem C hC.1
  have hge1 : 1 ≤ nmin := hC.2.1 nmin hmem
  have hne1 : nmin ≠ 1 := by
    intro h1
    have h1mem : 1 ∈ C := h1 ▸ hmem
    exact hne (isCycle_eq_singleton_one_of_reaches_one T_one hC ⟨1, h1mem, 0, rfl⟩)
  have hodd : nmin % 2 = 1 := by
    by_contra hnot
    have heven : nmin % 2 = 0 := by omega
    have hTmem : T nmin ∈ C := hC.2.2.1 nmin hmem
    have hle : nmin ≤ T nmin := Finset.min'_le C (T nmin) hTmem
    rw [T_even heven] at hle
    omega
  exact ⟨by omega, hodd⟩

/-- Every non-trivial cycle of `T` contains at least one odd element and at least one even
element. -/
theorem cycle_odd_even_pos {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    1 ≤ cycleOddCount C ∧ 1 ≤ cycleEvenCount C := by
  obtain ⟨hmin3, hmin_odd⟩ := cycle_min_ge_three_and_odd hC hne
  have hodd_pos : 1 ≤ cycleOddCount C := by
    have hmem : C.min' hC.1 ∈ cycleOdd C := by
      simp only [cycleOdd, Finset.mem_filter]
      exact ⟨Finset.min'_mem C hC.1, hmin_odd⟩
    exact Finset.card_pos.mpr ⟨C.min' hC.1, hmem⟩
  have heven_pos : 1 ≤ cycleEvenCount C := by
    by_contra hnot
    have hcard0 : (cycleEven C).card = 0 := by unfold cycleEvenCount at hnot; omega
    have hempty : cycleEven C = ∅ := Finset.card_eq_zero.mp hcard0
    set M := C.max' hC.1
    have hM_mem : M ∈ C := Finset.max'_mem C hC.1
    have hM_ge3 : 3 ≤ M := le_trans hmin3 (Finset.min'_le C M hM_mem)
    have hM_odd : M % 2 = 1 := by
      by_contra hne_odd
      have hM_even : M % 2 = 0 := by omega
      have hM_in : M ∈ cycleEven C := by
        simp only [cycleEven, Finset.mem_filter]
        exact ⟨hM_mem, hM_even⟩
      rw [hempty] at hM_in
      exact Finset.notMem_empty M hM_in
    have hlt : M < T M := T_gt_of_odd hM_ge3 hM_odd
    have hle : T M ≤ M := Finset.le_max' C (T M) (hC.2.2.1 M hM_mem)
    omega
  exact ⟨hodd_pos, heven_pos⟩

/-! ## Section 2: Cycle Product Factorization and Ratio Bracket -/

/-- Because `T` permutes any cycle `C`, the product of `T x` over `C` equals the product of `x`. -/
theorem cycle_prod_T_eq {C : Finset ℕ} (hC : IsCycle T C) :
    (∏ x ∈ C, (T x : ℝ)) = ∏ x ∈ C, (x : ℝ) := by
  have hbij := isCycle_bijOn hC
  refine Finset.prod_bij (fun x _ => T x) ?_ ?_ ?_ ?_
  · intro x hx; exact hC.2.2.1 x hx
  · intro x₁ hx₁ x₂ hx₂ h; exact hbij.2.1 hx₁ hx₂ h
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hbij.2.2 hy
    exact ⟨x, hx, hxy⟩
  · intro _ _; rfl

/-- The product of step ratios `T(x) / x` around any cycle `C` of `T` equals `1`. -/
theorem cycle_prod_ratio_eq_one {C : Finset ℕ} (hC : IsCycle T C) :
    (∏ x ∈ C, ((T x : ℝ) / (x : ℝ))) = 1 := by
  rw [Finset.prod_div_distrib, cycle_prod_T_eq hC]
  refine div_self ?_
  rw [Finset.prod_ne_zero_iff]
  intro x hx
  have hx1 : 1 ≤ x := hC.2.1 x hx
  positivity

/-- Exact cycle product identity:
`2^b / (√3)^a = ∏_{x ∈ C_odd} (1 - {x√3} / (x√3))`. -/
theorem cycle_prod_factorization {C : Finset ℕ} (hC : IsCycle T C) :
    (2 : ℝ) ^ (cycleEvenCount C) / (Real.sqrt 3) ^ (cycleOddCount C) =
      ∏ x ∈ cycleOdd C, (1 - Int.fract ((x : ℝ) * Real.sqrt 3) / ((x : ℝ) * Real.sqrt 3)) := by
  have h1 := cycle_prod_ratio_eq_one hC
  rw [← cycleOdd_union_cycleEven C,
      Finset.prod_union (cycleOdd_disjoint_cycleEven C)] at h1
  have heven_prod : (∏ x ∈ cycleEven C, ((T x : ℝ) / (x : ℝ))) =
      1 / (2 : ℝ) ^ (cycleEvenCount C) := by
    have hterm : ∀ x ∈ cycleEven C, (T x : ℝ) / (x : ℝ) = (1 / 2 : ℝ) := by
      intro x hx
      simp only [cycleEven, Finset.mem_filter] at hx
      have hx1 : 1 ≤ x := hC.2.1 x hx.1
      rw [T_even hx.2]
      have hmul : 2 * (x / 2) = x := by omega
      have hmulR : (2 : ℝ) * ((x / 2 : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast hmul
      have hx0 : (x : ℝ) ≠ 0 := by positivity
      field_simp [hx0]
      linarith
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, cycleEvenCount, one_div_pow]
  have hodd_prod : (∏ x ∈ cycleOdd C, ((T x : ℝ) / (x : ℝ))) =
      (Real.sqrt 3) ^ (cycleOddCount C) *
        ∏ x ∈ cycleOdd C, (1 - Int.fract ((x : ℝ) * Real.sqrt 3) / ((x : ℝ) * Real.sqrt 3)) := by
    have hterm : ∀ x ∈ cycleOdd C,
        (T x : ℝ) / (x : ℝ) =
          Real.sqrt 3 * (1 - Int.fract ((x : ℝ) * Real.sqrt 3) / ((x : ℝ) * Real.sqrt 3)) := by
      intro x hx
      simp only [cycleOdd, Finset.mem_filter] at hx
      have hx1 : 1 ≤ x := hC.2.1 x hx.1
      have hadd := T_odd_add_fract hx.2
      have hx0 : (x : ℝ) ≠ 0 := by positivity
      have hs3_0 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hx0, hs3_0]
      linarith
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, cycleOddCount]
  rw [heven_prod, hodd_prod] at h1
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (cycleEvenCount C) := by positivity
  have hs3pos : (0 : ℝ) < (Real.sqrt 3) ^ (cycleOddCount C) := by positivity
  have h2ne : (2 : ℝ) ^ (cycleEvenCount C) ≠ 0 := ne_of_gt h2pos
  have hs3ne : (Real.sqrt 3) ^ (cycleOddCount C) ≠ 0 := ne_of_gt hs3pos
  rw [div_eq_iff hs3ne]
  have hmul : (Real.sqrt 3) ^ (cycleOddCount C) *
      (∏ x ∈ cycleOdd C, (1 - Int.fract ((x : ℝ) * Real.sqrt 3) / ((x : ℝ) * Real.sqrt 3))) =
      (2 : ℝ) ^ (cycleEvenCount C) := by
    have := congrArg (· * (2 : ℝ) ^ (cycleEvenCount C)) h1
    simpa [mul_assoc, one_div, inv_mul_cancel₀ h2ne] using this
  linarith

private lemma prod_lt_prod_of_pos {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hs : s.Nonempty) (hf : ∀ x ∈ s, 0 < f x) (hfg : ∀ x ∈ s, f x < g x) :
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a < g a := hfg a (Finset.mem_insert_self a t)
    by_cases ht : t.Nonempty
    · have hih := ih ht (fun x hx => hf x (Finset.mem_insert_of_mem hx))
        (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
      have hpf : 0 < ∏ x ∈ t, f x := Finset.prod_pos (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      exact mul_lt_mul'' hfga hih (le_of_lt hfa) (le_of_lt hpf)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simpa using hfga

/-- Strict two-sided power bracket for a non-trivial cycle `C`:
`(1 - 1 / (√3 * n_min))^a < 2^b / (√3)^a < 1`. -/
theorem cycle_ratio_bracket {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    (1 - 1 / (Real.sqrt 3 * (C.min' hC.1 : ℝ))) ^ (cycleOddCount C) <
      (2 : ℝ) ^ (cycleEvenCount C) / (Real.sqrt 3) ^ (cycleOddCount C) ∧
    (2 : ℝ) ^ (cycleEvenCount C) / (Real.sqrt 3) ^ (cycleOddCount C) < 1 := by
  set nmin := C.min' hC.1
  obtain ⟨hmin3, hmin_odd⟩ := cycle_min_ge_three_and_odd hC hne
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hnminR : (3 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast hmin3
  have hdenom_gt1 : 1 < Real.sqrt 3 * (nmin : ℝ) := by nlinarith
  have hlo_pos : 0 < 1 - 1 / (Real.sqrt 3 * (nmin : ℝ)) := by
    have : 1 / (Real.sqrt 3 * (nmin : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; exact hdenom_gt1
    linarith
  have hodd_nonempty : (cycleOdd C).Nonempty := by
    refine ⟨nmin, ?_⟩
    simp only [cycleOdd, Finset.mem_filter]
    exact ⟨Finset.min'_mem C hC.1, hmin_odd⟩
  rw [cycle_prod_factorization hC]
  constructor
  · have hconst : (1 - 1 / (Real.sqrt 3 * (nmin : ℝ))) ^ (cycleOddCount C) =
        ∏ _x ∈ cycleOdd C, (1 - 1 / (Real.sqrt 3 * (nmin : ℝ))) := by
      rw [Finset.prod_const, cycleOddCount]
    rw [hconst]
    refine prod_lt_prod_of_pos hodd_nonempty (fun _ _ => hlo_pos) (fun x hx => ?_)
    simp only [cycleOdd, Finset.mem_filter] at hx
    have hx_ge : (nmin : ℝ) ≤ (x : ℝ) := by exact_mod_cast Finset.min'_le C x hx.1
    have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
    have hfr_lt1 : Int.fract ((x : ℝ) * Real.sqrt 3) < 1 := Int.fract_lt_one _
    have hdiv1 : Int.fract ((x : ℝ) * Real.sqrt 3) / ((x : ℝ) * Real.sqrt 3) <
        1 / ((x : ℝ) * Real.sqrt 3) :=
      div_lt_div_of_pos_right hfr_lt1 (by positivity)
    have hdiv2 : 1 / ((x : ℝ) * Real.sqrt 3) ≤ 1 / (Real.sqrt 3 * (nmin : ℝ)) := by
      rw [mul_comm (x : ℝ) (Real.sqrt 3)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  · have hconst1 : (1 : ℝ) = ∏ _x ∈ cycleOdd C, (1 : ℝ) := by simp
    rw [hconst1]
    refine prod_lt_prod_of_pos hodd_nonempty (fun x hx => ?_) (fun x hx => ?_)
    · simp only [cycleOdd, Finset.mem_filter] at hx
      have hx_ge : (nmin : ℝ) ≤ (x : ℝ) := by exact_mod_cast Finset.min'_le C x hx.1
      have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
      have hfr_lt1 : Int.fract ((x : ℝ) * Real.sqrt 3) < 1 := Int.fract_lt_one _
      have hdiv_lt : Int.fract ((x : ℝ) * Real.sqrt 3) / ((x : ℝ) * Real.sqrt 3) < 1 := by
        rw [div_lt_one (by positivity)]
        nlinarith
      linarith
    · simp only [cycleOdd, Finset.mem_filter] at hx
      have hx1 : 1 ≤ x := hC.2.1 x hx.1
      have hfr_pos : 0 < Int.fract ((x : ℝ) * Real.sqrt 3) := fract_mul_sqrt_three_pos hx1
      have hdiv_pos : 0 < Int.fract ((x : ℝ) * Real.sqrt 3) / ((x : ℝ) * Real.sqrt 3) := by
        positivity
      linarith

/-! ## Section 3: Elementary Logarithm Bound and Proposition 5 (`prop_cycle_ineq`) -/

/-- Elementary logarithm bound: for `0 < z < 1`, `-log(1 - z) < z / (1 - z)`. -/
theorem neg_log_one_sub_lt {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    -Real.log (1 - z) < z / (1 - z) := by
  have h1z_pos : 0 < 1 - z := by linarith
  have hinv_pos : 0 < (1 - z)⁻¹ := inv_pos.mpr h1z_pos
  have hinv_ne1 : (1 - z)⁻¹ ≠ 1 := by
    intro h
    have : 1 - z = 1 := by simpa using congrArg Inv.inv h
    linarith
  have hlog : Real.log ((1 - z)⁻¹) < (1 - z)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos hinv_pos hinv_ne1
  rw [Real.log_inv] at hlog
  have halg : (1 - z)⁻¹ - 1 = z / (1 - z) := by
    field_simp [ne_of_gt h1z_pos]
    ring
  linarith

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
  intro a b nmin
  obtain ⟨hmin3, hmin_odd⟩ := cycle_min_ge_three_and_odd hC hne
  obtain ⟨ha1, hb1⟩ := cycle_odd_even_pos hC hne
  have hsum : a + b = C.card := cycleOddCount_add_cycleEvenCount C
  obtain ⟨hbr_lo, hbr_hi⟩ := cycle_ratio_bracket hC hne
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hnminR : (3 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast hmin3
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have ha_ne0 : a ≠ 0 := by omega
  -- 1. Pure integer inequality 2^(2b) < 3^a
  have hpow_nat : 2 ^ (2 * b) < 3 ^ a := by
    have hlt_pow : (2 : ℝ) ^ b < (Real.sqrt 3) ^ a := by
      rwa [div_lt_one (by positivity)] at hbr_hi
    have hsq : ((2 : ℝ) ^ b) ^ 2 < ((Real.sqrt 3) ^ a) ^ 2 :=
      pow_lt_pow_left₀ hlt_pow (by positivity) (by norm_num)
    have hlhs : ((2 : ℝ) ^ b) ^ 2 = ((2 ^ (2 * b) : ℕ) : ℝ) := by
      push_cast; rw [← pow_mul, mul_comm b 2]
    have hrhs : ((Real.sqrt 3) ^ a) ^ 2 = ((3 ^ a : ℕ) : ℝ) := by
      rw [← pow_mul, mul_comm a 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      push_cast; rfl
    rw [hlhs, hrhs] at hsq
    exact_mod_cast hsq
  -- 2. Root inequality: 0 < √3 - 2^(b/a) < 1 / n_min
  set u : ℝ := 1 - 1 / (Real.sqrt 3 * (nmin : ℝ))
  set v : ℝ := (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) / Real.sqrt 3
  have hu_pos : 0 < u := by
    unfold u
    have : 1 / (Real.sqrt 3 * (nmin : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hv_pos : 0 < v := by unfold v; positivity
  have hv_pow : v ^ a = (2 : ℝ) ^ b / (Real.sqrt 3) ^ a := by
    unfold v
    rw [div_pow]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((b : ℝ) / (a : ℝ))) a,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        div_mul_cancel₀ _ (ne_of_gt ha_pos),
        Real.rpow_natCast]
  have hu_lt_v : u < v := by
    have hpow_lt : u ^ a < v ^ a := by rw [hv_pow]; exact hbr_lo
    exact lt_of_pow_lt_pow_left₀ a (le_of_lt hv_pos) hpow_lt
  have hv_lt_1 : v < 1 := by
    have hpow_lt : v ^ a < (1 : ℝ) ^ a := by rw [hv_pow, one_pow]; exact hbr_hi
    exact lt_of_pow_lt_pow_left₀ a (by norm_num) hpow_lt
  have hroot_lo : 0 < Real.sqrt 3 - (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) := by
    have : (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) < Real.sqrt 3 := by
      unfold v at hv_lt_1
      rwa [div_lt_one hs3_pos] at hv_lt_1
    linarith
  have hroot_hi : Real.sqrt 3 - (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) < 1 / (nmin : ℝ) := by
    have hmul := (mul_lt_mul_iff_of_pos_right hs3_pos).mpr hu_lt_v
    have hv_mul : v * Real.sqrt 3 = (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) := by
      unfold v; exact div_mul_cancel₀ _ (ne_of_gt hs3_pos)
    have hu_mul : u * Real.sqrt 3 = Real.sqrt 3 - 1 / (nmin : ℝ) := by
      unfold u
      field_simp [ne_of_gt hs3_pos, show (nmin : ℝ) ≠ 0 by positivity]
    rw [hv_mul, hu_mul] at hmul
    linarith
  -- 3. Log inequality: 0 < a * log(√3) - b * log 2 < a / (√3 * n_min - 1)
  have hratio_pos : 0 < (2 : ℝ) ^ b / (Real.sqrt 3) ^ a := by positivity
  have hlog_ratio : Real.log ((2 : ℝ) ^ b / (Real.sqrt 3) ^ a) =
      (b : ℝ) * Real.log 2 - (a : ℝ) * Real.log (Real.sqrt 3) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hlog_pos : 0 < (a : ℝ) * Real.log (Real.sqrt 3) - (b : ℝ) * Real.log 2 := by
    have hlt := Real.log_lt_log hratio_pos hbr_hi
    rw [hlog_ratio, Real.log_one] at hlt
    linarith
  have hlog_hi : (a : ℝ) * Real.log (Real.sqrt 3) - (b : ℝ) * Real.log 2 <
      (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
    have hlt := Real.log_lt_log (pow_pos hu_pos a) hbr_lo
    rw [Real.log_pow, hlog_ratio] at hlt
    have hz0 : 0 < 1 / (Real.sqrt 3 * (nmin : ℝ)) := by positivity
    have hz1 : 1 / (Real.sqrt 3 * (nmin : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have hneg := neg_log_one_sub_lt hz0 hz1
    have hsimp : (1 / (Real.sqrt 3 * (nmin : ℝ))) / (1 - 1 / (Real.sqrt 3 * (nmin : ℝ))) =
        1 / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
      have hd1 : Real.sqrt 3 * (nmin : ℝ) ≠ 0 := by positivity
      have hd2 : Real.sqrt 3 * (nmin : ℝ) - 1 ≠ 0 := by nlinarith
      field_simp [hd1, hd2]
    rw [hsimp] at hneg
    have hmul : (a : ℝ) * (-Real.log u) < (a : ℝ) * (1 / (Real.sqrt 3 * (nmin : ℝ) - 1)) :=
      mul_lt_mul_of_pos_left hneg ha_pos
    have hdiv : (a : ℝ) * (1 / (Real.sqrt 3 * (nmin : ℝ) - 1)) =
        (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := by ring
    linarith
  exact ⟨hmin3, hmin_odd, ha1, hb1, hsum, hpow_nat, hroot_lo, hroot_hi, hlog_pos, hlog_hi⟩

/-- Convenient `log 3` form of Proposition 5:
`0 < a * ln 3 - 2 * b * ln 2 < 2 * a / (√3 * n_min - 1)`. -/
theorem prop_cycle_ineq_log3 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1}) :
    let a := cycleOddCount C
    let b := cycleEvenCount C
    let nmin := C.min' hC.1
    0 < (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 ∧
    (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 <
      2 * (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
  intro a b nmin
  have h := prop_cycle_ineq hC hne
  have hlogs3 : Real.log (Real.sqrt 3) = Real.log 3 / 2 := Real.log_sqrt (by norm_num)
  have hpos := h.2.2.2.2.2.2.2.2.1
  have hhi := h.2.2.2.2.2.2.2.2.2
  rw [hlogs3] at hpos hhi
  constructor
  · linarith
  · have hmul2 : 2 * ((a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1)) =
        2 * (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := by ring
    linarith

end FloorRoot3Map
