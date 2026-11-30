/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.DoubleOdd
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic

/-!
# Theorem 2: No Non-Trivial All-Odd Orbit and Ternary Run Bound (`thm_no_all_odd`)

Formalizes Theorem 2 of *Structural Bounds and Evidence for the Floor-√3 Halving Map*:
if `n₀ > 1` is odd and the iterates `n₀, n₁, …, n_{2k}` under `T` are all odd (`k ≥ 1`), then
with `a = n₀ - 1 ≥ 2`:
1. `T^[2 * j] n₀ = 3 ^ j * a + 1` for every `0 ≤ j ≤ k`;
2. `u_j := Int.fract ((3 ^ j * a : ℝ) * √3) ∈ (0, 2 - √3) ∪ (2 - 2/√3, 1)` for `0 ≤ j < k`;
3. the base-3 digits `(d₁, …, d_k)` of `{a√3}` avoid `1`, forbid `(2, 0)` and `(0, 2, 2)`, and
   for `k ≥ 2` satisfy either `d₁ = … = d_{k-1} = 0` or `d₁ = … = d_{k-1} = 2`;
4. `3 ^ (k - 1) < 4 * a` and `k < logb 3 (1 / ‖a√3‖) + 1 < logb 3 (4 * a) + 1`.
Consequently, no orbit of `T` other than the fixed orbit `1 → 1 → …` remains odd forever.
-/

@[expose] public section

namespace FloorRoot3Map

/-! ## Section 1: Exact Rational Bounds on the Continuation Window `W` -/

private theorem two_sub_sqrt3_lt_one_third : 2 - Real.sqrt 3 < 1 / 3 := by
  have h : (5 / 3 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private theorem seven_ninths_lt_two_sub_two_div_sqrt3 :
    7 / 9 < 2 - 2 / Real.sqrt 3 := by
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have h : (18 / 11 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hdiv : 2 / Real.sqrt 3 < 11 / 9 := by
    rw [div_lt_iff₀ hs3]; linarith
  linarith

private theorem two_sub_sqrt3_lt_eight_27ths : 2 - Real.sqrt 3 < 8 / 27 := by
  have h : (46 / 27 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private theorem sqrt3_sub_one_gt_inv_sqrt3 : 1 / Real.sqrt 3 < Real.sqrt 3 - 1 := by
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hlt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [div_lt_iff₀ hs3]
  nlinarith

/-! ## Section 2: Geometric Odd-Run Recurrence (Part 1) and Fractional Window (Part 2) -/

/-- **Theorem 2, Part 1:** along an odd stretch `n₀, …, n_{2k}`, the even-indexed iterates
grow geometrically as `T^[2 * j] n₀ = 3 ^ j * (n₀ - 1) + 1`. -/
theorem oddRun_even_index_eq {n₀ k : ℕ} (hn0_gt : 1 < n₀)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    ∀ j ≤ k, T^[2 * j] n₀ = 3 ^ j * (n₀ - 1) + 1 := by
  intro j hj
  induction j with
  | zero => simp; omega
  | succ j ih =>
    have hj_le : j ≤ k := by omega
    have hprev := ih hj_le
    have h0 : (T^[2 * j] n₀) % 2 = 1 := hall (2 * j) (by omega)
    have h1 : (T (T^[2 * j] n₀)) % 2 = 1 := by
      simpa [Function.iterate_succ_apply'] using hall (2 * j + 1) (by omega)
    have h2 : (T (T (T^[2 * j] n₀))) % 2 = 1 := by
      have heq : T^[2 * j + 2] n₀ = T (T (T^[2 * j] n₀)) := by
        simp [Function.iterate_succ_apply']
      simpa [heq] using hall (2 * j + 2) (by omega)
    have hstep := (T_T_eq_three_mul_sub_two_of_odd h0 h1 h2).1
    have hiter : T^[2 * (j + 1)] n₀ = T (T (T^[2 * j] n₀)) := by
      have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [this, Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h3 : 3 * (3 ^ j * (n₀ - 1)) = 3 ^ (j + 1) * (n₀ - 1) := by rw [pow_succ']; ring
    rw [hiter, hstep, hprev]
    omega

/-- **Theorem 2, Part 2:** for every `0 ≤ j < k`, the fractional part
`u_j = {3^j * (n₀ - 1) * √3}` lies in `(0, 2 - √3) ∪ (2 - 2/√3, 1)`. -/
theorem oddRun_fract_window {n₀ k : ℕ} (hn0_gt : 1 < n₀)
    (hall : ∀ i ≤ 2 * k, (T^[i] n₀) % 2 = 1) :
    ∀ j < k,
      Int.fract ((3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3) < 2 - Real.sqrt 3 ∨
      2 - 2 / Real.sqrt 3 < Int.fract ((3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3) := by
  intro j hj
  have h0 : (T^[2 * j] n₀) % 2 = 1 := hall (2 * j) (by omega)
  have h1 : (T (T^[2 * j] n₀)) % 2 = 1 := by
    simpa [Function.iterate_succ_apply'] using hall (2 * j + 1) (by omega)
  have h2 : (T (T (T^[2 * j] n₀))) % 2 = 1 := by
    have heq : T^[2 * j + 2] n₀ = T (T (T^[2 * j] n₀)) := by
      simp [Function.iterate_succ_apply']
    simpa [heq] using hall (2 * j + 2) (by omega)
  have ht_gt : 1 / Real.sqrt 3 < Int.fract ((T^[2 * j] n₀ : ℝ) * Real.sqrt 3) :=
    (T_T_eq_three_mul_sub_two_of_odd h0 h1 h2).2
  have heq_idx : T^[2 * j] n₀ = 3 ^ j * (n₀ - 1) + 1 :=
    oddRun_even_index_eq hn0_gt hall j (by omega)
  rw [heq_idx] at ht_gt
  set u := Int.fract ((3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3)
  set α := Real.sqrt 3 - 1
  have hu0 : 0 ≤ u := Int.fract_nonneg _
  have hu1 : u < 1 := Int.fract_lt_one _
  have hα0 : 0 < α := by
    have : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hα1 : α < 1 := by
    have : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hfract_shift : Int.fract (((3 ^ j * (n₀ - 1) + 1 : ℕ) : ℝ) * Real.sqrt 3) =
      Int.fract (u + α) := by
    have hsplit : (((3 ^ j * (n₀ - 1) + 1 : ℕ) : ℝ) * Real.sqrt 3) =
        (u + α) + ((⌊(3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3⌋ + 1 : ℤ) : ℝ) := by
      have hu_def : u = (3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3 -
          (⌊(3 : ℝ) ^ j * ((n₀ - 1 : ℕ) : ℝ) * Real.sqrt 3⌋ : ℝ) := rfl
      push_cast
      linarith
    rw [hsplit, Int.fract_add_intCast]
  rw [hfract_shift] at ht_gt
  by_cases hlt : u < 2 - Real.sqrt 3
  · exact Or.inl hlt
  · right
    have hne : u ≠ 2 - Real.sqrt 3 := by
      intro heq
      have hsum1 : u + α = 1 := by linarith
      rw [hsum1, Int.fract_one] at ht_gt
      have hpos : 0 < 1 / Real.sqrt 3 := by positivity
      linarith
    have hgt : 2 - Real.sqrt 3 < u := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hua_gt1 : 1 < u + α := by linarith
    have hua_lt2 : u + α < 2 := by linarith
    have hfr : Int.fract (u + α) = u + α - 1 := by
      have hfl : ⌊u + α⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [Int.fract, hfl]; norm_num
    rw [hfr] at ht_gt
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have halg : Real.sqrt 3 - 1 / Real.sqrt 3 = 2 / Real.sqrt 3 := by
      field_simp [hs3]; linarith
    linarith

/-! ## Section 3: Forbidden Ternary Patterns and Uniform Prefix (Part 3) -/

private lemma ternary_forbidden_one {x : ℝ} {j : ℕ}
    (hw : Int.fract ((3 : ℝ) ^ j * x) < 2 - Real.sqrt 3 ∨
          2 - 2 / Real.sqrt 3 < Int.fract ((3 : ℝ) ^ j * x)) :
    ternaryDigit0 x j ≠ 1 := by
  intro h1
  have hexp := fract_three_pow_eq_sum_add x j 1
  simp only [Finset.sum_range_one, add_zero, pow_one, h1, Nat.cast_one] at hexp
  have hr0 : 0 ≤ Int.fract ((3 : ℝ) ^ (j + 1) * x) := Int.fract_nonneg _
  have hr1 : Int.fract ((3 : ℝ) ^ (j + 1) * x) < 1 := Int.fract_lt_one _
  have hlo : (1 / 3 : ℝ) ≤ Int.fract ((3 : ℝ) ^ j * x) := by linarith
  have hhi : Int.fract ((3 : ℝ) ^ j * x) < 2 / 3 := by linarith
  rcases hw with hL | hR
  · linarith [two_sub_sqrt3_lt_one_third]
  · linarith [seven_ninths_lt_two_sub_two_div_sqrt3]

private lemma ternary_forbidden_two_zero {x : ℝ} {j : ℕ}
    (hw : Int.fract ((3 : ℝ) ^ j * x) < 2 - Real.sqrt 3 ∨
          2 - 2 / Real.sqrt 3 < Int.fract ((3 : ℝ) ^ j * x)) :
    ¬ (ternaryDigit0 x j = 2 ∧ ternaryDigit0 x (j + 1) = 0) := by
  rintro ⟨h0, h1⟩
  have hexp := fract_three_pow_eq_sum_add x j 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hexp
  simp only [add_zero, h0, h1, Nat.cast_ofNat, Nat.cast_zero, zero_div, add_zero] at hexp
  have hr0 : 0 ≤ Int.fract ((3 : ℝ) ^ (j + 2) * x) := Int.fract_nonneg _
  have hr1 : Int.fract ((3 : ℝ) ^ (j + 2) * x) < 1 := Int.fract_lt_one _
  have hlo : (2 / 3 : ℝ) ≤ Int.fract ((3 : ℝ) ^ j * x) := by norm_num at hexp; linarith
  have hhi : Int.fract ((3 : ℝ) ^ j * x) < 7 / 9 := by norm_num at hexp; linarith
  rcases hw with hL | hR
  · linarith [two_sub_sqrt3_lt_one_third]
  · linarith [seven_ninths_lt_two_sub_two_div_sqrt3]

private lemma ternary_forbidden_zero_two_two {x : ℝ} {j : ℕ}
    (hw : Int.fract ((3 : ℝ) ^ j * x) < 2 - Real.sqrt 3 ∨
          2 - 2 / Real.sqrt 3 < Int.fract ((3 : ℝ) ^ j * x)) :
    ¬ (ternaryDigit0 x j = 0 ∧ ternaryDigit0 x (j + 1) = 2 ∧ ternaryDigit0 x (j + 2) = 2) := by
  rintro ⟨h0, h1, h2⟩
  have hexp := fract_three_pow_eq_sum_add x j 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hexp
  simp only [add_zero, h0, h1, h2, Nat.cast_zero, Nat.cast_ofNat, zero_div, zero_add] at hexp
  have hr0 : 0 ≤ Int.fract ((3 : ℝ) ^ (j + 3) * x) := Int.fract_nonneg _
  have hr1 : Int.fract ((3 : ℝ) ^ (j + 3) * x) < 1 := Int.fract_lt_one _
  have hlo : (8 / 27 : ℝ) ≤ Int.fract ((3 : ℝ) ^ j * x) := by norm_num at hexp; linarith
  have hhi : Int.fract ((3 : ℝ) ^ j * x) < 1 / 3 := by norm_num at hexp; linarith
  rcases hw with hL | hR
  · linarith [two_sub_sqrt3_lt_eight_27ths]
  · linarith [seven_ninths_lt_two_sub_two_div_sqrt3]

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
  intro x
  have hwin : ∀ j < k, Int.fract ((3 : ℝ) ^ j * x) < 2 - Real.sqrt 3 ∨
      2 - 2 / Real.sqrt 3 < Int.fract ((3 : ℝ) ^ j * x) := by
    intro j hj
    simpa [x, mul_assoc] using oddRun_fract_window hn0_gt hall j hj
  have hne1 : ∀ j < k, ternaryDigit0 x j ≠ 1 := fun j hj => ternary_forbidden_one (hwin j hj)
  have h0or2 : ∀ j < k, ternaryDigit0 x j = 0 ∨ ternaryDigit0 x j = 2 := by
    intro j hj
    have hlt := ternaryDigit0_lt_three x j
    have h1 := hne1 j hj
    omega
  have hno20 : ∀ j < k, ¬ (ternaryDigit0 x j = 2 ∧ ternaryDigit0 x (j + 1) = 0) :=
    fun j hj => ternary_forbidden_two_zero (hwin j hj)
  have hno022 : ∀ j < k,
      ¬ (ternaryDigit0 x j = 0 ∧ ternaryDigit0 x (j + 1) = 2 ∧ ternaryDigit0 x (j + 2) = 2) :=
    fun j hj => ternary_forbidden_zero_two_two (hwin j hj)
  -- Helper: once digit 2 appears at index p < k, every later index q < k is also 2.
  have htwo_tail : ∀ p < k, ternaryDigit0 x p = 2 → ∀ q, p ≤ q → q < k → ternaryDigit0 x q = 2 := by
    intro p hp hdp q hpq hqk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    induction d with
    | zero => simpa using hdp
    | succ d ih =>
      have hprev : ternaryDigit0 x (p + d) = 2 := ih (by omega) (by omega)
      rcases h0or2 (p + d + 1) hqk with h0 | h2
      · exfalso; exact hno20 (p + d) (by omega) ⟨hprev, h0⟩
      · exact h2
  constructor
  · intro m hm1 hmk
    unfold ternaryDigit
    exact hne1 (m - 1) (by omega)
  · intro hk2
    rcases h0or2 0 (by omega) with hd0 | hd2
    · left
      intro m hm1 hmk
      unfold ternaryDigit
      set j := m - 1
      have hj_lt : j < k - 1 := by omega
      -- Strong induction on j: if any j < k - 1 has digit 2, the least such j ≥ 1 gives (0, 2, 2).
      suffices hzero : ∀ t < k - 1, ternaryDigit0 x t = 0 from hzero j hj_lt
      intro t
      induction t with
      | zero => intro _; exact hd0
      | succ t ih =>
        intro ht
        have hprev : ternaryDigit0 x t = 0 := ih (by omega)
        rcases h0or2 (t + 1) (by omega) with h0 | h2
        · exact h0
        · exfalso
          have hnext : ternaryDigit0 x (t + 2) = 2 :=
            htwo_tail (t + 1) (by omega) h2 (t + 2) (by omega) (by omega)
          exact hno022 t (by omega) ⟨hprev, h2, hnext⟩
    · right
      intro m hm1 hmk
      unfold ternaryDigit
      exact htwo_tail 0 (by omega) hd2 (m - 1) (by omega) (by omega)

/-! ## Section 4: Quantitative Bound `3^(k-1) < 4a` and Log Bound (Part 4) -/

private lemma sum_two_div_three_pow (N : ℕ) :
    (∑ j ∈ Finset.range N, (2 : ℝ) / (3 : ℝ) ^ (j + 1)) = 1 - 1 / (3 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    ring

/-- Diophantine lower bound: for every integer `a ≥ 2`, `1 / (4 * a) < ‖a√3‖`. -/
theorem inv_four_mul_lt_distToInt_sqrt_three {a : ℕ} (ha : 2 ≤ a) :
    1 / (4 * (a : ℝ)) < distToInt ((a : ℝ) * Real.sqrt 3) := by
  obtain ⟨m, hm_eq, hm_le⟩ := exists_nearest_int ((a : ℝ) * Real.sqrt 3)
  rw [hm_eq]
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_lt : Real.sqrt 3 < 7 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  -- 3 * a^2 - m^2 is a nonzero integer
  have hne0 : (3 : ℤ) * (a : ℤ) ^ 2 - m ^ 2 ≠ 0 := by
    intro hzero
    have hsq : ((a : ℝ) * Real.sqrt 3) ^ 2 = (m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have : (3 : ℝ) * (a : ℝ) ^ 2 - (m : ℝ) ^ 2 = 0 := by exact_mod_cast hzero
      linarith
    have hor : (a : ℝ) * Real.sqrt 3 = (m : ℝ) ∨ (a : ℝ) * Real.sqrt 3 = -(m : ℝ) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    rcases hor with hpos | hneg
    · exact not_int_mul_sqrt_three (m := (a : ℤ)) (by omega) m (by exact_mod_cast hpos)
    · exact not_int_mul_sqrt_three (m := (a : ℤ)) (by omega) (-m) (by push_cast; exact hneg)
  have habs_ge1 : (1 : ℝ) ≤ |(3 : ℝ) * (a : ℝ) ^ 2 - (m : ℝ) ^ 2| := by
    have hz : (1 : ℤ) ≤ |(3 : ℤ) * (a : ℤ) ^ 2 - m ^ 2| := Int.one_le_abs hne0
    exact_mod_cast hz
  have hfactor : (3 : ℝ) * (a : ℝ) ^ 2 - (m : ℝ) ^ 2 =
      ((a : ℝ) * Real.sqrt 3 - (m : ℝ)) * ((a : ℝ) * Real.sqrt 3 + (m : ℝ)) := by
    nlinarith
  rw [hfactor, abs_mul] at habs_ge1
  have hle_half : |(a : ℝ) * Real.sqrt 3 - (m : ℝ)| ≤ 1 / 2 := by
    rw [← hm_eq]; exact distToInt_le_half _
  have hm_nonneg : 0 ≤ (m : ℝ) := by
    have hsub : (a : ℝ) * Real.sqrt 3 - (m : ℝ) ≤ 1 / 2 := (abs_le.mp hle_half).2
    nlinarith
  have hsum_pos : 0 < (a : ℝ) * Real.sqrt 3 + (m : ℝ) := by nlinarith
  have hsum_lt : (a : ℝ) * Real.sqrt 3 + (m : ℝ) < 4 * (a : ℝ) := by nlinarith
  rw [abs_of_pos hsum_pos] at habs_ge1
  rw [div_lt_iff₀ (by positivity)]
  have habs_pos : 0 < |(a : ℝ) * Real.sqrt 3 - (m : ℝ)| := by
    rcases (abs_pos.mpr (by
      intro h0
      exact not_int_mul_sqrt_three (m := (a : ℤ)) (by omega) m (by exact_mod_cast sub_eq_zero.mp h0))) with h
    exact h
  nlinarith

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
  intro a
  have ha2 : 2 ≤ a := by
    have hodd0 : n₀ % 2 = 1 := by simpa using hall 0 (by omega)
    omega
  set x := (a : ℝ) * Real.sqrt 3
  have hdist_lt : distToInt x < 1 / (3 : ℝ) ^ (k - 1) := by
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.sub_self, pow_zero, div_one]
      linarith [distToInt_le_half x]
    · have hk2 : 2 ≤ k := by omega
      have hdig := (oddRun_ternary_digits hn0_gt hall).2 hk2
      have hexp := fract_eq_sum_ternaryDigits_add x (k - 1)
      rcases hdig with hall0 | hall2
      · have hsum0 : (∑ j ∈ Finset.range (k - 1),
            (ternaryDigit0 x j : ℝ) / (3 : ℝ) ^ (j + 1)) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hj_lt : j < k - 1 := Finset.mem_range.mp hj
          have hd0 : ternaryDigit0 x j = 0 := by
            have := hall0 (j + 1) (by omega) (by omega)
            simpa [ternaryDigit] using this
          simp [hd0]
        rw [hsum0, zero_add] at hexp
        have hfr_lt : Int.fract x < 1 / (3 : ℝ) ^ (k - 1) := by
          rw [hexp]
          have h1 := Int.fract_lt_one ((3 : ℝ) ^ (k - 1) * x)
          have h3pos : (0 : ℝ) < (3 : ℝ) ^ (k - 1) := by positivity
          exact div_lt_div_of_pos_right h1 h3pos
        exact lt_of_le_of_lt (min_le_left _ _) hfr_lt
      · have hsum2 : (∑ j ∈ Finset.range (k - 1),
            (ternaryDigit0 x j : ℝ) / (3 : ℝ) ^ (j + 1)) = 1 - 1 / (3 : ℝ) ^ (k - 1) := by
          rw [← sum_two_div_three_pow (k - 1)]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hj_lt : j < k - 1 := Finset.mem_range.mp hj
          have hd2 : ternaryDigit0 x j = 2 := by
            have := hall2 (j + 1) (by omega) (by omega)
            simpa [ternaryDigit] using this
          simp [hd2]
        rw [hsum2] at hexp
        have hrem_pos : 0 < Int.fract ((3 : ℝ) ^ (k - 1) * x) := by
          have hcast : (3 : ℝ) ^ (k - 1) * x = ((3 ^ (k - 1) * a : ℕ) : ℝ) * Real.sqrt 3 := by
            simp only [x]; push_cast; ring
          rw [hcast]
          exact fract_mul_sqrt_three_pos (by have : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by omega); nlinarith)
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (k - 1) := by positivity
        have hfr_gt : 1 - 1 / (3 : ℝ) ^ (k - 1) < Int.fract x := by
          rw [hexp]
          have : 0 < Int.fract ((3 : ℝ) ^ (k - 1) * x) / (3 : ℝ) ^ (k - 1) :=
            div_pos hrem_pos h3pos
          linarith
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hdist_gt : 1 / (4 * (a : ℝ)) < distToInt x :=
    inv_four_mul_lt_distToInt_sqrt_three ha2
  have hdist_pos : 0 < distToInt x := lt_trans (by positivity) hdist_gt
  have hpow_lt_R : ((3 ^ (k - 1) : ℕ) : ℝ) < ((4 * a : ℕ) : ℝ) := by
    have htrans : 1 / (4 * (a : ℝ)) < 1 / (3 : ℝ) ^ (k - 1) := lt_trans hdist_gt hdist_lt
    have h4a_pos : (0 : ℝ) < 4 * (a : ℝ) := by positivity
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ (k - 1) := by positivity
    have h1 := (one_div_lt_one_div h4a_pos h3k_pos).mp htrans
    push_cast
    exact h1
  have hpow_lt : 3 ^ (k - 1) < 4 * a := by exact_mod_cast hpow_lt_R
  have hinv_gt : (3 : ℝ) ^ (k - 1) < 1 / distToInt x := by
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ (k - 1) := by positivity
    rw [lt_div_iff₀ hdist_pos]
    have := (lt_div_iff₀ h3k_pos).mp hdist_lt
    linarith
  have hlog1 : (k : ℝ) < Real.logb 3 (1 / distToInt x) + 1 := by
    have hsub : ((k - 1 : ℕ) : ℝ) < Real.logb 3 (1 / distToInt x) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
      simpa [Real.rpow_natCast] using hinv_gt
    have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]; norm_num
    linarith
  have hlog2 : Real.logb 3 (1 / distToInt x) + 1 < Real.logb 3 (4 * (a : ℝ)) + 1 := by
    have hinv_lt : 1 / distToInt x < 4 * (a : ℝ) := by
      rw [div_lt_iff₀ hdist_pos]
      have h4a_pos : (0 : ℝ) < 4 * (a : ℝ) := by positivity
      have := (div_lt_iff₀ h4a_pos).mp hdist_gt
      linarith
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 3) (by positivity) hinv_lt
    linarith
  exact ⟨hdist_lt, hpow_lt, hlog1, hlog2⟩

/-- **Theorem 2 (qualitative form):** no orbit starting at an integer `n > 1` stays odd
forever. -/
theorem thm_no_all_odd_of_gt_one {n : ℕ} (hn : 1 < n) :
    ¬ (∀ t : ℕ, (T^[t] n) % 2 = 1) := by
  intro hall
  set k := 4 * (n - 1) + 1
  have hbound := (oddRun_bound hn (k := k) (by omega) (fun i _ => hall i)).2.1
  have hge : k - 1 ≤ 3 ^ (k - 1) := by
    have hpow : ∀ m : ℕ, m ≤ 3 ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
        rw [pow_succ]; omega
    exact hpow (k - 1)
  omega

/-- **Theorem 2 (`thm_no_all_odd`, full qualitative statement):** no orbit of `T` other than
one that eventually hits `1` (the fixed orbit `1 → 1 → …`) stays odd for all sufficiently
large steps. -/
theorem thm_no_all_odd {n : ℕ} (hn : 1 ≤ n)
    (hevent : ∃ N : ℕ, ∀ t ≥ N, (T^[t] n) % 2 = 1) :
    ∃ r : ℕ, T^[r] n = 1 := by
  rcases hevent with ⟨N, hN⟩
  have hpos : 1 ≤ T^[N] n := T_iterate_pos hn N
  by_cases h1 : T^[N] n = 1
  · exact ⟨N, h1⟩
  · exfalso
    have hgt : 1 < T^[N] n := by omega
    refine thm_no_all_odd_of_gt_one hgt (fun t => ?_)
    have heq : T^[t] (T^[N] n) = T^[t + N] n := (Function.iterate_add_apply T t N n).symm
    rw [heq]
    exact hN (t + N) (by omega)

end FloorRoot3Map
