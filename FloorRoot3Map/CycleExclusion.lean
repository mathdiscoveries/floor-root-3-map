/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.CycleIneq
public import FloorRoot3Map.DescentSweep
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Tactic

/-!
# Unconditional `L < 1,192` (`L ≤ 400`) and Conditional `L ≥ 398,655` Cycle Exclusions

Combines Proposition 5 (`prop_cycle_ineq`), certified 16-digit pure-kernel rational brackets
on `Real.log 2` and `Real.log 3` (via the `2 * artanh(r)` Taylor remainder monotonicity proof
at `r = 1/3` and `r = 1/5`), a 2×2 unimodular Farey separation lemma, and the pure-kernel
descent sweep (`n ≤ 29,697`) to prove:

1. **Unconditional cycle exclusion (Proposition 6, Part 3 — strengthened to `L < 1,192`):**
   - Any non-trivial cycle of `T` with length `L = C.card < 1,192` satisfies `C.min' ≤ 29,309`
     (via the convergent pair `42/53 < log₂(√3) < 485/612`, determinant `1`, mediant `527/665`
     of length `1,192`).
   - Combined with `reaches_one_le_29309`, `{1}` is unconditionally the unique cycle of `T` of
     total length `L < 1,192` — and in particular of length `L ≤ 400`.
2. **Conditional cycle length lower bound (Proposition 6, Part 4 — strengthened to `n_min ≥ 5.07 × 10^9`):**
   - Any non-trivial cycle of `T` with length `L = C.card < 398,655` satisfies
     `C.min' < 5,070,000,000 < 12,000,000,000` (via the convergent pair
     `25,254/31,867 < log₂(√3) < 150,997/190,537`, determinant `1`, mediant `176,251/222,404`
     of length `398,655`).
   - Consequently, if every member of a non-trivial cycle exceeds `1.2 × 10^10`, then
     `C.card ≥ 398,655` (for ALL `a, b`, without any upper cap on `b`).
   - Sharpness witness: `(a, b) = (222,404, 176,251)` satisfies Proposition 5's log inequality
     at `n_min = 1.2 × 10^10`.
-/

@[expose] public section

namespace FloorRoot3Map

/-! ## Section 1: Pure-Kernel Rational Brackets for `Real.log 2` and `Real.log 3` -/

/-- Partial sum `∑_{k=0}^{N-1} t^(2k+1) / (2k+1)` of `artanh(t)` over `ℝ`. -/
noncomputable def artanhSum (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)

/-- Exact rational partial sum of `artanh(r)` for fast evaluation. -/
def artanhRatSum (r : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => artanhRatSum r n + r ^ (2 * n + 1) / (2 * n + 1 : ℚ)

private lemma artanhRatSum_cast (r : ℚ) (N : ℕ) :
    (artanhRatSum r N : ℝ) = artanhSum N (r : ℝ) := by
  induction N with
  | zero => simp [artanhRatSum, artanhSum]
  | succ n ih =>
    rw [artanhRatSum, artanhSum, Finset.sum_range_succ, ← artanhSum, ← ih]
    push_cast
    ring

private lemma geom_even_sum (N : ℕ) (t : ℝ) :
    (1 - t ^ 2) * (∑ k ∈ Finset.range N, t ^ (2 * k)) = 1 - t ^ (2 * N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : t ^ (2 * (n + 1)) = t ^ 2 * t ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    ring

private lemma hasDerivAt_artanhSum (N : ℕ) (t : ℝ) :
    HasDerivAt (fun x => 2 * artanhSum N x) (2 * ∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
  have hsum : HasDerivAt (fun x => ∑ k ∈ Finset.range N, x ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (∑ k ∈ Finset.range N, t ^ (2 * k)) t := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * k + 1) t
    have hdiv := hpow.div_const (2 * k + 1 : ℝ)
    have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    convert hdiv using 1
    push_cast
    field_simp [hne]
  simpa [artanhSum] using hsum.const_mul 2

private lemma hasDerivAt_log_ratio {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
  have hlog1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using h1.log (by linarith)
  have hlog2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t := by
    simpa using h2.log (by linarith)
  convert hlog1.sub hlog2 using 1
  have hne1 : 1 + t ≠ 0 := by linarith
  have hne2 : 1 - t ≠ 0 := by linarith
  have hne3 : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [hne1, hne2, hne3]
  ring

/-- Two-sided `artanh` Taylor bracket for `log((1 + r) / (1 - r))` (`0 < r < 1`, any `N : ℕ`). -/
theorem log_one_add_div_one_sub_bounds (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * artanhSum N r ≤ Real.log ((1 + r) / (1 - r)) ∧
    Real.log ((1 + r) / (1 - r)) ≤
      2 * artanhSum N r + 2 * r ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) := by
  have hlog_eq : Real.log ((1 + r) / (1 - r)) = Real.log (1 + r) - Real.log (1 - r) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog_eq]
  have hS0 : artanhSum N 0 = 0 := by
    unfold artanhSum
    refine Finset.sum_eq_zero (fun k _ => ?_)
    simp [zero_pow (Nat.succ_ne_zero (2 * k))]
  constructor
  · -- Lower bound via monotonicity of g_lo(x) = log(1+x) - log(1-x) - 2*artanhSum N x on [0, r]
    let g_lo : ℝ → ℝ := fun x => (Real.log (1 + x) - Real.log (1 - x)) - 2 * artanhSum N x
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) r,
        HasDerivAt g_lo (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
      intro t ht
      have h1 := hasDerivAt_log_ratio ht.1 (lt_of_le_of_lt ht.2 hr1)
      have h2 := hasDerivAt_artanhSum N t
      convert h1.sub h2 using 1
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hr1]
      have hgeom := geom_even_sum N t
      field_simp [hne]
      linarith
    have hcont : ContinuousOn g_lo (Set.Icc 0 r) := fun t ht =>
      (hg_deriv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g_lo (interior (Set.Icc 0 r)) := fun t ht =>
      (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn g_lo (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hcont hdiff (fun t ht => ?_)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) r := interior_subset ht
      rw [(hg_deriv t ht_mem).deriv]
      have ht0 : 0 ≤ t := ht_mem.1
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2, hr1]
      positivity
    have hle := hmono ⟨le_refl 0, le_of_lt hr0⟩ ⟨le_of_lt hr0, le_refl r⟩ (le_of_lt hr0)
    have hg0 : g_lo 0 = 0 := by simp [g_lo, hS0]
    dsimp only [g_lo] at hle hg0
    linarith
  · -- Upper bound via monotonicity of g_hi(x) on [0, r]
    let g_hi : ℝ → ℝ := fun x =>
      2 * artanhSum N x + 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)) -
        (Real.log (1 + x) - Real.log (1 - x))
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) r,
        HasDerivAt g_hi (2 * t ^ (2 * N) * (1 / (1 - r ^ 2) - 1 / (1 - t ^ 2))) t := by
      intro t ht
      have h1 := hasDerivAt_artanhSum N t
      have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * N + 1))
          (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) t := by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * N + 1) t
      have hrem : HasDerivAt
          (fun x : ℝ => 2 * x ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - r ^ 2)))
          (2 * t ^ (2 * N) / (1 - r ^ 2)) t := by
        have h' := (hpow.const_mul 2).div_const ((2 * N + 1 : ℝ) * (1 - r ^ 2))
        convert h' using 1
        have h2N1 : (2 * N + 1 : ℝ) ≠ 0 := by positivity
        have hrne : 1 - r ^ 2 ≠ 0 := ne_of_gt h1r2_pos
        push_cast
        field_simp [h2N1, hrne]
      have hlog := hasDerivAt_log_ratio ht.1 (lt_of_le_of_lt ht.2 hr1)
      convert (h1.add hrem).sub hlog using 1
      have hne_t : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hr1]
      have hne_r : 1 - r ^ 2 ≠ 0 := ne_of_gt h1r2_pos
      have hgeom := geom_even_sum N t
      field_simp [hne_t, hne_r]
      nlinarith
    have hcont : ContinuousOn g_hi (Set.Icc 0 r) := fun t ht =>
      (hg_deriv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g_hi (interior (Set.Icc 0 r)) := fun t ht =>
      (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn g_hi (Set.Icc 0 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hcont hdiff (fun t ht => ?_)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) r := interior_subset ht
      rw [(hg_deriv t ht_mem).deriv]
      have ht0 : 0 ≤ t := ht_mem.1
      have hden_t : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2, hr1]
      have hle_den : 1 - r ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht_mem.1, ht_mem.2]
      have hdiff_nonneg : 0 ≤ 1 / (1 - r ^ 2) - 1 / (1 - t ^ 2) := by
        have := one_div_le_one_div_of_le h1r2_pos hle_den
        linarith
      exact mul_nonneg (by positivity) hdiff_nonneg
    have hle := hmono ⟨le_refl 0, le_of_lt hr0⟩ ⟨le_of_lt hr0, le_refl r⟩ (le_of_lt hr0)
    have hg0 : g_hi 0 = 0 := by
      simp [g_hi, hS0, zero_pow (Nat.succ_ne_zero (2 * N))]
    dsimp only [g_hi] at hle hg0
    linarith

private theorem ln2_rat_lo :
    (6931471805599452 : ℚ) / 10 ^ 16 ≤ 2 * artanhRatSum (1 / 3) 16 := by
  norm_num [artanhRatSum]

private theorem ln2_rat_hi :
    2 * artanhRatSum (1 / 3) 16 +
      2 * (1 / 3 : ℚ) ^ 33 / ((33 : ℚ) * (1 - (1 / 3 : ℚ) ^ 2)) ≤
      (6931471805599454 : ℚ) / 10 ^ 16 := by
  norm_num [artanhRatSum]

private theorem ln32_rat_lo :
    (4054651081081643 : ℚ) / 10 ^ 16 ≤ 2 * artanhRatSum (1 / 5) 12 := by
  norm_num [artanhRatSum]

private theorem ln32_rat_hi :
    2 * artanhRatSum (1 / 5) 12 +
      2 * (1 / 5 : ℚ) ^ 25 / ((25 : ℚ) * (1 - (1 / 5 : ℚ) ^ 2)) ≤
      (4054651081081644 : ℚ) / 10 ^ 16 := by
  norm_num [artanhRatSum]

/-- Certified 16-digit pure-kernel bracket for `Real.log 2`. -/
theorem log_two_bounds :
    (6931471805599452 : ℝ) / 10 ^ 16 ≤ Real.log 2 ∧
    Real.log 2 ≤ (6931471805599454 : ℝ) / 10 ^ 16 := by
  have hb := log_one_add_div_one_sub_bounds 16 (r := 1 / 3) (by norm_num) (by norm_num)
  have harg : (1 + (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ)) = 2 := by norm_num
  rw [harg] at hb
  have hcast := artanhRatSum_cast (1 / 3 : ℚ) 16
  push_cast at hcast
  have hloR : (6931471805599452 : ℝ) / 10 ^ 16 ≤ 2 * artanhSum 16 (1 / 3 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr ln2_rat_lo
    push_cast at h
    linarith
  have hhiR : 2 * artanhSum 16 (1 / 3 : ℝ) +
      2 * (1 / 3 : ℝ) ^ (2 * 16 + 1) / ((2 * 16 + 1 : ℝ) * (1 - (1 / 3 : ℝ) ^ 2)) ≤
      (6931471805599454 : ℝ) / 10 ^ 16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr ln2_rat_hi
    push_cast at h
    norm_num at h ⊢
    linarith
  exact ⟨le_trans hloR hb.1, le_trans hb.2 hhiR⟩

/-- Certified 16-digit pure-kernel bracket for `Real.log 3`. -/
theorem log_three_bounds :
    (10986122886681095 : ℝ) / 10 ^ 16 ≤ Real.log 3 ∧
    Real.log 3 ≤ (10986122886681098 : ℝ) / 10 ^ 16 := by
  have hb := log_one_add_div_one_sub_bounds 12 (r := 1 / 5) (by norm_num) (by norm_num)
  have harg : (1 + (1 / 5 : ℝ)) / (1 - (1 / 5 : ℝ)) = 3 / 2 := by norm_num
  rw [harg, Real.log_div (by norm_num) (by norm_num)] at hb
  have hcast := artanhRatSum_cast (1 / 5 : ℚ) 12
  push_cast at hcast
  have hlo32 : (4054651081081643 : ℝ) / 10 ^ 16 ≤ 2 * artanhSum 12 (1 / 5 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr ln32_rat_lo
    push_cast at h
    linarith
  have hhi32 : 2 * artanhSum 12 (1 / 5 : ℝ) +
      2 * (1 / 5 : ℝ) ^ (2 * 12 + 1) / ((2 * 12 + 1 : ℝ) * (1 - (1 / 5 : ℝ) ^ 2)) ≤
      (4054651081081644 : ℝ) / 10 ^ 16 := by
    have h := (Rat.cast_le (K := ℝ)).mpr ln32_rat_hi
    push_cast at h
    norm_num at h ⊢
    linarith
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds
  constructor <;> linarith

/-- Certified 7-digit pure-kernel bracket for `Real.sqrt 3`. -/
theorem sqrt_three_bounds :
    (17320508 : ℝ) / 10 ^ 7 < Real.sqrt 3 ∧ Real.sqrt 3 < (17320509 : ℝ) / 10 ^ 7 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## Section 2: Unimodular Farey Separation Lemma -/

/-- **Unimodular Farey separation lemma:** if `p₁ * q₀ = p₀ * q₁ + 1` (`q₁ ≥ 1`), and positive
integers `(a, b)` satisfy `b / a < α < p₁ / q₁` and `a + b < (p₀ + p₁) + (q₀ + q₁)`, then
`q₀ * b ≤ p₀ * a` (i.e., `b / a ≤ p₀ / q₀`). -/
theorem farey_le_of_sum_lt {p₀ q₀ p₁ q₁ a b : ℕ} {α : ℝ}
    (hdet : p₁ * q₀ = p₀ * q₁ + 1) (hq₁ : 1 ≤ q₁) (ha : 1 ≤ a)
    (hα_hi : α < (p₁ : ℝ) / (q₁ : ℝ))
    (hba_lt : (b : ℝ) / (a : ℝ) < α)
    (hsum_lt : a + b < (p₀ + p₁) + (q₀ + q₁)) :
    q₀ * b ≤ p₀ * a := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hfrac : (b : ℝ) / (a : ℝ) < (p₁ : ℝ) / (q₁ : ℝ) := lt_trans hba_lt hα_hi
  have hcrossR : (b : ℝ) * (q₁ : ℝ) < (p₁ : ℝ) * (a : ℝ) := by
    rwa [div_lt_div_iff₀ ha_pos hq1_pos] at hfrac
  have hcross : b * q₁ < p₁ * a := by exact_mod_cast hcrossR
  by_contra hnot
  have hgt : p₀ * a < q₀ * b := by omega
  set u : ℤ := (p₁ : ℤ) * (a : ℤ) - (q₁ : ℤ) * (b : ℤ)
  set v : ℤ := (q₀ : ℤ) * (b : ℤ) - (p₀ : ℤ) * (a : ℤ)
  have hcrossZ : (q₁ : ℤ) * (b : ℤ) < (p₁ : ℤ) * (a : ℤ) := by
    have : (b : ℤ) * (q₁ : ℤ) < (p₁ : ℤ) * (a : ℤ) := by exact_mod_cast hcross
    linarith
  have hgtZ : (p₀ : ℤ) * (a : ℤ) < (q₀ : ℤ) * (b : ℤ) := by exact_mod_cast hgt
  have hu : 1 ≤ u := by unfold u; linarith
  have hv : 1 ≤ v := by unfold v; linarith
  have hdetZ_eq : (p₁ : ℤ) * (q₀ : ℤ) = (p₀ : ℤ) * (q₁ : ℤ) + 1 := by exact_mod_cast hdet
  have hdetZ : (p₁ : ℤ) * (q₀ : ℤ) - (p₀ : ℤ) * (q₁ : ℤ) = 1 := by linarith
  have ha_id : (a : ℤ) = (q₀ : ℤ) * u + (q₁ : ℤ) * v := by
    have : (q₀ : ℤ) * u + (q₁ : ℤ) * v = ((p₁ : ℤ) * q₀ - p₀ * q₁) * a := by
      unfold u v; ring
    rw [this, hdetZ, one_mul]
  have hb_id : (b : ℤ) = (p₀ : ℤ) * u + (p₁ : ℤ) * v := by
    have : (p₀ : ℤ) * u + (p₁ : ℤ) * v = ((p₁ : ℤ) * q₀ - p₀ * q₁) * b := by
      unfold u v; ring
    rw [this, hdetZ, one_mul]
  have ha_ge : (q₀ : ℤ) + (q₁ : ℤ) ≤ (a : ℤ) := by nlinarith
  have hb_ge : (p₀ : ℤ) + (p₁ : ℤ) ≤ (b : ℤ) := by nlinarith
  omega

/-! ## Section 3: Unconditional Cycle Exclusion (`L < 1,192`, hence `L ≤ 400`) -/

/-- Any non-trivial cycle of `T` with length `C.card < 1,192` has minimum element `n_min ≤ 29,309`. -/
theorem cycle_min_le_29309_of_card_lt_1192 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1})
    (hL : C.card < 1192) : C.min' hC.1 ≤ 29309 := by
  have h5 := prop_cycle_ineq hC hne
  have hlog3 := prop_cycle_ineq_log3 hC hne
  set a := cycleOddCount C
  set b := cycleEvenCount C
  set nmin := C.min' hC.1
  have hmin3 : 3 ≤ nmin := h5.1
  have ha1 : 1 ≤ a := h5.2.2.1
  have hsum : a + b = C.card := h5.2.2.2.2.1
  have hpos_gap : 0 < (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 := hlog3.1
  have hhi_gap : (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 <
      2 * (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := hlog3.2
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds
  obtain ⟨h3lo, h3hi⟩ := log_three_bounds
  obtain ⟨hs3lo, _⟩ := sqrt_three_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  set α : ℝ := Real.log 3 / (2 * Real.log 2)
  have hba_lt : (b : ℝ) / (a : ℝ) < α := by
    unfold α
    rw [div_lt_div_iff₀ ha_pos (by positivity)]
    linarith
  have hα_hi : α < (485 : ℝ) / 612 := by
    unfold α
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfarey : 53 * b ≤ 42 * a :=
    farey_le_of_sum_lt (p₀ := 42) (q₀ := 53) (p₁ := 485) (q₁ := 612)
      (by decide) (by decide) ha1 hα_hi hba_lt (by omega)
  have hfareyR : (53 : ℝ) * (b : ℝ) ≤ 42 * (a : ℝ) := by exact_mod_cast hfarey
  -- Lower bound on a * log 3 - 2 * b * log 2 using b / a ≤ 42 / 53
  have hgap_lo : (a : ℝ) * (Real.log 3 - (84 / 53 : ℝ) * Real.log 2) ≤
      (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 := by
    have hmul : 2 * (b : ℝ) * Real.log 2 ≤ (84 / 53 : ℝ) * (a : ℝ) * Real.log 2 := by
      have : 2 * (b : ℝ) ≤ (84 / 53 : ℝ) * (a : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right this (le_of_lt hlog2_pos)
    linarith
  have hden_pos : 0 < Real.sqrt 3 * (nmin : ℝ) - 1 := by
    have hnR : (3 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast hmin3
    nlinarith
  have hstrict : (a : ℝ) * (Real.log 3 - (84 / 53 : ℝ) * Real.log 2) <
      2 * (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := lt_of_le_of_lt hgap_lo hhi_gap
  have hcancel : Real.log 3 - (84 / 53 : ℝ) * Real.log 2 <
      2 / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
    have h1 : (a : ℝ) * (Real.log 3 - (84 / 53 : ℝ) * Real.log 2) <
        (a : ℝ) * (2 / (Real.sqrt 3 * (nmin : ℝ) - 1)) := by
      simpa [mul_div_assoc, mul_comm (2 : ℝ) (a : ℝ)] using hstrict
    exact lt_of_mul_lt_mul_left h1 (le_of_lt ha_pos)
  have hprod_lt : (Real.log 3 - (84 / 53 : ℝ) * Real.log 2) * (Real.sqrt 3 * (nmin : ℝ) - 1) < 2 := by
    rwa [lt_div_iff₀ hden_pos] at hcancel
  have hc_lo : (10986122886681095 : ℝ) / 10 ^ 16 - (84 / 53 : ℝ) * ((6931471805599454 : ℝ) / 10 ^ 16) ≤
      Real.log 3 - (84 / 53 : ℝ) * Real.log 2 := by linarith
  have hc_num : (2 : ℝ) <
      ((10986122886681095 : ℝ) / 10 ^ 16 - (84 / 53 : ℝ) * ((6931471805599454 : ℝ) / 10 ^ 16)) *
        ((17320508 : ℝ) / 10 ^ 7 * 29310 - 1) := by norm_num
  by_contra hge
  have hn_ge : (29310 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast (by omega : 29310 ≤ nmin)
  have hden_ge : (17320508 : ℝ) / 10 ^ 7 * 29310 - 1 < Real.sqrt 3 * (nmin : ℝ) - 1 := by
    nlinarith
  have hc_pos : 0 < (10986122886681095 : ℝ) / 10 ^ 16 -
      (84 / 53 : ℝ) * ((6931471805599454 : ℝ) / 10 ^ 16) := by norm_num
  nlinarith

/-- **Unconditional cycle exclusion (`L < 1,192`):** `{1}` is the unique cycle of `T` of total
length strictly less than `1,192`. -/
theorem no_nontrivial_cycle_lt_1192 {C : Finset ℕ} (hC : IsCycle T C) (hL : C.card < 1192) :
    C = {1} := by
  by_contra hne
  have hle : C.min' hC.1 ≤ 29309 := cycle_min_le_29309_of_card_lt_1192 hC hne hL
  have hmin_mem : C.min' hC.1 ∈ C := Finset.min'_mem C hC.1
  have hmin_ge1 : 1 ≤ C.min' hC.1 := hC.2.1 _ hmin_mem
  obtain ⟨r, hr⟩ := reaches_one_le_29309 (C.min' hC.1) hmin_ge1 hle
  exact hne (isCycle_eq_singleton_one_of_reaches_one T_one hC ⟨C.min' hC.1, hmin_mem, r, hr⟩)

/-- **Proposition 6, Part 3 (unconditional `L ≤ 400` cycle exclusion):** `{1}` is unconditionally
the unique cycle of `T` of total length `L ≤ 400`. -/
theorem no_nontrivial_cycle_le_400 {C : Finset ℕ} (hC : IsCycle T C) (hL : C.card ≤ 400) :
    C = {1} :=
  no_nontrivial_cycle_lt_1192 hC (by omega)

/-! ## Section 4: Conditional Cycle Length Lower Bound (`L ≥ 398,655`) and Sharpness Witness -/

/-- Any non-trivial cycle of `T` with length `C.card < 398,655` has minimum element
`n_min < 5,070,000,000`. -/
theorem cycle_min_lt_507e7_of_card_lt_398655 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1})
    (hL : C.card < 398655) : C.min' hC.1 < 5070000000 := by
  have h5 := prop_cycle_ineq hC hne
  have hlog3 := prop_cycle_ineq_log3 hC hne
  set a := cycleOddCount C
  set b := cycleEvenCount C
  set nmin := C.min' hC.1
  have hmin3 : 3 ≤ nmin := h5.1
  have ha1 : 1 ≤ a := h5.2.2.1
  have hsum : a + b = C.card := h5.2.2.2.2.1
  have hpos_gap : 0 < (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 := hlog3.1
  have hhi_gap : (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 <
      2 * (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := hlog3.2
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds
  obtain ⟨h3lo, h3hi⟩ := log_three_bounds
  obtain ⟨hs3lo, _⟩ := sqrt_three_bounds
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  set α : ℝ := Real.log 3 / (2 * Real.log 2)
  have hba_lt : (b : ℝ) / (a : ℝ) < α := by
    unfold α
    rw [div_lt_div_iff₀ ha_pos (by positivity)]
    linarith
  have hα_hi : α < (150997 : ℝ) / 190537 := by
    unfold α
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfarey : 31867 * b ≤ 25254 * a :=
    farey_le_of_sum_lt (p₀ := 25254) (q₀ := 31867) (p₁ := 150997) (q₁ := 190537)
      (by decide) (by decide) ha1 hα_hi hba_lt (by omega)
  have hfareyR : (31867 : ℝ) * (b : ℝ) ≤ 25254 * (a : ℝ) := by exact_mod_cast hfarey
  have hgap_lo : (a : ℝ) * (Real.log 3 - (50508 / 31867 : ℝ) * Real.log 2) ≤
      (a : ℝ) * Real.log 3 - 2 * (b : ℝ) * Real.log 2 := by
    have hmul : 2 * (b : ℝ) * Real.log 2 ≤ (50508 / 31867 : ℝ) * (a : ℝ) * Real.log 2 := by
      have : 2 * (b : ℝ) ≤ (50508 / 31867 : ℝ) * (a : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right this (le_of_lt hlog2_pos)
    linarith
  have hden_pos : 0 < Real.sqrt 3 * (nmin : ℝ) - 1 := by
    have hnR : (3 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast hmin3
    nlinarith
  have hstrict : (a : ℝ) * (Real.log 3 - (50508 / 31867 : ℝ) * Real.log 2) <
      2 * (a : ℝ) / (Real.sqrt 3 * (nmin : ℝ) - 1) := lt_of_le_of_lt hgap_lo hhi_gap
  have hcancel : Real.log 3 - (50508 / 31867 : ℝ) * Real.log 2 <
      2 / (Real.sqrt 3 * (nmin : ℝ) - 1) := by
    have h1 : (a : ℝ) * (Real.log 3 - (50508 / 31867 : ℝ) * Real.log 2) <
        (a : ℝ) * (2 / (Real.sqrt 3 * (nmin : ℝ) - 1)) := by
      simpa [mul_div_assoc, mul_comm (2 : ℝ) (a : ℝ)] using hstrict
    exact lt_of_mul_lt_mul_left h1 (le_of_lt ha_pos)
  have hprod_lt :
      (Real.log 3 - (50508 / 31867 : ℝ) * Real.log 2) * (Real.sqrt 3 * (nmin : ℝ) - 1) < 2 := by
    rwa [lt_div_iff₀ hden_pos] at hcancel
  have hc_lo : (10986122886681095 : ℝ) / 10 ^ 16 -
      (50508 / 31867 : ℝ) * ((6931471805599454 : ℝ) / 10 ^ 16) ≤
      Real.log 3 - (50508 / 31867 : ℝ) * Real.log 2 := by linarith
  have hc_num : (2 : ℝ) <
      ((10986122886681095 : ℝ) / 10 ^ 16 -
        (50508 / 31867 : ℝ) * ((6931471805599454 : ℝ) / 10 ^ 16)) *
        ((17320508 : ℝ) / 10 ^ 7 * 5070000000 - 1) := by norm_num
  by_contra hge
  have hn_ge : (5070000000 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast (by omega : 5070000000 ≤ nmin)
  have hden_ge : (17320508 : ℝ) / 10 ^ 7 * 5070000000 - 1 < Real.sqrt 3 * (nmin : ℝ) - 1 := by
    nlinarith
  have hc_pos : 0 < (10986122886681095 : ℝ) / 10 ^ 16 -
      (50508 / 31867 : ℝ) * ((6931471805599454 : ℝ) / 10 ^ 16) := by norm_num
  nlinarith

/-- **Proposition 6, Part 4 (conditional cycle length bound `L ≥ 398,655`):**
if every element of a non-trivial cycle `C ≠ {1}` exceeds `1.2 × 10^10` (in fact even
`5.07 × 10^9`), then `C` has length `C.card ≥ 398,655`. -/
theorem conditional_cycle_length_ge_398655 {C : Finset ℕ} (hC : IsCycle T C) (hne : C ≠ {1})
    (hmin : ∀ x ∈ C, 12000000000 < x) : 398655 ≤ C.card := by
  by_contra hlt
  have hmin_lt := cycle_min_lt_507e7_of_card_lt_398655 hC hne (by omega)
  have hmin_gt := hmin (C.min' hC.1) (Finset.min'_mem C hC.1)
  omega

/-- **Sharpness witness for Proposition 6, Part 4:** the mediant pair
`(a, b) = (222,404, 176,251)` of length `222,404 + 176,251 = 398,655` satisfies
Proposition 5's log inequality at `n_min = 1.2 × 10^10`. -/
theorem pair_222404_176251_survives_prop5 :
    222404 + 176251 = 398655 ∧
    0 < (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 ∧
    (222404 : ℝ) * Real.log (Real.sqrt 3) - (176251 : ℝ) * Real.log 2 <
      (222404 : ℝ) / (Real.sqrt 3 * (12000000000 : ℝ) - 1) := by
  obtain ⟨h2lo, h2hi⟩ := log_two_bounds
  obtain ⟨h3lo, h3hi⟩ := log_three_bounds
  obtain ⟨hs3lo, hs3hi⟩ := sqrt_three_bounds
  have hlogs3 : Real.log (Real.sqrt 3) = Real.log 3 / 2 := Real.log_sqrt (by norm_num)
  rw [hlogs3]
  refine ⟨by decide, by linarith, ?_⟩
  have hden_pos : 0 < Real.sqrt 3 * (12000000000 : ℝ) - 1 := by nlinarith
  rw [lt_div_iff₀ hden_pos]
  have hgap_hi : (222404 : ℝ) * (Real.log 3 / 2) - (176251 : ℝ) * Real.log 2 ≤
      (222404 : ℝ) * ((10986122886681098 : ℝ) / 10 ^ 16 / 2) -
        (176251 : ℝ) * ((6931471805599452 : ℝ) / 10 ^ 16) := by linarith
  have hden_hi : Real.sqrt 3 * (12000000000 : ℝ) - 1 <
      (17320509 : ℝ) / 10 ^ 7 * 12000000000 - 1 := by nlinarith
  have hgap_pos : 0 < (222404 : ℝ) * (Real.log 3 / 2) - (176251 : ℝ) * Real.log 2 := by linarith
  have hnum : ((222404 : ℝ) * ((10986122886681098 : ℝ) / 10 ^ 16 / 2) -
      (176251 : ℝ) * ((6931471805599452 : ℝ) / 10 ^ 16)) *
      ((17320509 : ℝ) / 10 ^ 7 * 12000000000 - 1) < 222404 := by norm_num
  nlinarith

end FloorRoot3Map
