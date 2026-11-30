/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.Defs

import Mathlib.Tactic

/-!
# Theorem 4: Complete Convergence of the Companion Floor-√2 Map (`thm_sqrt2_descent`)

Formalizes Theorem 4 of *Structural Bounds and Evidence for the Floor-√3 Halving Map*:
under the companion floor-`√2` halving map `F n = if n % 2 = 0 then n / 2 else ⌊n√2⌋`:
1. **Double-odd identity for `F`:** if `u` and `v = F u` are odd, then
   `F v = if {u√2} < 1 / √2 then 2u - 1 else 2u - 2`.
2. **Odd-run doubling:** while an odd run continues from odd `x > 1` with `y₀ = F x` odd,
   `x_j = 2^j (x - 1) + 1`, `y_j = 2^j (y₀ - 1) + 1`, and `{x_j√2} - (√2 - 1) = 2^j ({x√2} - (√2 - 1))`.
3. **Guaranteed finite descent:** the run terminates because `(x - 1)√2 ∉ ℤ`, and both exit
   types `(E1)` (`y_J = 2^J (y₀ - 1)`) and `(E2)` (`F y_J = 2^(J+1) (x - 1)`) halve directly
   below `x`.
4. **Global convergence & unique cycle:** every `n ≥ 1` reaches `1` under `F`, and `{1}` is the
   unique cycle of `F`.
-/

@[expose] public section

namespace FloorRoot3Map

/-! ## Section 1: Double-Odd Identity and Iterated Halving for `F` -/

/-- Double-odd identity for the companion `floor-√2` map `F`: if `u` and `F u` are odd, then
`F (F u) = 2u - 1` if `{u√2} < 1 / √2` and `2u - 2` otherwise. -/
theorem F_double_odd {u : ℕ} (hu : u % 2 = 1) (hv : (F u) % 2 = 1) :
    F (F u) = if Int.fract ((u : ℝ) * Real.sqrt 2) < 1 / Real.sqrt 2
              then 2 * u - 1 else 2 * u - 2 := by
  have hu1 : 1 ≤ u := by omega
  set v := F u
  set t := Int.fract ((u : ℝ) * Real.sqrt 2)
  have ht0 : 0 < t := fract_mul_sqrt_two_pos hu1
  have ht1 : t < 1 := Int.fract_lt_one _
  have ht_ne : t ≠ 1 / Real.sqrt 2 := fract_mul_sqrt_two_ne_inv hu1
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hvt : (v : ℝ) * Real.sqrt 2 = 2 * (u : ℝ) - t * Real.sqrt 2 := by
    have hadd : (v : ℝ) + t = (u : ℝ) * Real.sqrt 2 := F_odd_add_fract hu
    nlinarith
  have hFv : F v = ⌊(v : ℝ) * Real.sqrt 2⌋₊ := F_odd_eq_floor hv
  split_ifs with hlt
  · rw [hFv, Nat.floor_eq_iff (by positivity)]
    have hts : t * Real.sqrt 2 < 1 := by
      have := (mul_lt_mul_iff_of_pos_right hs2_pos).mpr hlt
      rwa [one_div_mul_cancel (ne_of_gt hs2_pos)] at this
    have hts0 : 0 < t * Real.sqrt 2 := mul_pos ht0 hs2_pos
    have hcast : ((2 * u - 1 : ℕ) : ℝ) = 2 * (u : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, hvt]
    constructor <;> linarith
  · rw [hFv, Nat.floor_eq_iff (by positivity)]
    have hgt : 1 / Real.sqrt 2 < t := lt_of_le_of_ne (not_lt.mp hlt) ht_ne.symm
    have hts1 : 1 < t * Real.sqrt 2 := by
      have := (mul_lt_mul_iff_of_pos_right hs2_pos).mpr hgt
      rwa [one_div_mul_cancel (ne_of_gt hs2_pos)] at this
    have hts2 : t * Real.sqrt 2 < 2 := by nlinarith
    have hcast : ((2 * u - 2 : ℕ) : ℝ) = 2 * (u : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, hvt]
    constructor <;> linarith

/-- `k` consecutive halvings of `2^k * q` under `F` land at `q`. -/
theorem F_iterate_two_pow_mul (k q : ℕ) : F^[k] (2 ^ k * q) = q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : F (2 ^ (k + 1) * q) = 2 ^ k * q := by
      have heq : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ']; ring
      rw [heq, F_even (by omega)]
      omega
    rw [Function.iterate_succ_apply, hstep, ih]

/-! ## Section 2: Odd-Run Doubling Invariant and Guaranteed Descent -/

/-- Odd-run invariant at step `j` starting from odd `x > 1` with `y₀ = F x` odd:
either the run is still active (`x_j = 2^j(x - 1) + 1`, `y_j = 2^j(y₀ - 1) + 1`, and the
distance `t_j - (√2 - 1)` has doubled `j` times), or an earlier descent `< x` has already
occurred. -/
private def Sqrt2RunInv (x : ℕ) (j : ℕ) : Prop :=
  (∃ r : ℕ, 1 ≤ r ∧ F^[r] x < x) ∨
  (F^[2 * j] x = 2 ^ j * (x - 1) + 1 ∧
   F^[2 * j + 1] x = 2 ^ j * (F x - 1) + 1 ∧
   Int.fract ((F^[2 * j] x : ℝ) * Real.sqrt 2) - (Real.sqrt 2 - 1) =
     (2 : ℝ) ^ j * (Int.fract ((x : ℝ) * Real.sqrt 2) - (Real.sqrt 2 - 1)))

private lemma sqrt2RunInv_step {x : ℕ} (hx_gt : 1 < x) (hx_odd : x % 2 = 1)
    (hy0_odd : (F x) % 2 = 1) (j : ℕ) (hinv : Sqrt2RunInv x j) :
    Sqrt2RunInv x (j + 1) := by
  rcases hinv with hdesc | ⟨hxj, hyj, htj⟩
  · exact Or.inl hdesc
  · set y₀ := F x
    set x_j := F^[2 * j] x
    set y_j := F^[2 * j + 1] x
    have hxj_odd : x_j % 2 = 1 := by
      rw [hxj]
      cases j with
      | zero => omega
      | succ j =>
        have : 2 ^ (j + 1) * (x - 1) = 2 * (2 ^ j * (x - 1)) := by rw [pow_succ']; ring
        omega
    have hyj_odd : y_j % 2 = 1 := by
      rw [hyj]
      cases j with
      | zero =>
        have hy0_1 : 1 ≤ y₀ := F_pos (by omega)
        simp; omega
      | succ j =>
        have : 2 ^ (j + 1) * (y₀ - 1) = 2 * (2 ^ j * (y₀ - 1)) := by rw [pow_succ']; ring
        omega
    have hFxj : F x_j = y_j := (Function.iterate_succ_apply' F (2 * j) x).symm
    have hFyj_eq : F y_j = F^[2 * j + 2] x := (Function.iterate_succ_apply' F (2 * j + 1) x).symm
    have hdbl := F_double_odd hxj_odd (by rwa [hFxj])
    rw [hFxj] at hdbl
    split_ifs at hdbl with hlt
    · -- Branch F(y_j) = 2 * x_j - 1: advance to x_{j+1} = 2^(j+1)*(x - 1) + 1
      have hx_next : F^[2 * (j + 1)] x = 2 ^ (j + 1) * (x - 1) + 1 := by
        have hidx : 2 * (j + 1) = 2 * j + 2 := by omega
        have h2 : 2 * (2 ^ j * (x - 1)) = 2 ^ (j + 1) * (x - 1) := by rw [pow_succ']; ring
        rw [hidx, ← hFyj_eq, hdbl, hxj]
        omega
      set t_j := Int.fract ((x_j : ℝ) * Real.sqrt 2)
      have hxj1 : 1 ≤ x_j := by omega
      have htj0 : 0 < t_j := fract_mul_sqrt_two_pos hxj1
      have hyt : (y_j : ℝ) + t_j = (x_j : ℝ) * Real.sqrt 2 := by
        rw [← hFxj]; exact F_odd_add_fract hxj_odd
      have hs2_pos : 0 < Real.sqrt 2 := by positivity
      have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h2tj_lt : 2 * t_j < Real.sqrt 2 := by
        have := (mul_lt_mul_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr hlt
        have h2div : 1 / Real.sqrt 2 * 2 = Real.sqrt 2 := by
          field_simp [ne_of_gt hs2_pos]; linarith
        linarith
      -- Compute x_{j+1} * √2 = (2 * y_j - 1) + (2 * t_j + 1 - √2)
      set x_next := F^[2 * (j + 1)] x
      have hx_next_odd : x_next % 2 = 1 := by
        have : 2 ^ (j + 1) * (x - 1) = 2 * (2 ^ j * (x - 1)) := by rw [pow_succ']; ring
        omega
      have hx_next_eq : x_next = 2 * x_j - 1 := by
        have : 2 ^ (j + 1) * (x - 1) = 2 * (2 ^ j * (x - 1)) := by rw [pow_succ']; ring
        omega
      have hx_next_cast : (x_next : ℝ) = 2 * (x_j : ℝ) - 1 := by
        rw [hx_next_eq, Nat.cast_sub (by omega)]; push_cast; ring
      have hyj1 : 1 ≤ y_j := by omega
      have h2y1_cast : ((2 * y_j - 1 : ℕ) : ℝ) = 2 * (y_j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      set rem : ℝ := 2 * t_j + 1 - Real.sqrt 2
      have hmul_next : (x_next : ℝ) * Real.sqrt 2 = ((2 * y_j - 1 : ℕ) : ℝ) + rem := by
        rw [hx_next_cast, h2y1_cast]
        unfold rem
        nlinarith
      have hrem_lo : -1 < rem := by unfold rem; linarith
      have hrem_hi : rem < 1 := by unfold rem; linarith
      have hrem_ne0 : rem ≠ 0 := by
        intro hr0
        have hint : (x_next : ℝ) * Real.sqrt 2 = ((2 * y_j - 1 : ℕ) : ℝ) := by
          rw [hmul_next, hr0, add_zero]
        exact not_int_mul_sqrt_two (m := (x_next : ℤ)) (by omega) ((2 * y_j - 1 : ℕ) : ℤ)
          (by exact_mod_cast hint)
      by_cases hrem_neg : rem < 0
      · -- Exit (E1): y_{j+1} = 2 * y_j - 2 = 2^(j+1) * (y₀ - 1) is divisible by 2^(j+2)
        left
        have hFy_next : F x_next = 2 * y_j - 2 := by
          rw [F_odd_eq_floor hx_next_odd, Nat.floor_eq_iff (by positivity), hmul_next]
          have h2y2_cast : ((2 * y_j - 2 : ℕ) : ℝ) = 2 * (y_j : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [h2y2_cast, h2y1_cast]
          constructor <;> linarith
        have hy0_gt : 1 ≤ y₀ := F_pos (by omega)
        have hdiv_form : F x_next = 2 ^ (j + 2) * ((y₀ - 1) / 2) := by
          rw [hFy_next, hyj]
          have heven_y0 : 2 * ((y₀ - 1) / 2) = y₀ - 1 := by omega
          have h1 : 2 * (2 ^ j * (y₀ - 1) + 1) - 2 = 2 ^ (j + 1) * (y₀ - 1) := by
            have : 2 * (2 ^ j * (y₀ - 1)) = 2 ^ (j + 1) * (y₀ - 1) := by rw [pow_succ']; ring
            omega
          calc 2 * (2 ^ j * (y₀ - 1) + 1) - 2
              = 2 ^ (j + 1) * (y₀ - 1) := h1
            _ = 2 ^ (j + 1) * (2 * ((y₀ - 1) / 2)) := by rw [heven_y0]
            _ = 2 ^ (j + 2) * ((y₀ - 1) / 2) := by rw [pow_succ]; ring
        refine ⟨(2 * (j + 1) + 1) + (j + 2), by omega, ?_⟩
        rw [add_comm (2 * (j + 1) + 1) (j + 2), Function.iterate_add_apply]
        have hiter1 : F^[2 * (j + 1) + 1] x = F x_next := by
          rw [Function.iterate_succ_apply']
        rw [hiter1, hdiv_form, F_iterate_two_pow_mul]
        have hy0_lt : y₀ < 2 * x := F_lt_two_mul_of_odd (by omega) hx_odd
        omega
      · -- Continue odd run: rem > 0, y_{j+1} = 2 * y_j - 1 = 2^(j+1) * (y₀ - 1) + 1
        right
        have hrem_pos : 0 < rem := lt_of_le_of_ne (not_lt.mp hrem_neg) hrem_ne0.symm
        have hFy_next : F x_next = 2 * y_j - 1 := by
          rw [F_odd_eq_floor hx_next_odd, Nat.floor_eq_iff (by positivity), hmul_next]
          constructor <;> linarith
        have hy_next : F^[2 * (j + 1) + 1] x = 2 ^ (j + 1) * (y₀ - 1) + 1 := by
          rw [Function.iterate_succ_apply']
          change F x_next = _
          have h2 : 2 * (2 ^ j * (y₀ - 1)) = 2 ^ (j + 1) * (y₀ - 1) := by rw [pow_succ']; ring
          rw [hFy_next, hyj]
          omega
        have hfl_next : ⌊(x_next : ℝ) * Real.sqrt 2⌋ = ((2 * y_j - 1 : ℕ) : ℤ) := by
          rw [hmul_next, Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        have ht_next : Int.fract ((x_next : ℝ) * Real.sqrt 2) = rem := by
          rw [Int.fract, hfl_next, hmul_next]
          push_cast
          ring
        refine ⟨hx_next, hy_next, ?_⟩
        change Int.fract ((x_next : ℝ) * Real.sqrt 2) - (Real.sqrt 2 - 1) = _
        rw [ht_next]
        unfold rem
        rw [pow_succ']
        have : t_j - (Real.sqrt 2 - 1) =
            (2 : ℝ) ^ j * (Int.fract ((x : ℝ) * Real.sqrt 2) - (Real.sqrt 2 - 1)) := htj
        linarith
    · -- Exit (E2): F(y_j) = 2 * x_j - 2 = 2^(j+1) * (x - 1) = 2^(j+2) * ((x - 1) / 2)
      left
      have hdiv_form : F^[2 * j + 2] x = 2 ^ (j + 2) * ((x - 1) / 2) := by
        rw [← hFyj_eq, hdbl, hxj]
        have heven_x : 2 * ((x - 1) / 2) = x - 1 := by omega
        have h1 : 2 * (2 ^ j * (x - 1) + 1) - 2 = 2 ^ (j + 1) * (x - 1) := by
          have : 2 * (2 ^ j * (x - 1)) = 2 ^ (j + 1) * (x - 1) := by rw [pow_succ']; ring
          omega
        calc 2 * (2 ^ j * (x - 1) + 1) - 2
            = 2 ^ (j + 1) * (x - 1) := h1
          _ = 2 ^ (j + 1) * (2 * ((x - 1) / 2)) := by rw [heven_x]
          _ = 2 ^ (j + 2) * ((x - 1) / 2) := by rw [pow_succ]; ring
      refine ⟨(2 * j + 2) + (j + 2), by omega, ?_⟩
      rw [add_comm (2 * j + 2) (j + 2), Function.iterate_add_apply, hdiv_form,
          F_iterate_two_pow_mul]
      omega

/-- **Theorem 4 (odd descent lemma):** every odd integer `x > 1` reaches an integer strictly
smaller than `x` under forward iteration of `F`. -/
theorem thm_sqrt2_odd_descends {x : ℕ} (hx_gt : 1 < x) (hx_odd : x % 2 = 1) :
    ∃ r : ℕ, 1 ≤ r ∧ F^[r] x < x := by
  by_cases hy0_even : (F x) % 2 = 0
  · -- Immediate exit when y₀ = F x is even
    refine ⟨2, by omega, ?_⟩
    change F (F x) < x
    rw [F_even hy0_even]
    have hlt : F x < 2 * x := F_lt_two_mul_of_odd (by omega) hx_odd
    omega
  · have hy0_odd : (F x) % 2 = 1 := by omega
    have hinv_all : ∀ j : ℕ, Sqrt2RunInv x j := by
      intro j
      induction j with
      | zero =>
        right
        have hy0_1 : 1 ≤ F x := F_pos (by omega)
        simp
        omega
      | succ j ih => exact sqrt2RunInv_step hx_gt hx_odd hy0_odd j ih
    -- Show |t₀ - (√2 - 1)| > 0 using irrationality of √2
    set d₀ := Int.fract ((x : ℝ) * Real.sqrt 2) - (Real.sqrt 2 - 1)
    have hd0_ne : d₀ ≠ 0 := by
      intro hd0
      have hadd := F_odd_add_fract hx_odd
      have hint : ((x - 1 : ℕ) : ℝ) * Real.sqrt 2 = ((F x - 1 : ℕ) : ℝ) := by
        have hFx1 : 1 ≤ F x := F_pos (by omega)
        rw [Nat.cast_sub (by omega), Nat.cast_sub hFx1]
        push_cast
        unfold d₀ at hd0
        linarith
      exact not_int_mul_sqrt_two (m := ((x - 1 : ℕ) : ℤ)) (by omega) ((F x - 1 : ℕ) : ℤ)
        (by exact_mod_cast hint)
    have habs_pos : 0 < |d₀| := abs_pos.mpr hd0_ne
    -- Pick J such that 2^J * |d₀| > 1
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, 1 < (2 : ℝ) ^ J * |d₀| := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |d₀|)
      refine ⟨N, ?_⟩
      have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
      have h1 : 1 / |d₀| < (2 : ℝ) ^ N := lt_trans hN hpow
      rwa [div_lt_iff₀ habs_pos] at h1
    rcases hinv_all J with hdesc | ⟨_, _, htJ⟩
    · exact hdesc
    · exfalso
      have hfr0 : 0 ≤ Int.fract ((F^[2 * J] x : ℝ) * Real.sqrt 2) := Int.fract_nonneg _
      have hfr1 : Int.fract ((F^[2 * J] x : ℝ) * Real.sqrt 2) < 1 := Int.fract_lt_one _
      have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hs2_lt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have habs_lt1 : |Int.fract ((F^[2 * J] x : ℝ) * Real.sqrt 2) - (Real.sqrt 2 - 1)| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      rw [htJ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ J)] at habs_lt1
      linarith

/-! ## Section 3: Complete Convergence and Unique Cycle for `F` -/

/-- **Theorem 4 (`thm_sqrt2_descent`):** every positive integer `n ≥ 1` reaches `1` under
iteration of the companion floor-`√2` map `F`. -/
theorem thm_sqrt2_descent : ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ, F^[r] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · have hgt : 1 < n := by omega
      by_cases heven : n % 2 = 0
      · have hlt : n / 2 < n := by omega
        have hpos : 1 ≤ n / 2 := by omega
        obtain ⟨r, hr⟩ := ih (n / 2) hlt hpos
        refine ⟨r + 1, ?_⟩
        rw [Function.iterate_succ_apply, F_even heven, hr]
      · have hodd : n % 2 = 1 := by omega
        obtain ⟨s, -, hs_lt⟩ := thm_sqrt2_odd_descends hgt hodd
        have hpos : 1 ≤ F^[s] n := by
          clear ih hs_lt
          induction s with
          | zero => exact hn
          | succ s ihs => rw [Function.iterate_succ_apply']; exact F_pos ihs
        obtain ⟨r, hr⟩ := ih (F^[s] n) hs_lt hpos
        refine ⟨r + s, ?_⟩
        rw [Function.iterate_add_apply, hr]

/-- **Theorem 4 (cycle uniqueness):** `{1}` is the unique cycle of the companion floor-`√2`
map `F`. -/
theorem thm_sqrt2_unique_cycle {C : Finset ℕ} (hC : IsCycle F C) : C = {1} := by
  rcases hC.1 with ⟨x, hx⟩
  obtain ⟨r, hr⟩ := thm_sqrt2_descent x (hC.2.1 x hx)
  exact isCycle_eq_singleton_one_of_reaches_one F_one hC ⟨x, hx, r, hr⟩

end FloorRoot3Map
