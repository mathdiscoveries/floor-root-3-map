/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.Defs

import Mathlib.Tactic

/-!
# Theorem 1: Double-Odd Step Identity (`thm_double_odd`)

Formalizes Theorem 1 of *Structural Bounds and Evidence for the Floor-√3 Halving Map*:
for every odd integer `n ≥ 1` whose image `y = T n = ⌊n√3⌋` is also odd, the fractional part
`t = {n√3}` satisfies `t ≠ 1/√3` and
```
  T (T n) = if t < 1 / √3 then 3 * n - 1 else 3 * n - 2.
```
We also establish the equivalent pure-integer criterion `(3 * n - 1) ^ 2 < 3 * (T n) ^ 2`,
the parity consequences (`3 * n - 1` is even and halves to `(3 * n - 1) / 2`, whereas
`3 * n - 2` is odd), and the two-value dichotomy `T (T n) = 3 * n - 1 ∨ T (T n) = 3 * n - 2`.
-/

@[expose] public section

namespace FloorRoot3Map

/-- **Theorem 1 (`thm_double_odd`, real fractional-part form):** for every odd `n ≥ 1` with
`T n` odd, `T (T n) = 3 * n - 1` if `{n√3} < 1 / √3`, and `T (T n) = 3 * n - 2` otherwise. -/
theorem thm_double_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = if Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3
              then 3 * n - 1 else 3 * n - 2 := by
  have hn1 : 1 ≤ n := by omega
  set y := T n
  set t := Int.fract ((n : ℝ) * Real.sqrt 3)
  have ht0 : 0 < t := fract_mul_sqrt_three_pos hn1
  have ht1 : t < 1 := Int.fract_lt_one _
  have ht_ne : t ≠ 1 / Real.sqrt 3 := fract_mul_sqrt_three_ne_inv hn1
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3_lt2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hyt : (y : ℝ) * Real.sqrt 3 = 3 * (n : ℝ) - t * Real.sqrt 3 := by
    have hadd : (y : ℝ) + t = (n : ℝ) * Real.sqrt 3 := T_odd_add_fract hn
    nlinarith
  have hTy : T y = ⌊(y : ℝ) * Real.sqrt 3⌋₊ := T_odd_eq_floor hy
  split_ifs with hlt
  · rw [hTy, Nat.floor_eq_iff (by positivity)]
    have hts : t * Real.sqrt 3 < 1 := by
      have := (mul_lt_mul_iff_of_pos_right hs3_pos).mpr hlt
      rwa [one_div_mul_cancel (ne_of_gt hs3_pos)] at this
    have hts0 : 0 < t * Real.sqrt 3 := mul_pos ht0 hs3_pos
    have hcast : ((3 * n - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, hyt]
    constructor <;> linarith
  · rw [hTy, Nat.floor_eq_iff (by positivity)]
    have hgt : 1 / Real.sqrt 3 < t := lt_of_le_of_ne (not_lt.mp hlt) ht_ne.symm
    have hts1 : 1 < t * Real.sqrt 3 := by
      have := (mul_lt_mul_iff_of_pos_right hs3_pos).mpr hgt
      rwa [one_div_mul_cancel (ne_of_gt hs3_pos)] at this
    have hts2 : t * Real.sqrt 3 < 2 := by nlinarith
    have hcast : ((3 * n - 2 : ℕ) : ℝ) = 3 * (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, hyt]
    constructor <;> linarith

/-- Explicit `3n - 1` branch of Theorem 1. -/
theorem T_T_eq_three_mul_sub_one_iff {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = 3 * n - 1 ↔ Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3 := by
  rw [thm_double_odd hn hy]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun heq => by omega, fun hlt => absurd hlt h⟩

/-- Explicit `3n - 2` branch of Theorem 1. -/
theorem T_T_eq_three_mul_sub_two_iff {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = 3 * n - 2 ↔ 1 / Real.sqrt 3 < Int.fract ((n : ℝ) * Real.sqrt 3) := by
  have hn1 : 1 ≤ n := by omega
  have hne : Int.fract ((n : ℝ) * Real.sqrt 3) ≠ 1 / Real.sqrt 3 :=
    fract_mul_sqrt_three_ne_inv hn1
  rw [thm_double_odd hn hy]
  split_ifs with h
  · constructor
    · intro heq; omega
    · intro hgt; linarith
  · constructor
    · intro _; exact lt_of_le_of_ne (not_lt.mp h) hne.symm
    · intro _; rfl

/-- Two-value dichotomy of Theorem 1: two odd steps always give `3n - 1` or `3n - 2`. -/
theorem T_T_mem_pair {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1) :
    T (T n) = 3 * n - 1 ∨ T (T n) = 3 * n - 2 := by
  rw [thm_double_odd hn hy]
  split_ifs <;> simp

/-- Pure-integer square criterion equivalent to `{n√3} < 1 / √3` (for odd `n` with `T n` odd):
`(3n - 1)^2 < 3 * (T n)^2`. -/
theorem fract_lt_inv_sqrt_three_iff_sq {n : ℕ} (hn : n % 2 = 1) :
    Int.fract ((n : ℝ) * Real.sqrt 3) < 1 / Real.sqrt 3 ↔
      (3 * n - 1) ^ 2 < 3 * (T n) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  set y := T n
  set t := Int.fract ((n : ℝ) * Real.sqrt 3)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hyt : (y : ℝ) * Real.sqrt 3 = 3 * (n : ℝ) - t * Real.sqrt 3 := by
    have hadd : (y : ℝ) + t = (n : ℝ) * Real.sqrt 3 := T_odd_add_fract hn
    nlinarith
  have hcast : ((3 * n - 1 : ℕ) : ℝ) = 3 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hnonneg : 0 ≤ (3 * n - 1 : ℕ) := Nat.zero_le _
  constructor
  · intro hlt
    have hts : t * Real.sqrt 3 < 1 := by
      have := (mul_lt_mul_iff_of_pos_right hs3_pos).mpr hlt
      rwa [one_div_mul_cancel (ne_of_gt hs3_pos)] at this
    have hgt : ((3 * n - 1 : ℕ) : ℝ) < (y : ℝ) * Real.sqrt 3 := by linarith
    have hsqR : ((3 * n - 1 : ℕ) : ℝ) ^ 2 < 3 * (y : ℝ) ^ 2 := by
      have h1 : ((3 * n - 1 : ℕ) : ℝ) ^ 2 < ((y : ℝ) * Real.sqrt 3) ^ 2 := by nlinarith
      rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm ((y : ℝ) ^ 2) 3] at h1
    exact_mod_cast hsqR
  · intro hsq
    have hsqR : ((3 * n - 1 : ℕ) : ℝ) ^ 2 < ((y : ℝ) * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm ((y : ℝ) ^ 2) 3]
      exact_mod_cast hsq
    have hgt : ((3 * n - 1 : ℕ) : ℝ) < (y : ℝ) * Real.sqrt 3 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (3 * n - 1), mul_nonneg (Nat.cast_nonneg (α := ℝ) y) (le_of_lt hs3_pos)]
    have hts : t * Real.sqrt 3 < 1 := by linarith
    have := (mul_lt_mul_iff_of_pos_right (inv_pos.mpr hs3_pos)).mpr hts
    simpa [one_div, mul_assoc, mul_inv_cancel₀ (ne_of_gt hs3_pos)] using this

/-- Parity consequences of Theorem 1: the `3n - 1` branch is even and immediately halves to
`(3n - 1) / 2`, whereas the `3n - 2` branch is odd. -/
theorem three_mul_sub_one_even {n : ℕ} (hn : n % 2 = 1) : (3 * n - 1) % 2 = 0 := by omega

theorem three_mul_sub_two_odd {n : ℕ} (hn : n % 2 = 1) : (3 * n - 2) % 2 = 1 := by omega

theorem T_three_mul_sub_one {n : ℕ} (hn : n % 2 = 1) :
    T (3 * n - 1) = (3 * n - 1) / 2 :=
  T_even (three_mul_sub_one_even hn)

/-- If `n`, `T n`, and `T (T n)` are all odd, then necessarily `T (T n) = 3 * n - 2` and
`1 / √3 < {n√3}`. -/
theorem T_T_eq_three_mul_sub_two_of_odd {n : ℕ} (hn : n % 2 = 1) (hy : (T n) % 2 = 1)
    (hz : (T (T n)) % 2 = 1) :
    T (T n) = 3 * n - 2 ∧ 1 / Real.sqrt 3 < Int.fract ((n : ℝ) * Real.sqrt 3) := by
  have hpair := T_T_mem_pair hn hy
  rcases hpair with h1 | h2
  · exfalso
    rw [h1] at hz
    have := three_mul_sub_one_even hn
    omega
  · exact ⟨h2, (T_T_eq_three_mul_sub_two_iff hn hy).mp h2⟩

end FloorRoot3Map
