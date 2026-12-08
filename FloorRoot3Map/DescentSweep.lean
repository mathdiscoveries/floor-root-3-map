/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.Defs

import Mathlib.Tactic

/-!
# Pure-Kernel Exhaustive Descent Sweep (`n ≤ 29,697`)

Proves unconditionally inside the pure Lean 4 kernel (zero `native_decide`, zero `set_option`,
zero external axioms) that every integer `n ∈ [1, 29,697]` reaches `1` under `T`.

Because Proposition 5 combined with the Farey convergent pair `(42/53, 485/612)` forces every
non-trivial cycle of length `L < 1,192` (in particular `L ≤ 400`) to have minimum element
`n_min ≤ 29,309 < 29,697`, this sweep closes the unconditional cycle exclusion (`L < 1,192`,
hence `L ≤ 400`) completely inside the Lean 4 kernel.

## Implementation note
To avoid well-founded `Nat.sqrt` reduction in the kernel, `stepFast` proposes the 90-bit
fixed-point approximation `y = (x * sqrt3Mul90) / scale90` and verifies the exact square
bracket `y * y ≤ 3 * x * x < (y + 1) * (y + 1)` using raw GMP-accelerated `Nat.ble`.
Four-step unrolling (`advance4`) keeps recursion depth `≤ 90` (covering up to `360` steps,
exceeding the observed maximum of `341` steps at `n = 21,537`), and a depth-9 binary tree
(`checkOddDescentPow2`) partitions all `14,848` odd starts in `[3, 29,697]` into `29` chunks
of `512` odd starts each.
-/

@[expose] public section

namespace FloorRoot3Map

/-! ## Section 1: Pure-Kernel GMP Descent Verifier and Soundness -/

/-- Single pure-kernel GMP-only step of `T`: returns `some (T x)` only when the exact square
bracket `y * y ≤ 3 * x * x < (y + 1) * (y + 1)` succeeds. -/
def stepFast (x : ℕ) : Option ℕ :=
  if x % 2 == 0 then some (x / 2)
  else
    let y := (x * sqrt3Mul90) / scale90
    let x3 := 3 * x * x
    if Nat.ble (y * y) x3 && Nat.ble (x3 + 1) ((y + 1) * (y + 1)) then some y else none

theorem stepFast_sound {x y : ℕ} (h : stepFast x = some y) : T x = y := by
  unfold stepFast at h
  by_cases he : x % 2 = 0
  · simp only [he, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    rw [T_even he, h]
  · have hbeq : (x % 2 == 0) = false := beq_false_of_ne he
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    set z := (x * sqrt3Mul90) / scale90
    set x3 := 3 * x * x
    by_cases hbd : (Nat.ble (z * z) x3 && Nat.ble (x3 + 1) ((z + 1) * (z + 1))) = true
    · simp only [hbd, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hbd
      have hlo : z * z ≤ x3 := Nat.le_of_ble_eq_true hbd.1
      have hhi : x3 + 1 ≤ (z + 1) * (z + 1) := Nat.le_of_ble_eq_true hbd.2
      rw [T_odd (by omega)]
      refine natSqrt_eq_of_bounds ?_ ?_
      · simpa [x3, sq, mul_assoc] using hlo
      · have : 3 * x ^ 2 = x3 := by simp [x3, sq, mul_assoc]
        omega
    · simp only [hbd, ↓reduceIte, reduceCtorEq] at h

/-- Advance up to `1` step of `T`, stopping immediately if `x < target`. -/
def advance1 (target x : ℕ) : Option ℕ :=
  if Nat.ble (x + 1) target then some x else stepFast x

theorem advance1_sound {target x y : ℕ} (h : advance1 target x = some y) :
    ∃ r : ℕ, T^[r] x = y := by
  unfold advance1 at h
  cases hlt : Nat.ble (x + 1) target with
  | true =>
    simp only [hlt, ↓reduceIte, Option.some.injEq] at h
    exact ⟨0, h⟩
  | false =>
    simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨1, stepFast_sound h⟩

/-- Advance up to `4` steps of `T`, stopping immediately upon dropping below `target`. -/
def advance4 (target x : ℕ) : Option ℕ :=
  match advance1 target x with
  | none => none
  | some x1 =>
    match advance1 target x1 with
    | none => none
    | some x2 =>
      match advance1 target x2 with
      | none => none
      | some x3 => advance1 target x3

theorem advance4_sound {target x y : ℕ} (h : advance4 target x = some y) :
    ∃ r : ℕ, T^[r] x = y := by
  unfold advance4 at h
  cases h1 : advance1 target x with
  | none => simp [h1] at h
  | some x1 =>
    simp only [h1] at h
    cases h2 : advance1 target x1 with
    | none => simp [h2] at h
    | some x2 =>
      simp only [h2] at h
      cases h3 : advance1 target x2 with
      | none => simp [h3] at h
      | some x3 =>
        simp only [h3] at h
        obtain ⟨r1, hr1⟩ := advance1_sound h1
        obtain ⟨r2, hr2⟩ := advance1_sound h2
        obtain ⟨r3, hr3⟩ := advance1_sound h3
        obtain ⟨r4, hr4⟩ := advance1_sound h
        refine ⟨r4 + (r3 + (r2 + r1)), ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_add_apply, hr1, hr2, hr3, hr4]

/-- Fueled descent checker: `fuel` ticks of up to `4` steps each. -/
def descendsFast (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.ble (x + 1) target
  | fuel + 1, x =>
    if Nat.ble (x + 1) target then true
    else
      match advance4 target x with
      | none => false
      | some y => descendsFast target fuel y

theorem descendsFast_sound (target : ℕ) :
    ∀ fuel x, descendsFast target fuel x = true → ∃ r : ℕ, T^[r] x < target := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    have hle : x + 1 ≤ target := Nat.le_of_ble_eq_true h
    exact ⟨0, by simp; omega⟩
  | succ fuel ih =>
    intro x h
    unfold descendsFast at h
    cases hlt : Nat.ble (x + 1) target with
    | true =>
      have hle : x + 1 ≤ target := Nat.le_of_ble_eq_true hlt
      exact ⟨0, by simp; omega⟩
    | false =>
      simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
      cases h4 : advance4 target x with
      | none => simp [h4] at h
      | some y =>
        simp only [h4] at h
        obtain ⟨r1, hr1⟩ := advance4_sound h4
        obtain ⟨r2, hr2⟩ := ih y h
        refine ⟨r2 + r1, ?_⟩
        rw [Function.iterate_add_apply, hr1]
        exact hr2

/-- Binary-tree verifier of depth `d` checking descent for all `2 ^ d` consecutive odd integers
`lo, lo + 2, …, lo + 2 * (2 ^ d - 1)` within `360` steps (`90` four-step ticks). -/
def checkOddDescentPow2 : ℕ → ℕ → Bool
  | 0, lo => descendsFast lo 90 lo
  | d + 1, lo => checkOddDescentPow2 d lo && checkOddDescentPow2 d (lo + 2 * 2 ^ d)

theorem checkOddDescentPow2_sound :
    ∀ d lo, checkOddDescentPow2 d lo = true →
      ∀ i < 2 ^ d, ∃ r : ℕ, T^[r] (lo + 2 * i) < lo + 2 * i := by
  intro d
  induction d with
  | zero =>
    intro lo h i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using descendsFast_sound lo 90 lo h
  | succ d ih =>
    intro lo h i hi
    simp only [checkOddDescentPow2, Bool.and_eq_true] at h
    by_cases hhalf : i < 2 ^ d
    · exact ih lo h.1 i hhalf
    · have hi' : i - 2 ^ d < 2 ^ d := by rw [pow_succ] at hi; omega
      have heq : lo + 2 * 2 ^ d + 2 * (i - 2 ^ d) = lo + 2 * i := by omega
      have hres := ih (lo + 2 * 2 ^ d) h.2 (i - 2 ^ d) hi'
      rwa [heq] at hres

/-! ## Section 2: 29 Chunks Covering All Odd Starts in `[3, 29,697]` -/

private theorem chunk_00 : checkOddDescentPow2 9 3 = true := by decide
private theorem chunk_01 : checkOddDescentPow2 9 1027 = true := by decide
private theorem chunk_02 : checkOddDescentPow2 9 2051 = true := by decide
private theorem chunk_03 : checkOddDescentPow2 9 3075 = true := by decide
private theorem chunk_04 : checkOddDescentPow2 9 4099 = true := by decide
private theorem chunk_05 : checkOddDescentPow2 9 5123 = true := by decide
private theorem chunk_06 : checkOddDescentPow2 9 6147 = true := by decide
private theorem chunk_07 : checkOddDescentPow2 9 7171 = true := by decide
private theorem chunk_08 : checkOddDescentPow2 9 8195 = true := by decide
private theorem chunk_09 : checkOddDescentPow2 9 9219 = true := by decide
private theorem chunk_10 : checkOddDescentPow2 9 10243 = true := by decide
private theorem chunk_11 : checkOddDescentPow2 9 11267 = true := by decide
private theorem chunk_12 : checkOddDescentPow2 9 12291 = true := by decide
private theorem chunk_13 : checkOddDescentPow2 9 13315 = true := by decide
private theorem chunk_14 : checkOddDescentPow2 9 14339 = true := by decide
private theorem chunk_15 : checkOddDescentPow2 9 15363 = true := by decide
private theorem chunk_16 : checkOddDescentPow2 9 16387 = true := by decide
private theorem chunk_17 : checkOddDescentPow2 9 17411 = true := by decide
private theorem chunk_18 : checkOddDescentPow2 9 18435 = true := by decide
private theorem chunk_19 : checkOddDescentPow2 9 19459 = true := by decide
private theorem chunk_20 : checkOddDescentPow2 9 20483 = true := by decide
private theorem chunk_21 : checkOddDescentPow2 9 21507 = true := by decide
private theorem chunk_22 : checkOddDescentPow2 9 22531 = true := by decide
private theorem chunk_23 : checkOddDescentPow2 9 23555 = true := by decide
private theorem chunk_24 : checkOddDescentPow2 9 24579 = true := by decide
private theorem chunk_25 : checkOddDescentPow2 9 25603 = true := by decide
private theorem chunk_26 : checkOddDescentPow2 9 26627 = true := by decide
private theorem chunk_27 : checkOddDescentPow2 9 27651 = true := by decide
private theorem chunk_28 : checkOddDescentPow2 9 28675 = true := by decide

private theorem chunk_all (k : ℕ) (hk : k < 29) :
    checkOddDescentPow2 9 (3 + 1024 * k) = true := by
  interval_cases k
  · exact chunk_00
  · exact chunk_01
  · exact chunk_02
  · exact chunk_03
  · exact chunk_04
  · exact chunk_05
  · exact chunk_06
  · exact chunk_07
  · exact chunk_08
  · exact chunk_09
  · exact chunk_10
  · exact chunk_11
  · exact chunk_12
  · exact chunk_13
  · exact chunk_14
  · exact chunk_15
  · exact chunk_16
  · exact chunk_17
  · exact chunk_18
  · exact chunk_19
  · exact chunk_20
  · exact chunk_21
  · exact chunk_22
  · exact chunk_23
  · exact chunk_24
  · exact chunk_25
  · exact chunk_26
  · exact chunk_27
  · exact chunk_28

/-- Every odd integer `n ∈ [3, 29,697]` strictly drops below `n` under forward iteration of `T`. -/
theorem odd_descends_le_29697 {n : ℕ} (hn3 : 3 ≤ n) (hn_le : n ≤ 29697) (hodd : n % 2 = 1) :
    ∃ r : ℕ, T^[r] n < n := by
  set k := (n - 3) / 1024
  set i := ((n - 3) % 1024) / 2
  have hk : k < 29 := by omega
  have hi : i < 2 ^ 9 := by omega
  have hdecomp : 3 + 1024 * k + 2 * i = n := by omega
  have hres := checkOddDescentPow2_sound 9 (3 + 1024 * k) (chunk_all k hk) i hi
  rwa [hdecomp] at hres

/-- **Unconditional local convergence (`n ≤ 29,697`):** every positive integer `n ∈ [1, 29,697]`
reaches `1` under `T`. -/
theorem reaches_one_le_29697 : ∀ n : ℕ, 1 ≤ n → n ≤ 29697 → ∃ r : ℕ, T^[r] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hnle
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · by_cases heven : n % 2 = 0
      · have hlt : n / 2 < n := by omega
        obtain ⟨r, hr⟩ := ih (n / 2) hlt (by omega) (by omega)
        refine ⟨r + 1, ?_⟩
        rw [Function.iterate_succ_apply, T_even heven, hr]
      · have hodd : n % 2 = 1 := by omega
        obtain ⟨s, hs_lt⟩ := odd_descends_le_29697 (by omega) hnle hodd
        have hpos : 1 ≤ T^[s] n := T_iterate_pos hn1 s
        obtain ⟨r, hr⟩ := ih (T^[s] n) hs_lt hpos (by omega)
        refine ⟨r + s, ?_⟩
        rw [Function.iterate_add_apply, hr]

/-- Immediate specialization to `n ≤ 29,309` (a sufficient certified upper bound on `n_min`
under Proposition 5 for any non-trivial cycle of length `L < 1,192`, and in particular `L ≤ 400`). -/
theorem reaches_one_le_29309 : ∀ n : ℕ, 1 ≤ n → n ≤ 29309 → ∃ r : ℕ, T^[r] n = 1 :=
  fun n hn1 hnle => reaches_one_le_29697 n hn1 (by omega)

end FloorRoot3Map
