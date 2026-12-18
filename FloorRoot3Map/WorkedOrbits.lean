/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.Defs
public import FloorRoot3Map.DescentSweep

import Mathlib.Tactic

/-!
# Worked Orbits, Small-Start Convergence (`n ≤ 40`), and Sibling Rounding Cycles

Pure-kernel Lean 4 verification of the explicit orbits and rounding comparisons in Sections 1–2
and Proposition 6(1)–(2) of *Structural Bounds and Evidence for the Floor-√3 Halving Map*:
- Worked `T`-orbits of `7` (`8` steps, peak `12`), `9` (`12` steps, peak `74`),
  `11` (`7` steps, peak `32`), `17` (`13` steps, peak `74`), `27` (`19` steps, peak `116`),
  and `31` (`89` steps: `47` odd, `42` even; peak `3,836` at step `36`; earliest drop below `31`
  at `27` on step `70`).
- Every integer `n ∈ [1, 40]` reaches `1` under `T`, with every `n ≠ 31` reaching `1` in at most
  `21` steps (neighbours `29, 30, 31, 32, 33` taking `12, 12, 89, 5, 21` steps).
- Companion floor-`√2` worked orbit from `11` (`11 → 15 → 21 → 29 → 41 → 57 → 80 → 40 → 20 → 10
  → … → 1`, `18` steps).
- Extra non-trivial cycles of the sibling rounding maps:
  - `T_ceil3` (OEIS A264789): four cycles with least members `1, 3, 19, 37` (lengths `2, 2, 18, 9`).
  - `T_round3`: two cycles with least members `1, 49` (lengths `2, 52`).
-/

@[expose] public section

namespace FloorRoot3Map

/-! ## Section 1: Pure-Kernel Trace, Strict Orbit, and Cycle Verifiers -/

/-- Pure-kernel verified evaluator for `T_ceil3 n`. -/
def Tceil3check (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then some (n / 2)
  else
    let y := (n * sqrt3Mul90) / scale90
    if y * y ≤ 3 * n * n ∧ 3 * n * n < (y + 1) * (y + 1) then some (y + 1) else none

/-- Pure-kernel verified evaluator for `T_round3 n`. -/
def Tround3check (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then some (n / 2)
  else
    let w := (2 * n * sqrt3Mul90) / scale90
    if w * w ≤ 12 * n * n ∧ 12 * n * n < (w + 1) * (w + 1) then some ((w + 1) / 2) else none

theorem Tceil3check_eq_some {n y : ℕ} (h : Tceil3check n = some y) : T_ceil3 n = y := by
  unfold Tceil3check at h
  unfold T_ceil3
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte, Option.some.injEq] at h ⊢
    exact h
  · simp only [he, ↓reduceIte] at h ⊢
    set z := (n * sqrt3Mul90) / scale90
    by_cases hbd : z * z ≤ 3 * n * n ∧ 3 * n * n < (z + 1) * (z + 1)
    · simp only [hbd, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      congr 1
      refine natSqrt_eq_of_bounds ?_ ?_
      · simpa [sq, mul_assoc] using hbd.1
      · simpa [sq, mul_assoc] using hbd.2
    · simp only [hbd, ↓reduceIte, reduceCtorEq] at h

theorem Tround3check_eq_some {n y : ℕ} (h : Tround3check n = some y) : T_round3 n = y := by
  unfold Tround3check at h
  unfold T_round3
  by_cases he : n % 2 = 0
  · simp only [he, ↓reduceIte, Option.some.injEq] at h ⊢
    exact h
  · simp only [he, ↓reduceIte] at h ⊢
    set w := (2 * n * sqrt3Mul90) / scale90
    by_cases hbd : w * w ≤ 12 * n * n ∧ 12 * n * n < (w + 1) * (w + 1)
    · simp only [hbd, and_self, ↓reduceIte, Option.some.injEq] at h
      subst h
      congr 2
      refine natSqrt_eq_of_bounds ?_ ?_
      · simpa [sq, mul_assoc] using hbd.1
      · simpa [sq, mul_assoc] using hbd.2
    · simp only [hbd, ↓reduceIte, reduceCtorEq] at h

/-- Pure-kernel verified `k`-fold iterate of `T`. -/
def TiterCheck : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | k + 1, x =>
    match stepFast x with
    | none => none
    | some y => TiterCheck k y

theorem TiterCheck_sound : ∀ k x y, TiterCheck k x = some y → T^[k] x = y := by
  intro k
  induction k with
  | zero =>
    intro x y h
    simpa [TiterCheck] using h
  | succ k ih =>
    intro x y h
    unfold TiterCheck at h
    cases hx : stepFast x with
    | none => simp [hx] at h
    | some z =>
      simp only [hx] at h
      rw [Function.iterate_succ_apply, stepFast_sound hx]
      exact ih z y h

/-- Verify that every consecutive pair `(x, y)` in a list satisfies `stepCheck x = some y`. -/
def checkTrace (stepCheck : ℕ → Option ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (stepCheck x == some y) && checkTrace stepCheck (y :: rest)

theorem checkTrace_sound {f : ℕ → ℕ} (stepCheck : ℕ → Option ℕ)
    (hsound : ∀ x y, stepCheck x = some y → f x = y) :
    ∀ {xs : List ℕ}, checkTrace stepCheck xs = true →
      ∀ (i : ℕ) (hi : i < xs.length), f^[i] (xs[0]'(by omega)) = xs[i] := by
  intro xs
  induction xs with
  | nil => intro _ i hi; simp at hi
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro _ i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; rfl
    | cons y rest' =>
      intro h i hi
      simp only [checkTrace, Bool.and_eq_true, beq_iff_eq] at h
      have hfx : f x = y := hsound x y h.1
      cases i with
      | zero => rfl
      | succ j =>
        have hj : j < (y :: rest').length := by simp at hi ⊢; omega
        have hrec := ih h.2 j hj
        change f^[j + 1] x = (y :: rest')[j]
        rw [Function.iterate_succ_apply, hfx]
        exact hrec

/-- Verify that `xs` is a valid cycle of `f`: nonempty, nodup, all `≥ 1`, and `xs ++ [xs[0]]`
is a valid forward trace. -/
def checkCycle (stepCheck : ℕ → Option ℕ) (xs : List ℕ) : Bool :=
  match xs with
  | [] => false
  | x0 :: _ =>
    xs.all (fun x => decide (1 ≤ x)) &&
    decide xs.Nodup &&
    checkTrace stepCheck (xs ++ [x0])

theorem isCycle_of_checkCycle {f : ℕ → ℕ} (stepCheck : ℕ → Option ℕ)
    (hsound : ∀ x y, stepCheck x = some y → f x = y)
    {xs : List ℕ} (hchk : checkCycle stepCheck xs = true) :
    IsCycle f xs.toFinset ∧ xs.toFinset.card = xs.length := by
  cases xs with
  | nil => simp [checkCycle] at hchk
  | cons x0 rest =>
    dsimp only [checkCycle] at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hpos, hnodup⟩, htrace⟩
    set L := x0 :: rest
    have htr := checkTrace_sound stepCheck hsound htrace
    have h0_eq : (L ++ [x0])[0]'(by simp) = x0 := rfl
    have hiter_lt : ∀ i (hi : i < L.length), f^[i] x0 = L[i] := by
      intro i hi
      have h1 := htr i (by simp; omega)
      rw [h0_eq, List.getElem_append_left hi] at h1
      exact h1
    have hiter_wrap : f^[L.length] x0 = x0 := by
      have h1 := htr L.length (by simp)
      rw [h0_eq] at h1
      have hlast : (L ++ [x0])[L.length]'(by simp) = x0 := by simp
      rw [hlast] at h1
      exact h1
    have hstep_idx :
        ∀ i (hi : i < L.length), f L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ (by simp [L])) := by
      intro i hi
      have hsucc : f L[i] = f^[i + 1] x0 := by
        rw [← hiter_lt i hi, ← Function.iterate_succ_apply' f i x0]
      rw [hsucc]
      by_cases hlast : i + 1 = L.length
      · have hwrap : f^[i + 1] x0 = x0 := by rw [hlast, hiter_wrap]
        have hmod : (i + 1) % L.length = 0 := by rw [hlast, Nat.mod_self]
        rw [hwrap]
        simp only [hmod]
        rfl
      · have hlt : i + 1 < L.length := by omega
        have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod]
        exact hiter_lt (i + 1) hlt
    have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnodup
    refine ⟨⟨⟨x0, List.mem_toFinset.mpr (by simp [L])⟩, ?_, ?_, ?_⟩, hcard⟩
    · intro x hx
      exact hpos x (List.mem_toFinset.mp hx)
    · intro x hx
      have hmem : x ∈ L := List.mem_toFinset.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      rw [hstep_idx i hi]
      exact List.mem_toFinset.mpr (List.getElem_mem _)
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
      by_cases hij : i ≤ j
      · refine ⟨j - i, ?_⟩
        rw [← hiter_lt i hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij]
        exact hiter_lt j hj
      · refine ⟨L.length - i + j, ?_⟩
        rw [← hiter_lt i hi, ← Function.iterate_add_apply]
        have heq : L.length - i + j + i = j + L.length := by omega
        rw [heq, Function.iterate_add_apply, hiter_wrap]
        exact hiter_lt j hj

/-! ### Strict Pure-Kernel Orbit Verifier (Zero Lazy Thunk Buildup) -/

/-- Strict pure-kernel verifier checking that `x` hits `1` at exact step `rem` (never earlier),
remains `≤ peak` at every step `0..rem`, attains `peak` (starting from `hitPeak`), and executes
exactly `remOdds` odd steps. Every parameter is forced eagerly at every step. -/
def verifyOrbit : ℕ → ℕ → ℕ → Bool → ℕ → Bool
  | 0, x, peak, hitPeak, remOdds =>
    (x == 1) && Nat.ble x peak && (hitPeak || (x == peak)) && (remOdds == 0)
  | rem + 1, x, peak, hitPeak, remOdds =>
    if x == 1 then false
    else if Nat.ble x peak then
      match stepFast x with
      | none => false
      | some y =>
        let odd := x % 2 == 1
        if odd then
          match remOdds with
          | 0 => false
          | remOdds' + 1 =>
            if hitPeak then verifyOrbit rem y peak true remOdds'
            else verifyOrbit rem y peak (x == peak) remOdds'
        else
          if hitPeak then verifyOrbit rem y peak true remOdds
          else verifyOrbit rem y peak (x == peak) remOdds
    else false

private lemma filter_range_succ_shift (P : ℕ → Prop) [DecidablePred P] (m : ℕ) :
    ((Finset.range (m + 1)).filter P).card =
      (if P 0 then 1 else 0) + ((Finset.range m).filter (fun i => P (i + 1))).card := by
  have hdisj : Disjoint ({0} : Finset ℕ) ((Finset.range m).image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_singleton] at ha
    simp only [Finset.mem_image] at hb
    rcases hb with ⟨k, _, hk⟩
    omega
  have hunion : Finset.range (m + 1) = {0} ∪ (Finset.range m).image (· + 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    constructor
    · intro hk
      cases k with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨k, by omega, rfl⟩
    · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
  rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · by_cases h0 : P 0 <;> simp [Finset.filter_singleton, h0]
  · rw [Finset.filter_image]
    exact Finset.card_image_of_injective _ (fun _ _ h => by omega)

theorem verifyOrbit_sound :
    ∀ rem x peak hitPeak remOdds,
      verifyOrbit rem x peak hitPeak remOdds = true →
      T^[rem] x = 1 ∧
      (∀ i < rem, T^[i] x ≠ 1) ∧
      (∀ i ≤ rem, T^[i] x ≤ peak) ∧
      (hitPeak = true ∨ ∃ i ≤ rem, T^[i] x = peak) ∧
      ((Finset.range rem).filter (fun i => (T^[i] x) % 2 = 1)).card = remOdds := by
  intro rem
  induction rem with
  | zero =>
    intro x peak hitPeak remOdds h
    simp only [verifyOrbit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hx1, hle⟩, hhit⟩, hodds⟩
    have hx_le : x ≤ peak := Nat.le_of_ble_eq_true hle
    refine ⟨by simpa using hx1, fun _ hi => by omega, ?_, ?_, by simp [hodds]⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0; simpa using hx_le
    · rcases hhit with hp | heq
      · exact Or.inl hp
      · exact Or.inr ⟨0, le_refl 0, heq⟩
  | succ rem ih =>
    intro x peak hitPeak remOdds h
    unfold verifyOrbit at h
    cases hx1 : (x == 1) with
    | true => simp [hx1] at h
    | false =>
      have hx_ne : x ≠ 1 := by intro heq; simp [heq] at hx1
      simp only [hx1, Bool.false_eq_true, ↓reduceIte] at h
      cases hle : Nat.ble x peak with
      | false => simp [hle] at h
      | true =>
        have hx_le : x ≤ peak := Nat.le_of_ble_eq_true hle
        simp only [hle, ↓reduceIte] at h
        cases hst : stepFast x with
        | none => simp [hst] at h
        | some y =>
          have hTx : T x = y := stepFast_sound hst
          simp only [hst] at h
          have hcard_shift :
              ((Finset.range (rem + 1)).filter (fun i => (T^[i] x) % 2 = 1)).card =
                (if x % 2 = 1 then 1 else 0) +
                  ((Finset.range rem).filter (fun i => (T^[i] y) % 2 = 1)).card := by
            rw [filter_range_succ_shift]
            congr 1
            congr 1
            ext i
            simp [Function.iterate_succ_apply, hTx]
          have combine :
              ∀ (b : Bool) (o' : ℕ),
                (b = true → hitPeak = true ∨ x = peak) →
                verifyOrbit rem y peak b o' = true →
                T^[rem + 1] x = 1 ∧
                (∀ i < rem + 1, T^[i] x ≠ 1) ∧
                (∀ i ≤ rem + 1, T^[i] x ≤ peak) ∧
                (hitPeak = true ∨ ∃ i ≤ rem + 1, T^[i] x = peak) ∧
                ((Finset.range rem).filter (fun i => (T^[i] y) % 2 = 1)).card = o' := by
            intro b o' hb hrec
            obtain ⟨hhit, hmin, hmax, hpeak, hodds⟩ := ih y peak b o' hrec
            refine ⟨?_, ?_, ?_, ?_, hodds⟩
            · rw [Function.iterate_succ_apply, hTx]; exact hhit
            · intro i hi
              cases i with
              | zero => simpa using hx_ne
              | succ j => rw [Function.iterate_succ_apply, hTx]; exact hmin j (by omega)
            · intro i hi
              cases i with
              | zero => simpa using hx_le
              | succ j => rw [Function.iterate_succ_apply, hTx]; exact hmax j (by omega)
            · rcases hpeak with hbtrue | ⟨j, hj, heq⟩
              · rcases hb hbtrue with hh | hxpeak
                · exact Or.inl hh
                · exact Or.inr ⟨0, Nat.zero_le _, hxpeak⟩
              · exact Or.inr ⟨j + 1, by omega, by rw [Function.iterate_succ_apply, hTx]; exact heq⟩
          cases hodd : (x % 2 == 1) with
          | true =>
            have hodd_eq : x % 2 = 1 := beq_iff_eq.mp hodd
            simp only [hodd, ↓reduceIte] at h
            cases remOdds with
            | zero => cases h
            | succ remOdds' =>
              dsimp only at h
              cases hhp : hitPeak with
              | true =>
                simp only [hhp, ↓reduceIte] at h
                obtain ⟨h1, h2, h3, h4, h5⟩ := combine true remOdds' (fun _ => Or.inl hhp) h
                exact ⟨h1, h2, h3, hhp ▸ h4, by rw [hcard_shift, h5]; simp only [hodd_eq, ↓reduceIte]; omega⟩
              | false =>
                simp only [hhp, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨h1, h2, h3, h4, h5⟩ :=
                  combine (x == peak) remOdds' (fun hb => Or.inr (beq_iff_eq.mp hb)) h
                exact ⟨h1, h2, h3, hhp ▸ h4, by rw [hcard_shift, h5]; simp only [hodd_eq, ↓reduceIte]; omega⟩
          | false =>
            have hodd_ne : x % 2 ≠ 1 := by intro heq; simp [heq] at hodd
            simp only [hodd, Bool.false_eq_true, ↓reduceIte] at h
            cases hhp : hitPeak with
            | true =>
              simp only [hhp, ↓reduceIte] at h
              obtain ⟨h1, h2, h3, h4, h5⟩ := combine true remOdds (fun _ => Or.inl hhp) h
              exact ⟨h1, h2, h3, hhp ▸ h4, by rw [hcard_shift, h5]; simp only [hodd_ne, ↓reduceIte]; omega⟩
            | false =>
              simp only [hhp, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨h1, h2, h3, h4, h5⟩ :=
                combine (x == peak) remOdds (fun hb => Or.inr (beq_iff_eq.mp hb)) h
              exact ⟨h1, h2, h3, hhp ▸ h4, by rw [hcard_shift, h5]; simp only [hodd_ne, ↓reduceIte]; omega⟩

/-- Strict segment verifier for decomposing long orbits (e.g. `31` into `36 + 34 + 19 = 89` steps):
verifies `T^[rem] x = endVal`, `∀ i < rem, T^[i] x ≠ 1`, `∀ i ≤ rem, T^[i] x ≤ peak`, and exact
odd-step count `remOdds` over `[0, rem)`. -/
def verifySegment : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, endVal, peak, remOdds => (x == endVal) && Nat.ble x peak && (remOdds == 0)
  | rem + 1, x, endVal, peak, remOdds =>
    if x == 1 then false
    else if Nat.ble x peak then
      match stepFast x with
      | none => false
      | some y =>
        if x % 2 == 1 then
          match remOdds with
          | 0 => false
          | remOdds' + 1 => verifySegment rem y endVal peak remOdds'
        else
          verifySegment rem y endVal peak remOdds
    else false

theorem verifySegment_sound :
    ∀ rem x endVal peak remOdds,
      verifySegment rem x endVal peak remOdds = true →
      T^[rem] x = endVal ∧
      (∀ i < rem, T^[i] x ≠ 1) ∧
      (∀ i ≤ rem, T^[i] x ≤ peak) ∧
      ((Finset.range rem).filter (fun i => (T^[i] x) % 2 = 1)).card = remOdds := by
  intro rem
  induction rem with
  | zero =>
    intro x endVal peak remOdds h
    simp only [verifySegment, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨heq, hle⟩, hodds⟩
    have hx_le : x ≤ peak := Nat.le_of_ble_eq_true hle
    refine ⟨by simpa using heq, fun _ hi => by omega, ?_, by simp [hodds]⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simpa using hx_le
  | succ rem ih =>
    intro x endVal peak remOdds h
    unfold verifySegment at h
    cases hx1 : (x == 1) with
    | true => simp [hx1] at h
    | false =>
      have hx_ne : x ≠ 1 := by intro heq; simp [heq] at hx1
      simp only [hx1, Bool.false_eq_true, ↓reduceIte] at h
      cases hle : Nat.ble x peak with
      | false => simp [hle] at h
      | true =>
        have hx_le : x ≤ peak := Nat.le_of_ble_eq_true hle
        simp only [hle, ↓reduceIte] at h
        cases hst : stepFast x with
        | none => simp [hst] at h
        | some y =>
          have hTx : T x = y := stepFast_sound hst
          simp only [hst] at h
          have hcard_shift :
              ((Finset.range (rem + 1)).filter (fun i => (T^[i] x) % 2 = 1)).card =
                (if x % 2 = 1 then 1 else 0) +
                  ((Finset.range rem).filter (fun i => (T^[i] y) % 2 = 1)).card := by
            rw [filter_range_succ_shift]
            congr 1; congr 1; ext i; simp [Function.iterate_succ_apply, hTx]
          cases hodd : (x % 2 == 1) with
          | true =>
            have hodd_eq : x % 2 = 1 := beq_iff_eq.mp hodd
            simp only [hodd, ↓reduceIte] at h
            cases remOdds with
            | zero => cases h
            | succ remOdds' =>
              dsimp only at h
              obtain ⟨hend, hmin, hmax, hodds⟩ := ih y endVal peak remOdds' h
              refine ⟨by rw [Function.iterate_succ_apply, hTx]; exact hend, ?_, ?_, ?_⟩
              · intro i hi
                cases i with
                | zero => simpa using hx_ne
                | succ j => rw [Function.iterate_succ_apply, hTx]; exact hmin j (by omega)
              · intro i hi
                cases i with
                | zero => simpa using hx_le
                | succ j => rw [Function.iterate_succ_apply, hTx]; exact hmax j (by omega)
              · rw [hcard_shift, hodds]; simp only [hodd_eq, ↓reduceIte]; omega
          | false =>
            have hodd_ne : x % 2 ≠ 1 := by intro heq; simp [heq] at hodd
            simp only [hodd, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨hend, hmin, hmax, hodds⟩ := ih y endVal peak remOdds h
            refine ⟨by rw [Function.iterate_succ_apply, hTx]; exact hend, ?_, ?_, ?_⟩
            · intro i hi
              cases i with
              | zero => simpa using hx_ne
              | succ j => rw [Function.iterate_succ_apply, hTx]; exact hmin j (by omega)
            · intro i hi
              cases i with
              | zero => simpa using hx_le
              | succ j => rw [Function.iterate_succ_apply, hTx]; exact hmax j (by omega)
            · rw [hcard_shift, hodds]; simp only [hodd_ne, ↓reduceIte]; omega

private lemma filter_range_add (P : ℕ → Prop) [DecidablePred P] (a b : ℕ) :
    ((Finset.range (a + b)).filter P).card =
      ((Finset.range a).filter P).card +
        ((Finset.range b).filter (fun i => P (a + i))).card := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Finset.range_add_one, Finset.filter_insert,
        Finset.range_add_one, Finset.filter_insert]
    have hnot1 : a + b ∉ (Finset.range (a + b)).filter P := by simp
    have hnot2 : b ∉ (Finset.range b).filter (fun i => P (a + i)) := by simp
    by_cases hp : P (a + b)
    · simp only [hp, ↓reduceIte, Finset.card_insert_of_notMem hnot1,
        Finset.card_insert_of_notMem hnot2, ih]
      omega
    · simp only [hp, ↓reduceIte, ih]

private theorem segment_append {x y z a b peak oa ob : ℕ}
    (ha : T^[a] x = y ∧ (∀ i < a, T^[i] x ≠ 1) ∧ (∀ i ≤ a, T^[i] x ≤ peak) ∧
      ((Finset.range a).filter (fun i => (T^[i] x) % 2 = 1)).card = oa)
    (hb : T^[b] y = z ∧ (∀ i < b, T^[i] y ≠ 1) ∧ (∀ i ≤ b, T^[i] y ≤ peak) ∧
      ((Finset.range b).filter (fun i => (T^[i] y) % 2 = 1)).card = ob) :
    T^[a + b] x = z ∧ (∀ i < a + b, T^[i] x ≠ 1) ∧ (∀ i ≤ a + b, T^[i] x ≤ peak) ∧
      ((Finset.range (a + b)).filter (fun i => (T^[i] x) % 2 = 1)).card = oa + ob := by
  rcases ha with ⟨hay, hne1, hle1, ho1⟩
  rcases hb with ⟨hbz, hne2, hle2, ho2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_comm a b, Function.iterate_add_apply, hay, hbz]
  · intro i hi
    by_cases hia : i < a
    · exact hne1 i hia
    · have heq : T^[i] x = T^[i - a] y := by
        rw [← hay, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [heq]; exact hne2 (i - a) (by omega)
  · intro i hi
    by_cases hia : i ≤ a
    · exact hle1 i hia
    · have heq : T^[i] x = T^[i - a] y := by
        rw [← hay, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      rw [heq]; exact hle2 (i - a) (by omega)
  · rw [filter_range_add, ho1]
    have hshift : ((Finset.range b).filter (fun i => (T^[a + i] x) % 2 = 1)).card =
        ((Finset.range b).filter (fun i => (T^[i] y) % 2 = 1)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have : T^[a + i] x = T^[i] y := by rw [add_comm a i, Function.iterate_add_apply, hay]
      rw [this]
    rw [hshift, ho2]

/-- Strict pure-kernel verifier checking that `x` reaches `1` within at most `fuel` steps of `T`. -/
def reachesOneFast : ℕ → ℕ → Bool
  | 0, x => x == 1
  | fuel + 1, x =>
    if x == 1 then true
    else
      match stepFast x with
      | none => false
      | some y => reachesOneFast fuel y

theorem reachesOneFast_sound :
    ∀ fuel x, reachesOneFast fuel x = true → ∃ r ≤ fuel, T^[r] x = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro x h
    exact ⟨0, le_refl 0, by simpa [reachesOneFast] using h⟩
  | succ fuel ih =>
    intro x h
    unfold reachesOneFast at h
    cases hx1 : (x == 1) with
    | true => exact ⟨0, Nat.zero_le _, by simpa using beq_iff_eq.mp hx1⟩
    | false =>
      simp only [hx1, Bool.false_eq_true, ↓reduceIte] at h
      cases hst : stepFast x with
      | none => simp [hst] at h
      | some y =>
        simp only [hst] at h
        obtain ⟨r, hr, hhit⟩ := ih y h
        refine ⟨r + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply, stepFast_sound hst]
        exact hhit

/-- Strict first-descent verifier: checks that `T^[rem] x = finalVal < target` and
`T^[i] x ≥ target` for every `i < rem`. -/
def verifyFirstBelow (target finalVal : ℕ) : ℕ → ℕ → Bool
  | 0, x => (x == finalVal) && Nat.ble (x + 1) target
  | rem + 1, x =>
    if Nat.ble (x + 1) target then false
    else
      match stepFast x with
      | none => false
      | some y => verifyFirstBelow target finalVal rem y

theorem verifyFirstBelow_sound (target finalVal : ℕ) :
    ∀ rem x, verifyFirstBelow target finalVal rem x = true →
      T^[rem] x = finalVal ∧ finalVal < target ∧ (∀ i < rem, target ≤ T^[i] x) := by
  intro rem
  induction rem with
  | zero =>
    intro x h
    simp only [verifyFirstBelow, Bool.and_eq_true, beq_iff_eq] at h
    have hle : x + 1 ≤ target := Nat.le_of_ble_eq_true h.2
    exact ⟨by simpa using h.1, by omega, fun _ hi => by omega⟩
  | succ rem ih =>
    intro x h
    unfold verifyFirstBelow at h
    cases hlt : Nat.ble (x + 1) target with
    | true => simp [hlt] at h
    | false =>
      have hge : target ≤ x := by
        by_contra hnot
        have : Nat.ble (x + 1) target = true := Nat.ble_eq_true_of_le (by omega)
        rw [hlt] at this; cases this
      simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
      cases hst : stepFast x with
      | none => simp [hst] at h
      | some y =>
        simp only [hst] at h
        have hTx : T x = y := stepFast_sound hst
        obtain ⟨hhit, hval_lt, hprev⟩ := ih y h
        refine ⟨by rw [Function.iterate_succ_apply, hTx]; exact hhit, hval_lt, ?_⟩
        intro i hi
        cases i with
        | zero => simpa using hge
        | succ j => rw [Function.iterate_succ_apply, hTx]; exact hprev j (by omega)

/-! ## Section 2: Worked Orbits (`7, 9, 11, 17, 27, 31`) and All `n ∈ [1, 40]` -/

/-- Worked orbit of `7`: `7 → 12 → 6 → 3 → 5 → 8 → 4 → 2 → 1` (`8` steps: `3` odd, `5` even;
peak `12` at step `1`). -/
theorem worked_orbit_7 :
    let xs := [7, 12, 6, 3, 5, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 7 = xs[i]) ∧
    T^[8] 7 = 1 ∧ (∀ i < 8, T^[i] 7 ≠ 1) ∧
    (∀ i ≤ 8, T^[i] 7 ≤ 12) ∧ T^[1] 7 = 12 ∧
    ((Finset.range 8).filter (fun i => (T^[i] 7) % 2 = 1)).card = 3 := by
  have htr := checkTrace_sound Tcheck (fun _ _ => Tcheck_eq_some)
    (xs := [7, 12, 6, 3, 5, 8, 4, 2, 1]) (by decide)
  obtain ⟨hhit, hmin, hmax, _, hodds⟩ :=
    verifyOrbit_sound 8 7 12 false 3 (by decide)
  exact ⟨htr, hhit, hmin, hmax, htr 1 (by decide), hodds⟩

/-- Worked orbit of `11`: `11 → 19 → 32 → 16 → 8 → 4 → 2 → 1` (`7` steps: `2` odd, `5` even;
peak `32 = 3 * 11 - 1` at step `2`). -/
theorem worked_orbit_11 :
    let xs := [11, 19, 32, 16, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 11 = xs[i]) ∧
    T^[7] 11 = 1 ∧ (∀ i < 7, T^[i] 11 ≠ 1) ∧
    (∀ i ≤ 7, T^[i] 11 ≤ 32) ∧ T^[2] 11 = 32 ∧
    ((Finset.range 7).filter (fun i => (T^[i] 11) % 2 = 1)).card = 2 := by
  have htr := checkTrace_sound Tcheck (fun _ _ => Tcheck_eq_some)
    (xs := [11, 19, 32, 16, 8, 4, 2, 1]) (by decide)
  obtain ⟨hhit, hmin, hmax, _, hodds⟩ :=
    verifyOrbit_sound 7 11 32 false 2 (by decide)
  exact ⟨htr, hhit, hmin, hmax, htr 2 (by decide), hodds⟩

/-- Worked orbit of `9`: `9 → 15 → 25 → 43 → 74 → 37 → 64 → 32 → 16 → 8 → 4 → 2 → 1`
(`12` steps: `5` odd, `7` even; peak `74` at step `4`). -/
theorem worked_orbit_9 :
    let xs := [9, 15, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 9 = xs[i]) ∧
    T^[12] 9 = 1 ∧ (∀ i < 12, T^[i] 9 ≠ 1) ∧
    (∀ i ≤ 12, T^[i] 9 ≤ 74) ∧ T^[4] 9 = 74 ∧
    ((Finset.range 12).filter (fun i => (T^[i] 9) % 2 = 1)).card = 5 := by
  have htr := checkTrace_sound Tcheck (fun _ _ => Tcheck_eq_some)
    (xs := [9, 15, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1]) (by decide)
  obtain ⟨hhit, hmin, hmax, _, hodds⟩ :=
    verifyOrbit_sound 12 9 74 false 5 (by decide)
  exact ⟨htr, hhit, hmin, hmax, htr 4 (by decide), hodds⟩

/-- Worked orbit of `17`: `17 → 29 → 50 → 25 → 43 → 74 → 37 → 64 → 32 → 16 → 8 → 4 → 2 → 1`
(`13` steps, peak `74` at step `5`). -/
theorem worked_orbit_17 :
    let xs := [17, 29, 50, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), T^[i] 17 = xs[i]) ∧
    T^[13] 17 = 1 ∧ (∀ i < 13, T^[i] 17 ≠ 1) ∧
    (∀ i ≤ 13, T^[i] 17 ≤ 74) ∧ T^[5] 17 = 74 := by
  have htr := checkTrace_sound Tcheck (fun _ _ => Tcheck_eq_some)
    (xs := [17, 29, 50, 25, 43, 74, 37, 64, 32, 16, 8, 4, 2, 1]) (by decide)
  obtain ⟨hhit, hmin, hmax, _, _⟩ :=
    verifyOrbit_sound 13 17 74 false 5 (by decide)
  exact ⟨htr, hhit, hmin, hmax, htr 5 (by decide)⟩

/-- Worked orbit of `27`: reaches `1` in `19` steps with peak `116`. -/
theorem worked_orbit_27 :
    T^[19] 27 = 1 ∧ (∀ i < 19, T^[i] 27 ≠ 1) ∧
    (∀ i ≤ 19, T^[i] 27 ≤ 116) ∧ (∃ i ≤ 19, T^[i] 27 = 116) := by
  obtain ⟨hhit, hmin, hmax, hpeak, _⟩ :=
    verifyOrbit_sound 19 27 116 false 8 (by decide)
  rcases hpeak with hf | hex
  · cases hf
  · exact ⟨hhit, hmin, hmax, hex⟩

/-- Worked orbit of `31`: `89` steps (`47` odd, `42` even), peak `3,836` at step `36`,
earliest drop below `31` at `27` on step `70`. -/
theorem worked_orbit_31 :
    T^[89] 31 = 1 ∧ (∀ i < 89, T^[i] 31 ≠ 1) ∧
    (∀ i ≤ 89, T^[i] 31 ≤ 3836) ∧ T^[36] 31 = 3836 ∧
    T^[70] 31 = 27 ∧ (∀ i < 70, 31 ≤ T^[i] 31) ∧
    ((Finset.range 89).filter (fun i => (T^[i] 31) % 2 = 1)).card = 47 := by
  have hseg1 := verifySegment_sound 36 31 3836 3836 24 (by decide)
  have hseg2 := verifySegment_sound 34 3836 27 3836 15 (by decide)
  have hseg3 := verifySegment_sound 19 27 1 3836 8 (by decide)
  have hseg12 := segment_append hseg1 hseg2
  obtain ⟨hhit, hmin, hmax, hodds⟩ := segment_append hseg12 hseg3
  obtain ⟨h70, _, hge70⟩ := verifyFirstBelow_sound 31 27 70 31 (by decide)
  exact ⟨hhit, hmin, hmax, hseg1.1, h70, hge70, hodds⟩

/-- Every `n ∈ [1, 40]` reaches `1` under `T`; every `n ∈ [1, 40] \ {31}` needs at most `21`
steps, and neighbours `29, 30, 31, 32, 33` need exactly `12, 12, 89, 5, 21` steps. -/
theorem small_starts_le_40 :
    (∀ n, 1 ≤ n → n ≤ 40 → n ≠ 31 → ∃ r ≤ 21, T^[r] n = 1) ∧
    (T^[12] 29 = 1 ∧ ∀ i < 12, T^[i] 29 ≠ 1) ∧
    (T^[12] 30 = 1 ∧ ∀ i < 12, T^[i] 30 ≠ 1) ∧
    (T^[89] 31 = 1 ∧ ∀ i < 89, T^[i] 31 ≠ 1) ∧
    (T^[5] 32 = 1 ∧ ∀ i < 5, T^[i] 32 ≠ 1) ∧
    (T^[21] 33 = 1 ∧ ∀ i < 21, T^[i] 33 ≠ 1) := by
  have hall : ∀ n ∈ Finset.Icc 1 40, n ≠ 31 → reachesOneFast 21 n = true := by decide
  have h29 := verifyOrbit_sound 12 29 74 false 4 (by decide)
  have h30 := verifyOrbit_sound 12 30 74 false 4 (by decide)
  have h32 := verifyOrbit_sound 5 32 32 false 0 (by decide)
  have h33 := verifyOrbit_sound 21 33 98 false 9 (by decide)
  refine ⟨?_, ⟨h29.1, h29.2.1⟩, ⟨h30.1, h30.2.1⟩, ⟨worked_orbit_31.1, worked_orbit_31.2.1⟩,
    ⟨h32.1, h32.2.1⟩, ⟨h33.1, h33.2.1⟩⟩
  intro n hn1 hn40 hne31
  exact reachesOneFast_sound 21 n (hall n (Finset.mem_Icc.mpr ⟨hn1, hn40⟩) hne31)

/-! ## Section 3: Companion Floor-`√2` Orbit from `11` and Sibling Rounding Cycles -/

/-- Worked orbit of `11` under the companion floor-`√2` map `F`:
`11 → 15 → 21 → 29 → 41 → 57 → 80 → 40 → 20 → 10 → 5 → 7 → 9 → 12 → 6 → 3 → 4 → 2 → 1`. -/
theorem companion_F_orbit_11 :
    let xs := [11, 15, 21, 29, 41, 57, 80, 40, 20, 10, 5, 7, 9, 12, 6, 3, 4, 2, 1]
    (∀ (i : ℕ) (hi : i < xs.length), F^[i] 11 = xs[i]) ∧
    F^[9] 11 = 10 ∧ F^[18] 11 = 1 := by
  have htr := checkTrace_sound Fcheck (fun _ _ => Fcheck_eq_some)
    (xs := [11, 15, 21, 29, 41, 57, 80, 40, 20, 10, 5, 7, 9, 12, 6, 3, 4, 2, 1]) (by decide)
  exact ⟨htr, htr 9 (by decide), htr 18 (by decide)⟩

/-- Four certified cycles of the sibling ceiling-`√3` map (`T_ceil3`, OEIS A264789) with
least members `1, 3, 19, 37` and lengths `2, 2, 18, 9`; `Tceil3_le_200_enters_four_cycles`
proves that every start `1 ≤ n ≤ 200` enters one of these four cycles (exhaustiveness is
certified on `1..200`, not globally). -/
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
  have h1 := isCycle_of_checkCycle Tceil3check (fun _ _ => Tceil3check_eq_some)
    (xs := [1, 2]) (by decide)
  have h3 := isCycle_of_checkCycle Tceil3check (fun _ _ => Tceil3check_eq_some)
    (xs := [3, 6]) (by decide)
  have h19 := isCycle_of_checkCycle Tceil3check (fun _ _ => Tceil3check_eq_some)
    (xs := [19, 33, 58, 29, 51, 89, 155, 269, 466, 233, 404, 202, 101, 175, 304, 152, 76, 38])
    (by decide)
  have h37 := isCycle_of_checkCycle Tceil3check (fun _ _ => Tceil3check_eq_some)
    (xs := [37, 65, 113, 196, 98, 49, 85, 148, 74]) (by decide)
  exact ⟨⟨h1.1, h1.2, by decide⟩, ⟨h3.1, h3.2, by decide⟩,
    ⟨h19.1, h19.2, by decide⟩, ⟨h37.1, h37.2, by decide⟩⟩

/-- Two certified cycles of the sibling round-to-nearest-`√3` map (`T_round3`) with least
members `1, 49` and lengths `2, 52`; `Tround3_le_200_enters_two_cycles` proves that every start
`1 ≤ n ≤ 200` enters one of these two cycles (exhaustiveness is certified on `1..200`, not
globally). -/
theorem sibling_round3_cycles :
    let r1 : List ℕ := [1, 2]
    let r49 : List ℕ :=
      [49, 85, 147, 255, 442, 221, 383, 663, 1148, 574, 287, 497, 861, 1491, 2582, 1291, 2236,
       1118, 559, 968, 484, 242, 121, 210, 105, 182, 91, 158, 79, 137, 237, 410, 205, 355, 615,
       1065, 1845, 3196, 1598, 799, 1384, 692, 346, 173, 300, 150, 75, 130, 65, 113, 196, 98]
    (IsCycle T_round3 r1.toFinset ∧ r1.toFinset.card = 2 ∧ ∀ x ∈ r1.toFinset, 1 ≤ x) ∧
    (IsCycle T_round3 r49.toFinset ∧ r49.toFinset.card = 52 ∧ ∀ x ∈ r49.toFinset, 49 ≤ x) := by
  have h1 := isCycle_of_checkCycle Tround3check (fun _ _ => Tround3check_eq_some)
    (xs := [1, 2]) (by decide)
  have h49 := isCycle_of_checkCycle Tround3check (fun _ _ => Tround3check_eq_some)
    (xs := [49, 85, 147, 255, 442, 221, 383, 663, 1148, 574, 287, 497, 861, 1491, 2582, 1291, 2236,
       1118, 559, 968, 484, 242, 121, 210, 105, 182, 91, 158, 79, 137, 237, 410, 205, 355, 615,
       1065, 1845, 3196, 1598, 799, 1384, 692, 346, 173, 300, 150, 75, 130, 65, 113, 196, 98])
    (by decide)
  exact ⟨⟨h1.1, h1.2, by decide⟩, ⟨h49.1, h49.2, by decide⟩⟩

end FloorRoot3Map
