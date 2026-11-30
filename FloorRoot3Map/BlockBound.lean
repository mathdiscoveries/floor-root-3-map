/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.DoubleOdd

import Mathlib.Tactic

/-!
# Theorem 3: At Most Four Consecutive `3v - 1` Blocks (`thm_block_bound`)

Formalizes Theorem 3 of *Structural Bounds and Evidence for the Floor-√3 Halving Map*:
define a `3v - 1` block at an odd integer `v` to be the three-step transition
`v ↦ T v ↦ 3v - 1 ↦ (3v - 1) / 2` occurring whenever `v` and `T v` are odd and `T (T v) = 3v - 1`.

1. **Exact linear scaling:** whenever `v` and `blockNext v = (3v - 1) / 2` both initiate
   `3v - 1` blocks, the shifted fractional part `d(v) = {v√3} - (√3 - 1)` lies in the open
   negative continuation window `(L, U) = (-2(√3 - 1)/3, 1 - 2/√3)` and satisfies
   `d(blockNext v) = (3 / 2) * d(v)`.
2. **Endpoint ratio bracket:** `L / U = 2 + 2 / √3` satisfies
   `(3 / 2) ^ 2 < 2 + 2 / √3 < (3 / 2) ^ 3` (equivalently `3 < 64` and `256 < 363`).
3. **Upper bound (`thm_block_bound`):** no orbit of `T` executes five consecutive `3v - 1` blocks.
4. **Sharpness & minimality:** `v₀ = 1793` attains four consecutive blocks
   (`1793 → 2689 → 4033 → 6049 → 9073`) and is the least odd start attaining four blocks;
   the least odd starts attaining `0, 1, 2, 3, 4` blocks are `1, 3, 17, 241, 1793`.
-/

@[expose] public section

namespace FloorRoot3Map

/-! ## Section 1: Block Predicates and Shifted Fractional Window -/

/-- A `3v - 1` block occurs at `v` iff `v` is odd, `T v` is odd, and `T (T v) = 3 * v - 1`. -/
def IsBlock (v : ℕ) : Prop :=
  v % 2 = 1 ∧ (T v) % 2 = 1 ∧ T (T v) = 3 * v - 1

instance (v : ℕ) : Decidable (IsBlock v) := by
  unfold IsBlock; infer_instance

/-- The target integer reached after one three-step `3v - 1` block: `(3v - 1) / 2`. -/
def blockNext (v : ℕ) : ℕ :=
  (3 * v - 1) / 2

/-- `v` initiates `m` consecutive `3v - 1` blocks. -/
def HasConsecutiveBlocks (v m : ℕ) : Prop :=
  ∀ j < m, IsBlock (blockNext^[j] v)

instance (v m : ℕ) : Decidable (HasConsecutiveBlocks v m) := by
  unfold HasConsecutiveBlocks; infer_instance

/-- A `3v - 1` block advances three steps of `T` to `blockNext v = (3v - 1) / 2`. -/
theorem T_three_of_isBlock {v : ℕ} (hv : IsBlock v) : T^[3] v = blockNext v := by
  rcases hv with ⟨hodd, _, hTT⟩
  change T (T (T v)) = (3 * v - 1) / 2
  rw [hTT, T_three_mul_sub_one hodd]

/-- Iterating `m` consecutive blocks advances `3 * j` steps of `T` to `blockNext^[j] v`. -/
theorem T_three_mul_of_hasConsecutiveBlocks {v m : ℕ} (h : HasConsecutiveBlocks v m) :
    ∀ j ≤ m, T^[3 * j] v = blockNext^[j] v := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (by omega)
    have hblk : IsBlock (blockNext^[j] v) := h j (by omega)
    have hstep : T^[3 * (j + 1)] v = T^[3] (T^[3 * j] v) := by
      have : 3 * (j + 1) = 3 + 3 * j := by omega
      rw [this, Function.iterate_add_apply]
    rw [hstep, hprev, T_three_of_isBlock hblk, Function.iterate_succ_apply']

/-- Shifted fractional part `d(v) = {v√3} - (√3 - 1)`. -/
noncomputable def blockShift (v : ℕ) : ℝ :=
  Int.fract ((v : ℝ) * Real.sqrt 3) - (Real.sqrt 3 - 1)

/-- Lower endpoint of the continuation window: `L = -2(√3 - 1) / 3`. -/
noncomputable def blockL : ℝ :=
  -(2 * (Real.sqrt 3 - 1) / 3)

/-- Upper endpoint of the continuation window: `U = 1 - 2 / √3`. -/
noncomputable def blockU : ℝ :=
  1 - 2 / Real.sqrt 3

theorem blockU_neg : blockU < 0 := by
  unfold blockU
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have hlt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have : 1 < 2 / Real.sqrt 3 := by rw [lt_div_iff₀ hs3]; linarith
  linarith

theorem blockL_neg : blockL < 0 := by
  unfold blockL
  have hgt1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-! ## Section 2: Exact `(3/2)` Linear Scaling and Continuation Window -/

/-- Exact ratio of the window endpoints: `L / U = 2 + 2 / √3`. -/
theorem blockL_div_blockU : blockL / blockU = 2 + 2 / Real.sqrt 3 := by
  unfold blockL blockU
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hU_ne : 1 - 2 / Real.sqrt 3 ≠ 0 := ne_of_lt blockU_neg
  rw [div_eq_iff hU_ne]
  field_simp [hs3_ne]
  nlinarith

/-- Exact endpoint-ratio bracket: `(3/2)^2 = 9/4 < 2 + 2/√3 < 27/8 = (3/2)^3`. -/
theorem block_ratio_bracket :
    (3 / 2 : ℝ) ^ 2 < 2 + 2 / Real.sqrt 3 ∧ 2 + 2 / Real.sqrt 3 < (3 / 2 : ℝ) ^ 3 := by
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  constructor
  · have hlt8 : Real.sqrt 3 < 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hdiv : (1 / 4 : ℝ) < 2 / Real.sqrt 3 := by rw [lt_div_iff₀ hs3_pos]; linarith
    norm_num; linarith
  · have hgt : (16 / 11 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hdiv : 2 / Real.sqrt 3 < 11 / 8 := by rw [div_lt_iff₀ hs3_pos]; linarith
    norm_num; linarith

/-- **Core scaling lemma:** if both `v` and `blockNext v` execute `3v - 1` blocks, then
`d(v) ∈ (L, U)` and `d(blockNext v) = (3 / 2) * d(v)`. -/
theorem blockShift_step {v : ℕ} (hv : IsBlock v) (hv' : IsBlock (blockNext v)) :
    blockL < blockShift v ∧ blockShift v < blockU ∧
      blockShift (blockNext v) = (3 / 2 : ℝ) * blockShift v := by
  rcases hv with ⟨hv_odd, hy_odd, hTT⟩
  rcases hv' with ⟨hv'_odd, hy'_odd, hTT'⟩
  have hv1 : 1 ≤ v := by omega
  have hv'1 : 1 ≤ blockNext v := by omega
  set y := T v
  set t := Int.fract ((v : ℝ) * Real.sqrt 3)
  set t' := Int.fract ((blockNext v : ℝ) * Real.sqrt 3)
  have ht0 : 0 < t := fract_mul_sqrt_three_pos hv1
  have ht_lt : t < 1 / Real.sqrt 3 := (T_T_eq_three_mul_sub_one_iff hv_odd hy_odd).mp hTT
  have ht'_lt : t' < 1 / Real.sqrt 3 := (T_T_eq_three_mul_sub_one_iff hv'_odd hy'_odd).mp hTT'
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hyt : (y : ℝ) + t = (v : ℝ) * Real.sqrt 3 := T_odd_add_fract hv_odd
  -- Exact rational decomposition of blockNext v * √3
  have hv'_cast : (blockNext v : ℝ) = (3 * (v : ℝ) - 1) / 2 := by
    unfold blockNext
    have heven : 2 ∣ (3 * v - 1) := by omega
    have hmul : 2 * ((3 * v - 1) / 2) = 3 * v - 1 := Nat.mul_div_cancel' heven
    have hmulR : (2 : ℝ) * (((3 * v - 1) / 2 : ℕ) : ℝ) = ((3 * v - 1 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rw [Nat.cast_sub (by omega)] at hmulR
    push_cast at hmulR
    linarith
  set q : ℕ := (3 * y - 1) / 2
  have hq_cast : (q : ℝ) = (3 * (y : ℝ) - 1) / 2 := by
    have heven : 2 ∣ (3 * y - 1) := by omega
    have hmul : 2 * ((3 * y - 1) / 2) = 3 * y - 1 := Nat.mul_div_cancel' heven
    have hmulR : (2 : ℝ) * (q : ℝ) = ((3 * y - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    rw [Nat.cast_sub (by omega)] at hmulR
    push_cast at hmulR
    linarith
  set s : ℝ := (1 + 3 * t - Real.sqrt 3) / 2
  have hdecomp : (blockNext v : ℝ) * Real.sqrt 3 = (q : ℝ) + s := by
    rw [hv'_cast, hq_cast]
    unfold s
    nlinarith
  have hs_lo : (1 - Real.sqrt 3) / 2 < s := by unfold s; linarith
  have hs_hi : s < 1 / 2 := by
    have h3t : 3 * t < Real.sqrt 3 := by
      have := (mul_lt_mul_iff_of_pos_right (by norm_num : (0 : ℝ) < 3)).mpr ht_lt
      have h3div : 1 / Real.sqrt 3 * 3 = Real.sqrt 3 := by
        field_simp [ne_of_gt hs3_pos]; linarith
      linarith
    unfold s; linarith
  -- Show s > 0 (since s = 0 violates irrationality and s < 0 gives t' > 1/√3)
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    have hint : (blockNext v : ℝ) * Real.sqrt 3 = (q : ℝ) := by rw [hdecomp, hs0, add_zero]
    exact not_int_mul_sqrt_three (m := (blockNext v : ℤ)) (by omega) (q : ℤ)
      (by exact_mod_cast hint)
  have hs_pos : 0 < s := by
    by_contra hle
    have hs_le : s ≤ 0 := not_lt.mp hle
    have hs_neg : s < 0 := lt_of_le_of_ne hs_le hs_ne0
    have hfl : ⌊(blockNext v : ℝ) * Real.sqrt 3⌋ = (q : ℤ) - 1 := by
      rw [hdecomp, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have ht'_eq : t' = s + 1 := by
      change (blockNext v : ℝ) * Real.sqrt 3 - (⌊(blockNext v : ℝ) * Real.sqrt 3⌋ : ℝ) = s + 1
      rw [hfl, hdecomp]
      push_cast
      ring
    -- (3 - √3) / 2 > 1 / √3 since 3√3 > 5 (27 > 25)
    have hbound : 1 / Real.sqrt 3 < (3 - Real.sqrt 3) / 2 := by
      rw [div_lt_iff₀ hs3_pos]
      have h5 : (5 : ℝ) < 3 * Real.sqrt 3 := by
        have : (5 / 3 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      nlinarith
    have : (3 - Real.sqrt 3) / 2 < t' := by rw [ht'_eq]; linarith
    linarith
  have hfl : ⌊(blockNext v : ℝ) * Real.sqrt 3⌋ = (q : ℤ) := by
    rw [hdecomp, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have ht'_eq : t' = s := by
    change (blockNext v : ℝ) * Real.sqrt 3 - (⌊(blockNext v : ℝ) * Real.sqrt 3⌋ : ℝ) = s
    rw [hfl, hdecomp]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold blockL blockShift
    have : (Real.sqrt 3 - 1) / 3 < t := by unfold s at hs_pos; linarith
    linarith
  · unfold blockU blockShift
    have halg : 1 / Real.sqrt 3 - (Real.sqrt 3 - 1) = 1 - 2 / Real.sqrt 3 := by
      field_simp [ne_of_gt hs3_pos]; linarith
    linarith
  · unfold blockShift
    change t' - (Real.sqrt 3 - 1) = (3 / 2 : ℝ) * (t - (Real.sqrt 3 - 1))
    rw [ht'_eq]
    unfold s
    ring

/-! ## Section 3: Theorem 3 Upper Bound (`m ≤ 4`) -/

/-- **Theorem 3 (`thm_block_bound`, negation of 5 consecutive blocks):** no orbit of `T`
executes five consecutive `3v - 1` blocks. -/
theorem not_hasConsecutiveBlocks_five (v : ℕ) : ¬ HasConsecutiveBlocks v 5 := by
  intro h5
  have hb0 : IsBlock v := by simpa using h5 0 (by omega)
  have hb1 : IsBlock (blockNext v) := by simpa using h5 1 (by omega)
  have hb2 : IsBlock (blockNext (blockNext v)) := by
    simpa [Function.iterate_succ_apply'] using h5 2 (by omega)
  have hb3 : IsBlock (blockNext (blockNext (blockNext v))) := by
    simpa [Function.iterate_succ_apply'] using h5 3 (by omega)
  have hb4 : IsBlock (blockNext (blockNext (blockNext (blockNext v)))) := by
    simpa [Function.iterate_succ_apply'] using h5 4 (by omega)
  obtain ⟨_, hd0_lt, hstep0⟩ := blockShift_step hb0 hb1
  obtain ⟨_, _, hstep1⟩ := blockShift_step hb1 hb2
  obtain ⟨_, _, hstep2⟩ := blockShift_step hb2 hb3
  obtain ⟨hd3_gt, _, _⟩ := blockShift_step hb3 hb4
  have hd3_eq : blockShift (blockNext (blockNext (blockNext v))) =
      (27 / 8 : ℝ) * blockShift v := by
    rw [hstep2, hstep1, hstep0]; ring
  have hU_neg : blockU < 0 := blockU_neg
  have hratio_lt : blockL / blockU < 27 / 8 := by
    rw [blockL_div_blockU]
    have := block_ratio_bracket.2
    norm_num at this ⊢
    exact this
  have hmul : (27 / 8 : ℝ) * blockU < blockL := by
    have := mul_lt_mul_of_neg_right hratio_lt hU_neg
    rwa [div_mul_cancel₀ _ (ne_of_lt hU_neg)] at this
  have hd3_lt : blockShift (blockNext (blockNext (blockNext v))) < blockL := by
    rw [hd3_eq]
    linarith
  linarith

/-- **Theorem 3 (`thm_block_bound`, numeric bound):** any run of `m` consecutive `3v - 1` blocks
has length `m ≤ 4`. -/
theorem thm_block_bound {v m : ℕ} (h : HasConsecutiveBlocks v m) : m ≤ 4 := by
  by_contra hgt
  have h5 : HasConsecutiveBlocks v 5 := fun j hj => h j (by omega)
  exact not_hasConsecutiveBlocks_five v h5

/-! ## Section 4: Sharpness at `v = 1793` and Least Starts for `0..4` Blocks -/

/-- Pure-kernel verified Boolean checker for `IsBlock v` using `Tcheck` (zero `Nat.sqrt`
reduction in the kernel). -/
def isBlockCheck (v : ℕ) : Option Bool :=
  if v % 2 = 0 then some false
  else
    match Tcheck v with
    | none => none
    | some y =>
      if y % 2 = 0 then some false
      else
        match Tcheck y with
        | none => none
        | some z => some (z == 3 * v - 1)

theorem isBlockCheck_eq_some {v : ℕ} {b : Bool} (h : isBlockCheck v = some b) :
    b = true ↔ IsBlock v := by
  unfold isBlockCheck at h
  unfold IsBlock
  by_cases hv : v % 2 = 0
  · simp only [hv, ↓reduceIte, Option.some.injEq] at h
    subst h; constructor <;> intro h1 <;> [cases h1; omega]
  · simp only [hv, ↓reduceIte] at h
    cases hTv : Tcheck v with
    | none => simp [hTv] at h
    | some y =>
      simp only [hTv] at h
      have hTvy : T v = y := Tcheck_eq_some hTv
      by_cases hy : y % 2 = 0
      · simp only [hy, ↓reduceIte, Option.some.injEq] at h
        subst h; constructor <;> intro h1 <;> [cases h1; omega]
      · simp only [hy, ↓reduceIte] at h
        cases hTy : Tcheck y with
        | none => simp [hTy] at h
        | some z =>
          simp only [hTy, Option.some.injEq] at h
          subst h
          have hTyz : T y = z := Tcheck_eq_some hTy
          rw [beq_iff_eq, hTvy, hTyz]
          constructor
          · intro hz; exact ⟨by omega, by omega, hz⟩
          · intro h1; exact h1.2.2

/-- Pure-kernel verified checker for `HasConsecutiveBlocks v m`. -/
def hasConsecutiveBlocksCheck : ℕ → ℕ → Option Bool
  | _, 0 => some true
  | v, m + 1 =>
    match isBlockCheck v with
    | none => none
    | some false => some false
    | some true => hasConsecutiveBlocksCheck (blockNext v) m

theorem hasConsecutiveBlocksCheck_eq_some :
    ∀ m v b, hasConsecutiveBlocksCheck v m = some b → (b = true ↔ HasConsecutiveBlocks v m) := by
  intro m
  induction m with
  | zero =>
    intro v b h
    simp only [hasConsecutiveBlocksCheck, Option.some.injEq] at h
    subst h
    simp [HasConsecutiveBlocks]
  | succ m ih =>
    intro v b h
    unfold hasConsecutiveBlocksCheck at h
    cases h0 : isBlockCheck v with
    | none => simp [h0] at h
    | some b0 =>
      have hb0 := isBlockCheck_eq_some h0
      cases b0 with
      | false =>
        simp only [h0, Option.some.injEq] at h
        subst h
        constructor
        · intro hf; cases hf
        · intro hhas
          have : IsBlock v := by simpa using hhas 0 (by omega)
          have hfalse : false = true := hb0.mpr this
          cases hfalse
      | true =>
        simp only [h0] at h
        have hv : IsBlock v := hb0.mp rfl
        have hrec := ih (blockNext v) b h
        rw [hrec]
        unfold HasConsecutiveBlocks
        constructor
        · intro htail j hj
          cases j with
          | zero => simpa using hv
          | succ j =>
            rw [Function.iterate_succ_apply]
            exact htail j (by omega)
        · intro hall j hj
          have := hall (j + 1) (by omega)
          rwa [Function.iterate_succ_apply] at this

/-- Binary-tree checker of depth `d` covering `[lo, lo + 2^d)` asserting
`¬ HasConsecutiveBlocks v m` for every `v < limit` in the interval. -/
def checkNoBlocksTree (limit m : ℕ) : ℕ → ℕ → Bool
  | 0, v => if v < limit then hasConsecutiveBlocksCheck v m == some false else true
  | d + 1, lo => checkNoBlocksTree limit m d lo && checkNoBlocksTree limit m d (lo + 2 ^ d)

theorem checkNoBlocksTree_sound (limit m : ℕ) :
    ∀ d lo, checkNoBlocksTree limit m d lo = true →
      ∀ i < 2 ^ d, lo + i < limit → ¬ HasConsecutiveBlocks (lo + i) m := by
  intro d
  induction d with
  | zero =>
    intro lo h i hi hlt
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [checkNoBlocksTree] at h
    have hlt' : lo < limit := by omega
    simp only [hlt', ↓reduceIte, beq_iff_eq] at h
    have hiff := hasConsecutiveBlocksCheck_eq_some m lo false h
    intro hhas
    have hfalse : false = true := hiff.mpr hhas
    cases hfalse
  | succ d ih =>
    intro lo h i hi hlt
    simp only [checkNoBlocksTree, Bool.and_eq_true] at h
    by_cases hhalf : i < 2 ^ d
    · exact ih lo h.1 i hhalf hlt
    · have hi' : i - 2 ^ d < 2 ^ d := by rw [pow_succ] at hi; omega
      have heq : lo + 2 ^ d + (i - 2 ^ d) = lo + i := by omega
      have hres := ih (lo + 2 ^ d) h.2 (i - 2 ^ d) hi' (by omega)
      rwa [heq] at hres

/-- The explicit 4-block chain `1793 → 2689 → 4033 → 6049 → 9073` under `blockNext`
(12 steps of `T`). -/
theorem block_chain_1793 :
    HasConsecutiveBlocks 1793 4 ∧
    blockNext 1793 = 2689 ∧
    blockNext 2689 = 4033 ∧
    blockNext 4033 = 6049 ∧
    blockNext 6049 = 9073 ∧
    ¬ IsBlock 9073 := by
  have h4 : HasConsecutiveBlocks 1793 4 :=
    (hasConsecutiveBlocksCheck_eq_some 4 1793 true (by decide)).mp rfl
  have hnot : ¬ IsBlock 9073 := by
    intro hb
    have hfalse : false = true := (isBlockCheck_eq_some (v := 9073) (b := false) (by decide)).mpr hb
    cases hfalse
  exact ⟨h4, by decide, by decide, by decide, by decide, hnot⟩

/-- Full 12-step trajectory of `T` along the four consecutive blocks from `1793`. -/
theorem orbit_block_chain_1793 :
    T 1793 = 3105 ∧ T 3105 = 5378 ∧ T 5378 = 2689 ∧
    T 2689 = 4657 ∧ T 4657 = 8066 ∧ T 8066 = 4033 ∧
    T 4033 = 6985 ∧ T 6985 = 12098 ∧ T 12098 = 6049 ∧
    T 6049 = 10477 ∧ T 10477 = 18146 ∧ T 18146 = 9073 := by
  exact ⟨Tcheck_eq_some (by decide), Tcheck_eq_some (by decide), Tcheck_eq_some (by decide),
    Tcheck_eq_some (by decide), Tcheck_eq_some (by decide), Tcheck_eq_some (by decide),
    Tcheck_eq_some (by decide), Tcheck_eq_some (by decide), Tcheck_eq_some (by decide),
    Tcheck_eq_some (by decide), Tcheck_eq_some (by decide), Tcheck_eq_some (by decide)⟩

/-- `1793` is the least start attaining 4 consecutive `3v - 1` blocks. -/
theorem least_four_blocks_is_1793 :
    HasConsecutiveBlocks 1793 4 ∧ ∀ v < 1793, ¬ HasConsecutiveBlocks v 4 := by
  refine ⟨block_chain_1793.1, ?_⟩
  have htree := checkNoBlocksTree_sound 1793 4 11 0 (by decide)
  intro v hv
  simpa using htree v (by omega) (by omega)

/-- Least odd starts attaining exactly `0, 1, 2, 3, 4` consecutive blocks are
`1, 3, 17, 241, 1793`. -/
theorem least_block_starts :
    (¬ IsBlock 1) ∧
    (HasConsecutiveBlocks 3 1 ∧ ∀ v < 3, ¬ HasConsecutiveBlocks v 1) ∧
    (HasConsecutiveBlocks 17 2 ∧ ∀ v < 17, ¬ HasConsecutiveBlocks v 2) ∧
    (HasConsecutiveBlocks 241 3 ∧ ∀ v < 241, ¬ HasConsecutiveBlocks v 3) ∧
    (HasConsecutiveBlocks 1793 4 ∧ ∀ v < 1793, ¬ HasConsecutiveBlocks v 4) := by
  have hnot1 : ¬ IsBlock 1 := by
    intro hb
    have hf : false = true := (isBlockCheck_eq_some (v := 1) (b := false) (by decide)).mpr hb
    cases hf
  have h3 : HasConsecutiveBlocks 3 1 :=
    (hasConsecutiveBlocksCheck_eq_some 1 3 true (by decide)).mp rfl
  have h17 : HasConsecutiveBlocks 17 2 :=
    (hasConsecutiveBlocksCheck_eq_some 2 17 true (by decide)).mp rfl
  have h241 : HasConsecutiveBlocks 241 3 :=
    (hasConsecutiveBlocksCheck_eq_some 3 241 true (by decide)).mp rfl
  have ht3 := checkNoBlocksTree_sound 3 1 2 0 (by decide)
  have ht17 := checkNoBlocksTree_sound 17 2 5 0 (by decide)
  have ht241 := checkNoBlocksTree_sound 241 3 8 0 (by decide)
  exact ⟨hnot1,
    ⟨h3, fun v hv => by simpa using ht3 v (by omega) (by omega)⟩,
    ⟨h17, fun v hv => by simpa using ht17 v (by omega) (by omega)⟩,
    ⟨h241, fun v hv => by simpa using ht241 v (by omega) (by omega)⟩,
    least_four_blocks_is_1793⟩

end FloorRoot3Map
