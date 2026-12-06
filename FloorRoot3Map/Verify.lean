/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FloorRoot3Map.PaperDraft2

/-!
# Complete Unified Pure-Kernel Axiom Verification for `FloorRoot3Map` (Draft 2/3)

Prints the Lean 4 kernel axioms used by every public `theorem` and `lemma` across the entire
11-module `FloorRoot3Map.PaperDraft2` closure (`150` upstream declarations + `13` additive
declarations in `PaperDraft2.lean` = `163` audited declarations). A clean audit must show ONLY
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- Defs.lean (56 public theorems/lemmas)
#print axioms FloorRoot3Map.T_even
#print axioms FloorRoot3Map.T_odd
#print axioms FloorRoot3Map.F_even
#print axioms FloorRoot3Map.F_odd
#print axioms FloorRoot3Map.natSqrt_eq_of_bounds
#print axioms FloorRoot3Map.T_zero
#print axioms FloorRoot3Map.T_one
#print axioms FloorRoot3Map.T_iterate_one
#print axioms FloorRoot3Map.F_zero
#print axioms FloorRoot3Map.F_one
#print axioms FloorRoot3Map.F_iterate_one
#print axioms FloorRoot3Map.T_pos
#print axioms FloorRoot3Map.T_iterate_pos
#print axioms FloorRoot3Map.F_pos
#print axioms FloorRoot3Map.T_gt_of_odd
#print axioms FloorRoot3Map.T_ge_of_odd
#print axioms FloorRoot3Map.T_lt_two_mul_of_odd
#print axioms FloorRoot3Map.F_lt_two_mul_of_odd
#print axioms FloorRoot3Map.irrational_sqrt_three
#print axioms FloorRoot3Map.irrational_sqrt_two
#print axioms FloorRoot3Map.not_sq_three_mul_sq
#print axioms FloorRoot3Map.not_sq_two_mul_sq
#print axioms FloorRoot3Map.not_int_mul_sqrt_three
#print axioms FloorRoot3Map.not_int_mul_sqrt_two
#print axioms FloorRoot3Map.natSqrt_mul_sq_eq_floor
#print axioms FloorRoot3Map.natSqrt_three_mul_sq_eq_floor
#print axioms FloorRoot3Map.natSqrt_two_mul_sq_eq_floor
#print axioms FloorRoot3Map.T_odd_eq_floor
#print axioms FloorRoot3Map.F_odd_eq_floor
#print axioms FloorRoot3Map.T_ceil3_odd_eq_ceil
#print axioms FloorRoot3Map.T_odd_add_fract
#print axioms FloorRoot3Map.F_odd_add_fract
#print axioms FloorRoot3Map.fract_mul_sqrt_three_pos
#print axioms FloorRoot3Map.fract_mul_sqrt_two_pos
#print axioms FloorRoot3Map.fract_mul_sqrt_three_ne_inv
#print axioms FloorRoot3Map.fract_mul_sqrt_two_ne_inv
#print axioms FloorRoot3Map.distToInt_nonneg
#print axioms FloorRoot3Map.distToInt_le_half
#print axioms FloorRoot3Map.distToInt_le_abs_sub
#print axioms FloorRoot3Map.exists_nearest_int
#print axioms FloorRoot3Map.ternaryDigit0_lt_three
#print axioms FloorRoot3Map.ternaryDigit_lt_three
#print axioms FloorRoot3Map.fract_three_mul_eq
#print axioms FloorRoot3Map.fract_three_pow_succ
#print axioms FloorRoot3Map.fract_three_pow_step
#print axioms FloorRoot3Map.fract_eq_sum_ternaryDigits_add
#print axioms FloorRoot3Map.fract_three_pow_eq_sum_add
#print axioms FloorRoot3Map.hasSum_ternaryDigits
#print axioms FloorRoot3Map.isCycle_singleton_one_T
#print axioms FloorRoot3Map.isCycle_singleton_one_F
#print axioms FloorRoot3Map.isCycle_iterate_mem
#print axioms FloorRoot3Map.isCycle_surjOn
#print axioms FloorRoot3Map.isCycle_bijOn
#print axioms FloorRoot3Map.Tcheck_eq_some
#print axioms FloorRoot3Map.Fcheck_eq_some
#print axioms FloorRoot3Map.isCycle_eq_singleton_one_of_reaches_one

-- DoubleOdd.lean (9 public theorems/lemmas)
#print axioms FloorRoot3Map.thm_double_odd
#print axioms FloorRoot3Map.T_T_eq_three_mul_sub_one_iff
#print axioms FloorRoot3Map.T_T_eq_three_mul_sub_two_iff
#print axioms FloorRoot3Map.T_T_mem_pair
#print axioms FloorRoot3Map.fract_lt_inv_sqrt_three_iff_sq
#print axioms FloorRoot3Map.three_mul_sub_one_even
#print axioms FloorRoot3Map.three_mul_sub_two_odd
#print axioms FloorRoot3Map.T_three_mul_sub_one
#print axioms FloorRoot3Map.T_T_eq_three_mul_sub_two_of_odd

-- NoAllOdd.lean (7 public theorems/lemmas)
#print axioms FloorRoot3Map.oddRun_even_index_eq
#print axioms FloorRoot3Map.oddRun_fract_window
#print axioms FloorRoot3Map.oddRun_ternary_digits
#print axioms FloorRoot3Map.inv_four_mul_lt_distToInt_sqrt_three
#print axioms FloorRoot3Map.oddRun_bound
#print axioms FloorRoot3Map.thm_no_all_odd_of_gt_one
#print axioms FloorRoot3Map.thm_no_all_odd

-- BlockBound.lean (16 public theorems/lemmas)
#print axioms FloorRoot3Map.T_three_of_isBlock
#print axioms FloorRoot3Map.T_three_mul_of_hasConsecutiveBlocks
#print axioms FloorRoot3Map.blockU_neg
#print axioms FloorRoot3Map.blockL_neg
#print axioms FloorRoot3Map.blockL_div_blockU
#print axioms FloorRoot3Map.block_ratio_bracket
#print axioms FloorRoot3Map.blockShift_step
#print axioms FloorRoot3Map.not_hasConsecutiveBlocks_five
#print axioms FloorRoot3Map.thm_block_bound
#print axioms FloorRoot3Map.isBlockCheck_eq_some
#print axioms FloorRoot3Map.hasConsecutiveBlocksCheck_eq_some
#print axioms FloorRoot3Map.checkNoBlocksTree_sound
#print axioms FloorRoot3Map.block_chain_1793
#print axioms FloorRoot3Map.orbit_block_chain_1793
#print axioms FloorRoot3Map.least_four_blocks_is_1793
#print axioms FloorRoot3Map.least_block_starts

-- Sqrt2Descent.lean (5 public theorems/lemmas)
#print axioms FloorRoot3Map.F_double_odd
#print axioms FloorRoot3Map.F_iterate_two_pow_mul
#print axioms FloorRoot3Map.thm_sqrt2_odd_descends
#print axioms FloorRoot3Map.thm_sqrt2_descent
#print axioms FloorRoot3Map.thm_sqrt2_unique_cycle

-- CycleIneq.lean (12 public theorems/lemmas)
#print axioms FloorRoot3Map.cycleOdd_disjoint_cycleEven
#print axioms FloorRoot3Map.cycleOdd_union_cycleEven
#print axioms FloorRoot3Map.cycleOddCount_add_cycleEvenCount
#print axioms FloorRoot3Map.cycle_min_ge_three_and_odd
#print axioms FloorRoot3Map.cycle_odd_even_pos
#print axioms FloorRoot3Map.cycle_prod_T_eq
#print axioms FloorRoot3Map.cycle_prod_ratio_eq_one
#print axioms FloorRoot3Map.cycle_prod_factorization
#print axioms FloorRoot3Map.cycle_ratio_bracket
#print axioms FloorRoot3Map.neg_log_one_sub_lt
#print axioms FloorRoot3Map.prop_cycle_ineq
#print axioms FloorRoot3Map.prop_cycle_ineq_log3

-- DescentSweep.lean (8 public theorems/lemmas)
#print axioms FloorRoot3Map.stepFast_sound
#print axioms FloorRoot3Map.advance1_sound
#print axioms FloorRoot3Map.advance4_sound
#print axioms FloorRoot3Map.descendsFast_sound
#print axioms FloorRoot3Map.checkOddDescentPow2_sound
#print axioms FloorRoot3Map.odd_descends_le_29697
#print axioms FloorRoot3Map.reaches_one_le_29697
#print axioms FloorRoot3Map.reaches_one_le_29309

-- WorkedOrbits.lean (19 public theorems/lemmas)
#print axioms FloorRoot3Map.Tceil3check_eq_some
#print axioms FloorRoot3Map.Tround3check_eq_some
#print axioms FloorRoot3Map.TiterCheck_sound
#print axioms FloorRoot3Map.checkTrace_sound
#print axioms FloorRoot3Map.isCycle_of_checkCycle
#print axioms FloorRoot3Map.verifyOrbit_sound
#print axioms FloorRoot3Map.verifySegment_sound
#print axioms FloorRoot3Map.reachesOneFast_sound
#print axioms FloorRoot3Map.verifyFirstBelow_sound
#print axioms FloorRoot3Map.worked_orbit_7
#print axioms FloorRoot3Map.worked_orbit_11
#print axioms FloorRoot3Map.worked_orbit_9
#print axioms FloorRoot3Map.worked_orbit_17
#print axioms FloorRoot3Map.worked_orbit_27
#print axioms FloorRoot3Map.worked_orbit_31
#print axioms FloorRoot3Map.small_starts_le_40
#print axioms FloorRoot3Map.companion_F_orbit_11
#print axioms FloorRoot3Map.sibling_ceil3_cycles
#print axioms FloorRoot3Map.sibling_round3_cycles

-- CycleExclusion.lean (11 public theorems/lemmas)
#print axioms FloorRoot3Map.log_one_add_div_one_sub_bounds
#print axioms FloorRoot3Map.log_two_bounds
#print axioms FloorRoot3Map.log_three_bounds
#print axioms FloorRoot3Map.sqrt_three_bounds
#print axioms FloorRoot3Map.farey_le_of_sum_lt
#print axioms FloorRoot3Map.cycle_min_le_29309_of_card_lt_1192
#print axioms FloorRoot3Map.no_nontrivial_cycle_lt_1192
#print axioms FloorRoot3Map.no_nontrivial_cycle_le_400
#print axioms FloorRoot3Map.cycle_min_lt_507e7_of_card_lt_398655
#print axioms FloorRoot3Map.conditional_cycle_length_ge_398655
#print axioms FloorRoot3Map.pair_222404_176251_survives_prop5

-- Main.lean (7 public theorems/lemmas)
#print axioms FloorRoot3Map.main_double_odd
#print axioms FloorRoot3Map.main_no_all_odd
#print axioms FloorRoot3Map.main_block_bound
#print axioms FloorRoot3Map.main_sqrt2_descent
#print axioms FloorRoot3Map.main_cycle_ineq
#print axioms FloorRoot3Map.main_unconditional_cycle_exclusion
#print axioms FloorRoot3Map.main_conditional_cycle_length_bound

-- PaperDraft2.lean (13 public theorems/lemmas)
#print axioms FloorRoot3Map.T_round3_odd_eq_round
#print axioms FloorRoot3Map.T_round3_odd_unique_nearest_int
#print axioms FloorRoot3Map.Tceil3_le_200_enters_four_cycles
#print axioms FloorRoot3Map.Tround3_le_200_enters_two_cycles
#print axioms FloorRoot3Map.pair_53_42_survives_prop5
#print axioms FloorRoot3Map.conjecture_implies_unique_cycle
#print axioms FloorRoot3Map.conjecture_implies_eventually_one
#print axioms FloorRoot3Map.paper_thm1_double_odd
#print axioms FloorRoot3Map.paper_thm2_no_all_odd
#print axioms FloorRoot3Map.paper_thm3_block_bound
#print axioms FloorRoot3Map.paper_thm4_sqrt2_descent
#print axioms FloorRoot3Map.paper_prop5_cycle_ineq
#print axioms FloorRoot3Map.paper_prop6_cycle_exclusion
