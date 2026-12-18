# FloorRoot3Map (Lean 4 Formalization)

Pure-kernel Lean 4 (`v4.35.0` + Mathlib) formalization of *Structural Bounds and Evidence for the Floor-√3 Halving Map*.

## Scope

`Solution.lean` and the `FloorRoot3Map` library modules prove all 6 headline theorems (backed by 163 public theorems and lemmas explicitly listed in `FloorRoot3Map/VerifyDraft2.lean`; `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only), checked by Comparator against `Challenge.lean` (which intentionally holds 6 `sorry` specification placeholders per `comparator.json`):

1. `paper_thm1_double_odd` — double-odd step dichotomy `T(T(n)) ∈ {3n - 1, 3n - 2}`.
2. `paper_thm2_no_all_odd` — no non-trivial all-odd orbit and base-3 odd-run bound `k < log_3(4a) + 1`.
3. `paper_thm3_block_bound` — sharp bound of at most 4 consecutive `(3v - 1)`-halving blocks, minimal at `1,793`.
4. `paper_thm4_sqrt2_descent` — global convergence and unique cycle `{1}` for the companion floor-`√2` map `F`.
5. `paper_prop5_cycle_ineq` — product and logarithmic inequalities for any non-trivial cycle `C ≠ {1}` (proved unconditionally for every such cycle; existence of a non-trivial cycle witnessing hypothesis-satisfiability is equivalent to the failure of the open cycle-uniqueness problem `FloorRoot3UniqueCycle`, recorded by `FloorRoot3MapSanity.paper_prop5_cycle_ineq_cond`).
6. `paper_prop6_cycle_exclusion` — exhaustive convergence through `29,697`, first hitting times for `7, 9, 11, 17, 27, 31`, selected `31`-orbit statistics, two companion `F`-iterates of `11` (fuller orbit traces and intermediate peaks such as peak `116` for `27` are proved in `FloorRoot3Map/WorkedOrbits.lean`), four `T_ceil3` and two `T_round3` cycles reached by every start `1..200`, unconditional cycle exclusion `L < 1,192`, and conditional bound `L ≥ 398,655` for `n_min ≥ 5.07 × 10^9`.

Conjecture 7 (`FloorRoot3Conjecture` / `FloorRoot3UniqueCycle`) remains open. Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Building

```bash
lake build FloorRoot3Map Challenge Solution FloorRoot3Map.Sanity FloorRoot3Map.VerifyDraft2
```

See https://mathdiscoveries.org/results/floor-root-3-map for the companion preprint and verification archive.

## Prior Work and Antecedents

- **I. Althöfer, M. Hartisch, and T. Zipproth**, *"Analysis of a Collatz Game and Other Variants of the 3n+1 Problem"* ([doi:10.1007/978-3-031-54968-7_11](https://doi.org/10.1007/978-3-031-54968-7_11), *Lecture Notes in Computer Science* (2024), 123–132) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof): Collatz-like variants and the general convergence conjecture for floor-irrational halving maps (Sec. 1, Sec. 6).
- **F. Mignosi**, *"On a Generalization of the 3x+1 Problem"* ([doi:10.1006/jnth.1995.1125](https://doi.org/10.1006/jnth.1995.1125), *Journal of Number Theory* 55(1) (1995), 28–45; abstract and zbMATH `Zbl 0837.11011` only, publisher HTTP 403) — Ceiling-multiplier halving family `ceil(beta * n)` on odd `n` (`beta = sqrt(2)` and `(1+sqrt(5))/2`), generalized `(3x+1)`-conjecture, and Terras-type almost-all descent for transcendental `beta` in `(1,2)` and even-denominator rationals.
- **S. Brocco**, *"A Note on Mignosi's Generalization of the (3X+1)-Problem"* ([doi:10.1006/jnth.1995.1063](https://doi.org/10.1006/jnth.1995.1063), *Journal of Number Theory* 52(2) (1995), 173–178; abstract and zbMATH `Zbl 0820.11007` only, publisher HTTP 403) — General shifted floor family `T_{alpha,r}(n) = floor(alpha*n + r)` (of which `T = T_{sqrt(3), 0}` is an instance), Mignosi's generalized `(3x+1)`-conjecture, and divergent sets for Pisot and Salem multipliers.
- **J. C. Lagarias**, *"The 3x+1 problem: An annotated bibliography (1963–1999)"* ([arXiv:math/0309224](https://arxiv.org/abs/math/0309224), 2003) and *"The 3x+1 Problem: An Annotated Bibliography, II (2000–2009)"* ([arXiv:math/0608208](https://arxiv.org/abs/math/0608208), 2006) — Comprehensive $3x+1$ bibliographies searched in full for prior-work context.
- **J. C. Lagarias and A. Weiss**, *"The 3x+1 Problem: Two Stochastic Models"* ([doi:10.1214/aoap/1177005779](https://doi.org/10.1214/aoap/1177005779), *Annals of Applied Probability* 2(1) (1992), 229–261; abstract and secondary summary only) — Stochastic excursion-tail heuristic analogy (Sec. 4.2).
- **R. E. Crandall**, *"On the '3x+1' problem"* ([doi:10.1090/S0025-5718-1978-0480321-3](https://doi.org/10.1090/S0025-5718-1978-0480321-3), *Math. Comp.* 32(144) (1978), 1281–1292; `Zbl 0395.10013`, journal text not read), **S. Eliahou**, *"The 3x+1 problem: new lower bounds on nontrivial cycle lengths"* ([doi:10.1016/0012-365X(93)90052-U](https://doi.org/10.1016/0012-365X(93)90052-U), *Discrete Math.* 118(1–3) (1993), 45–56; `Zbl 0786.11012`, journal text not read), and **J. Simons and B. de Weger**, *"Theoretical and computational bounds for m-cycles of the 3n+1-problem"* ([doi:10.4064/aa117-1-3](https://doi.org/10.4064/aa117-1-3), *Acta Arith.* 117(1) (2005), 51–70; `Zbl 1136.11019`, journal text not read) — Classical $3x+1$ cycle-product and continued-fraction floor methodology adapted in Propositions 5 and 6.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
