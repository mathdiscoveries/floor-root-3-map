# FloorRoot3Map (Lean 4 Formalization)

Pure-kernel Lean 4 (`v4.35.0` + Mathlib) formalization of *Structural Bounds and Evidence for the Floor-√3 Halving Map*.

## Scope

`Solution.lean` and the `FloorRoot3Map` library modules prove all 6 headline theorems (backed by 163 public theorems and lemmas explicitly listed in `FloorRoot3Map/VerifyDraft2.lean`; `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only), checked by Comparator against `Challenge.lean` (which intentionally holds 6 `sorry` specification placeholders per `comparator.json`):

1. `paper_thm1_double_odd` — double-odd step dichotomy `T(T(n)) ∈ {3n - 1, 3n - 2}`.
2. `paper_thm2_no_all_odd` — no non-trivial all-odd orbit and base-3 odd-run bound `k < log_3(4a) + 1`.
3. `paper_thm3_block_bound` — sharp bound of at most 4 consecutive `(3v - 1)`-halving blocks, minimal at `1,793`.
4. `paper_thm4_sqrt2_descent` — global convergence and unique cycle `{1}` for the companion floor-`√2` map `F`.
5. `paper_prop5_cycle_ineq` — product and logarithmic inequalities for any non-trivial cycle `C ≠ {1}` (proved unconditionally for every such cycle; existence of a non-trivial cycle witnessing non-vacuity is equivalent to the failure of the open cycle-uniqueness problem `FloorRoot3UniqueCycle`, recorded by `FloorRoot3MapSanity.paper_prop5_cycle_ineq_cond`).
6. `paper_prop6_cycle_exclusion` — exhaustive convergence through `29,697`, worked orbits, sibling cycles (`T_ceil3`, `T_round3`), unconditional cycle exclusion `L < 1,192`, and conditional bound `L ≥ 398,655` for `n_min ≥ 5.07 × 10^9`.

Conjecture 7 (`FloorRoot3Conjecture` / `FloorRoot3UniqueCycle`) remains open. Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Building

```bash
lake build FloorRoot3Map Challenge Solution FloorRoot3Map.Sanity FloorRoot3Map.VerifyDraft2
```

See https://mathdiscoveries.org/results/floor-root-3-map for the companion preprint and verification archive.

## Prior Work and Antecedents

- **I. Althöfer, M. Hartisch, and T. Zipproth**, *"Analysis of a Collatz Game and Other Variants of the 3n+1 Problem"* (`https://doi.org/10.1007/978-3-031-54968-7_11`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Collatz-like variants and the general convergence conjecture for floor-irrational halving maps (Sec. 1, Sec. 6).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `source_sha256` records reader-copy edits, and `dossier_sha256` records Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
