# Structural Bounds and Evidence for the Floor-sqrt(3) Halving Map

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/floor-root-3-map
- **Repository:** https://github.com/mathdiscoveries/floor-root-3-map
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

`lake build` compiles the default Lake targets (`Challenge`, `Solution`, and the Lean proof library). Optional audit modules (such as `Verify` or `Sanity`, when present) can be built individually with `lake build <Module>`, and independent `Challenge`/`Solution` equivalence checking runs via the external Palomar comparator against `comparator.json`.

## Prior Work and Antecedents

- **Ingo Althöfer, Michael Hartisch, and Thomas Zipproth**, *"Analysis of a Collatz Game and Other Variants of the 3n+1 Problem"* (`https://doi.org/10.1007/978-3-031-54968-7_11`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). Collatz-like variants and general convergence conjecture (, ; the explicit two-parameter odd-part formula...

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
