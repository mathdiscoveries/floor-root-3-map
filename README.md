# Structural Bounds and Evidence for the Floor-√3 Halving Map

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 6 of 6 proved main results (100%)** and **all 6 of 6 proved abstract claims (100%)** with **zero external certificates** (`144` compared theorems in `Challenge.lean` / `Solution.lean`; `163/163` axiom-audited public declarations in the companion verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). Conjecture 7 (global convergence of every positive integer to the fixed point `1`, and uniqueness of the cycle `{1}`) remains explicitly open.

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/floor-root-3-map
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Double-Odd Step Identity (`thm_double_odd`, `paper_thm1_double_odd`):** Whenever both $n \ge 1$ and $y = T(n) = \lfloor n\sqrt{3} \rfloor$ are odd, $t = \lbrace n\sqrt{3} \rbrace \ne 1/\sqrt{3}$ and $T(T(n)) = 3n - 1$ if $t < 1/\sqrt{3}$ or $3n - 2$ if $t > 1/\sqrt{3}$, with $3n - 1$ even (halving to $(3n - 1)/2$) and $3n - 2$ odd.
- **No Non-Trivial All-Odd Orbit & Base-3 Run Bound (`thm_no_all_odd`, `oddRun_even_index_eq`, `oddRun_ternary_digits`, `oddRun_bound`, `paper_thm2_no_all_odd`):** No orbit of $T$ other than one hitting $1$ remains odd forever; along $2k + 1$ odd iterates (for $k \ge 1$) from odd $n_0 > 1$ with $a = n_0 - 1$, $n_{2j} = 3^j a + 1$ for $0 \le j \le k$, the first $k - 1$ base-3 digits of $\lbrace a\sqrt{3} \rbrace$ are all $0$ or all $2$ (for $k \ge 2$), and $k < \log_3(1 / \|a\sqrt{3}\|) + 1 < \log_3(4a) + 1$.
- **At Most Four Consecutive `3v - 1` Halving Blocks (`thm_block_bound`, `least_four_blocks_is_1793`, `paper_thm3_block_bound`):** No odd $v \ge 1$ initiates $5$ consecutive `3v - 1` halving blocks; $4$ blocks are attained and minimal at $v_0 = 1793$ ($1793 \to 2689 \to 4033 \to 6049 \to 9073$).
- **Companion Floor-√2 Global Convergence (`thm_sqrt2_odd_descends`, `thm_sqrt2_descent`, `thm_sqrt2_unique_cycle`, `paper_thm4_sqrt2_descent`):** For $F(n) = n/2$ (even $n$) and $\lfloor n\sqrt{2} \rfloor$ (odd $n$), every odd $x > 1$ descends strictly below $x$, every $n \ge 1$ reaches $1$, and $\lbrace 1 \rbrace$ is the unique cycle of $F$.
- **Cycle-Product & Logarithmic Inequalities (`prop_cycle_ineq`, `paper_prop5_cycle_ineq`):** Any non-trivial cycle $C \ne \lbrace 1 \rbrace$ of $T$ with $a \ge 1$ odd and $b \ge 1$ even states satisfies odd $n_{\min} \ge 3$, $2^{2b} < 3^a$, $0 < \sqrt{3} - 2^{b/a} < 1 / n_{\min}$, and $0 < a\ln\sqrt{3} - b\ln 2 < a / (\sqrt{3}\,n_{\min} - 1)$.
- **Pure-Kernel Convergence Sweep, Worked Orbits, Sibling Rounding Cycles & Cycle Exclusion (`reaches_one_le_29697`, `sibling_ceil3_cycles`, `sibling_round3_cycles`, `Tceil3_le_200_enters_four_cycles`, `Tround3_le_200_enters_two_cycles`, `no_nontrivial_cycle_lt_1192`, `conditional_cycle_length_ge_398655`, `paper_prop6_cycle_exclusion`):** Exhaustive pure-kernel convergence for $1 \le n \le 29697$, worked orbits ($7, 9, 11, 17, 27, 31$ and $1 \le n \le 40$), sibling rounding cycles and $1 \le n \le 200$ entry ($T_{\lceil\sqrt{3}\rceil}$ with $4$ cycles; $T_{\mathrm{rnd},\sqrt{3}}$ with $2$ cycles), unconditional exclusion of every non-trivial cycle of length $L < 1192$ (in particular $L \le 400$), and conditional lower bound $L \ge 398655$ whenever $n_{\min} \ge 5.07 \times 10^9$ (with mediant pair $(222404, 176251)$ satisfying both Proposition 5 inequalities at $n_{\min} = 1.2 \times 10^{10}$).

## Verification

```sh
lake build Challenge Solution
```

Conjecture 7 (every $n \ge 1$ reaches $1$) remains open. No human mathematician has yet refereed the proof.
