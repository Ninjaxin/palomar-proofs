# Disproof of the Mandal–Manna Distance Signless Laplacian Dilworth Conjecture (`arXiv:2610.08599v1` Conj. 5.4 / `arXiv:2611.06981v1` Conj. 10.6)

Standalone Lean 4 (`v4.35.0`) formalization and unconditional disproof of:
- **Conjecture 5.4** of Santanu Mandal and Pallabi Manna, *The Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs*, [arXiv:2610.08599v1](https://arxiv.org/abs/2610.08599) [math.CO], Oct 2026;
- **Conjecture 10.6** (and Section 13 Open Problem) of Pallabi Manna, Santanu Mandal, and Fernando C. Tura, *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*, [arXiv:2611.06981v1](https://arxiv.org/abs/2611.06981) [math.CO], Nov 2026.

## Main Results

1. **Smallest Counterexample (`CGraphDQDilworth.counterexample_H8`):** The $8$-vertex connected antiregular threshold graph $H_8 = C(1,1,1,1,1,1,1,1)$ has Dilworth number $\nabla(H_8) = 1$, empty local block eigenvalue set $\mathcal{T}^Q(H_8) = \varnothing$, and $8$ is not even a twin-class local eigenvalue, yet $\theta = 8$ has geometric and algebraic multiplicity $\ge 2 > 1 = \nabla(H_8)$ in $D^Q(H_8)$.
2. **Infinite Counterexample Family (`CGraphDQDilworth.counterexampleFamily_properties`):** For every $k \ge 1$, the connected threshold $\mathcal{C}$-graph $G_k = C(k, 1, \dots, 1)$ on $3k + 5$ vertices (creation sequence length $2k + 6$) has $\nabla(G_k) = 1$, yet $\theta_k = 4k + 4$ (outside both $\mathcal{T}^Q(G_k)$ and twin-class local eigenvalues) has geometric and algebraic multiplicity $\ge 2 > 1$.
3. **Formal Refutations (`not_mandalMannaConjecture`, `not_mandalMannaConjectureAlg`) & Sanity Check (`sanity_example_5_3`):** Refutes the conjecture for both geometric and algebraic multiplicity and formally verifies Example 5.3 ($C(1,3,1,2)$) from the paper.

## Verification

- Built with `lake --wfail build Solution` and strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`.
- Verified with 6-kernel `lake comparator --paranoid` using only `[propext, Classical.choice, Quot.sound]`.
