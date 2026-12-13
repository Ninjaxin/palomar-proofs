# Proof of Conjecture 12 of Božović (`arXiv:2610.01584v1`): $k$-Limited Domination of Sierpiński Graphs

Standalone Lean 4 (`v4.35.0`) formalization and unconditional proof of **Conjecture 12** (plus refutation of a proof gap in Theorems 10–11 and exact $k \ge 2$ rigidity) from:

> Dragana Božović, *On $k$-limited domination: complexity and Sierpiński graphs*, [arXiv:2610.01584v1](https://arxiv.org/abs/2610.01584) [math.CO], Oct 1, 2026.

## Main Results

1. **Conjecture 12 (`SierpinskiKLimitedDom.conjecture_12`):** For all integers $n \ge 1$ and $1 \le k \le m - 1$,
   $$\gamma_k^{\mathrm{L}}(S(n, m)) = (m - k)\, m^{n - 1}.$$
2. **Refutation of Section 5 Base-Clique Claim (`exists_kLimitedDom_with_empty_base_clique`, `exists_min_one_limited_dom_with_empty_base_clique`):** Both Section 5 proofs assume every base clique contains an unlinked vertex and therefore meets every $k$-limited dominating set. For all $n \ge 3, m \ge 3$, we construct a **minimum** $1$-limited dominating set (cardinality $(m - 1)m^{n-1}$) leaving $m^{n-2}$ base cliques completely empty.
3. **Sharp Rigidity Dichotomy (`card_inter_baseClique_eq_of_min_kLimitedDom`):** For all $n \ge 1$ and $2 \le k \le m - 1$, every minimum $k$-limited dominating set intersects **every** base clique in exact cardinality $m - k$.

## Verification

- Built with `lake --wfail build Solution` and strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`.
- Verified with 6-kernel `lake comparator --paranoid` using only `[propext, Classical.choice, Quot.sound]`.
