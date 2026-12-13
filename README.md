# Disproof of Conjecture 3.1 of Lau (`arXiv:2612.16288v1`) & Unboundedness of $\chi_{lat}$

Standalone Lean 4 (`v4.35.0`) formalization and strong disproof of **Conjecture 3.1** from:

> Gee-Choon Lau, *Cut-and-merge constructions for graphs with small local antimagic (total) chromatic number II: Graphs with pendant vertices*, [arXiv:2612.16288v1](https://arxiv.org/abs/2612.16288) [math.CO], 10 Dec 2026.

## Main Results

Conjecture 3.1 asserts that every connected unicyclic tripartite graph $G$ satisfies $\chi_{lat}(G) = 3$. We refute this sharply in two ways:

1. **Exact small counterexample family (`sunlet_chiLat_eq_four`, `conjecture_3_1_false_order_12`):** For every $k \ge 3$, the generalized sunlet $G_k = C_3 \odot \overline{K_k}$ (a triangle with $k$ pendant leaves on each hub) is connected, unicyclic, and tripartite ($\chi = 3$) with exact value $\chi_{lat}(G_k) = 4$. In particular, $G_3$ is a **12-vertex counterexample** ($\chi_{lat}(G_3) = 4 \ne 3$).
2. **Unboundedness Theorem (`tower_chiLat_ge`, `chiLat_unbounded_on_connected_unicyclic_tripartite`, `not_conjecture_3_1`):** For every $r \ge 1$, the connected unicyclic tripartite graph $U_r$ (attaching a single spider-like tower tree to one vertex of $C_3$) satisfies $\chi_{lat}(U_r) \ge r + 3$. Thus $\chi_{lat}$ is **unbounded** over connected unicyclic tripartite graphs, refuting Conjecture 3.1 not only for $3$ but for every constant bound.

## Verification

- Built with `lake --wfail build Solution` and strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`.
- Verified with `lake comparator --paranoid` across all **6 independent kernels** (`Lean` default, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) using only `[propext, Classical.choice, Quot.sound]`.
