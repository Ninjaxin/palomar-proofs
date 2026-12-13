# Proof of Conjecture 5.5 of Büyükçolak & Kuenzel (`arXiv:2612.08962v1`)

Standalone Lean 4 (`v4.35.0`) formalization and complete proof of **Conjecture 5.5** from:

> Yasemin Büyükçolak and Kirsti Kuenzel, *Girth Bounds for Well-ve-Covered Graphs*, [arXiv:2612.08962v1](https://arxiv.org/abs/2612.08962) [math.CO], 5 Dec 2026.

## Main Results

A finite simple undirected graph $G = (V, E)$ is **well-ve-covered** if all its minimal independent vertex-edge dominating sets have the same cardinality. Büyükçolak and Kuenzel proved that every connected well-ve-covered graph with minimum degree $\delta(G) \ge 2$ has girth $g(G) \le 9$, with $g(G) = 9$ iff $G \cong C_9$, and conjectured (**Conjecture 5.5**) that no such graph has girth $g(G) = 8$.

This repository proves the stronger structural uniqueness theorem directly at girth $\ge 8$:

1. **`WellVeCoveredGirth8.wellVeCovered_egirth_ge_eight_iso_C9`**: Every finite, simple, connected, well-ve-covered graph $G$ with $\delta(G) \ge 2$ and $\operatorname{egirth}(G) \ge 8$ is isomorphic to the 9-cycle `cycleGraph 9` ($C_9$).
2. **`WellVeCoveredGirth8.conjecture_5_5`**: No finite, simple, connected, well-ve-covered graph $G$ with $\delta(G) \ge 2$ has `G.girth = 8`.
3. **`WellVeCoveredGirth8.wellVeCovered_girth_ge_eight_eq_nine`**: Every finite, simple, connected, well-ve-covered graph $G$ with $\delta(G) \ge 2$ and `8 ≤ G.girth` satisfies `G.girth = 9`.
4. **`WellVeCoveredGirth8.cycleGraph_nine_satisfies_hypotheses`**: Non-vacuousness check verifying that `cycleGraph 9` is connected, well-ve-covered, has `2 ≤ minDegree`, and `girth = 9`.

## Verification

- Built with `lake --wfail build Solution` and strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`.
- Verified with `lake comparator` across Lean's kernel, `con-ron`, and `nanoda` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
