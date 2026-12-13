# Proof of Conjecture 1 of Gupta (`arXiv:2606.15761v3`): Subquartic Harmonic–Saturation Inequality

Standalone Lean 4 (`v4.35.0`) formalization and complete proof of **Conjecture 1** (Section 5) from:

> Chakshu Gupta, *Sharp bounds between the saturation number and the harmonic index*, [arXiv:2606.15761v3](https://arxiv.org/abs/2606.15761) [math.CO], 2026.

## Main Results

For a finite simple graph $G$, let $\mu^*(G)$ be the **saturation number** (minimum cardinality of a maximal matching) and $H(G) = \sum_{\{u,v\} \in E(G)} \frac{2}{d(u) + d(v)}$ be the **harmonic index**. While TxGraffiti's general conjecture $\mu^*(G) \le H(G)$ fails starting at $n = 9$ (friendship graph $F_4$, $\Delta = 8$) and on trees at $n = 11$ ($S_5$, $\Delta = 5$), Gupta verified all subquartic graphs up to $n = 11$ and conjectured (**Conjecture 1**) that $\mu^*(G) \le H(G)$ holds for every connected graph with maximum degree $\Delta(G) \le 4$.

We prove the stronger modified-harmonic bound $\mu^*(G) \le H_f(G) \le H(G)$ (lowering $f(2,3)$ from $2/5$ to $47/120$, preserving exact equality on both regular graphs and $S_4$) for **all** finite simple subquartic graphs:

1. **`SubquarticHarmonicSaturation.subquartic_saturation_le_harmonic`**: For every finite simple graph $G$ with $\forall v,\; d(v) \le 4$, $(\mu^*(G) : \mathbb{Q}) \le H(G)$.
2. **`SubquarticHarmonicSaturation.connected_subquartic_saturation_le_harmonic`**: Verbatim statement of Conjecture 1 for connected finite simple subquartic graphs.

## Verification

- Built with `lake --wfail build Solution` and strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`.
- Verified with `lake comparator` across independent kernels using only `[propext, Classical.choice, Quot.sound]`.
