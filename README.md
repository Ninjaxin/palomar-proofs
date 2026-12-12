# Disproof of Conjecture 3.3 of arXiv:2612.02839v1 (Vertex-Weighted Graph Burning)

Lean 4 (`v4.35.0`) formalization and complete disproof of **Conjecture 3.3** from:

> Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and Mohammad Reza Rahmani,  
> *Vertex-Weighted Graph Burning: Bounds and Algorithms*,  
> [arXiv:2612.02839v1](https://arxiv.org/abs/2612.02839) [cs.DS], December 1, 2026.

## Result

Conjecture 3.3 states that every finite connected simple vertex-weighted graph $G$ of order $n$ satisfies $b_w(G) \le \lceil \sqrt{n w_{\max}} \rceil$.

We refute Conjecture 3.3 directly under Definition 2.1 of the paper:

- **Concrete counterexample (`burningNumber_T4_eq_11`):** Let $T_4$ be the connected 20-vertex tree formed by a 4-vertex path spine with two pendant length-2 paths attached to each spine vertex, with uniform vertex weight $W = 5$. Then
  $$b_w(T_4) = 11 > 10 = \lceil \sqrt{20 \cdot 5} \rceil.$$
- **Infinite family (`infinite_counterexample_family`):** For every integer $m \ge 1$, the comb tree $T_{3m+1}$ on $n = 15m + 5$ vertices with uniform weight $W = 4m + 1$ satisfies
  $$b_w(T_{3m+1}) \ge 8m + 3 > \frac{4}{\sqrt{15}} \sqrt{n w_{\max}} \approx 1.0328\,\sqrt{n w_{\max}},$$
  showing that even the asymptotic bound $(1 + o(1))\sqrt{n w_{\max}}$ of Theorem 3.6 fails without the hypothesis $w_{\max} = o(n)$.

## Files

- `Challenge.lean`: Self-contained formalization of Definition 2.1, `combTree`, and the three target theorem statements (`disproof_conjecture_3_3`, `burningNumber_T4_eq_11`, `infinite_counterexample_family`).
- `Solution.lean`: Complete proofs plus a kernel-checked sanity verification (`figure1_sanity_check`) of Figure 1 from the paper.
- `comparator.json`: Palomar Comparator configuration.
- `formalization.yaml`: Palomar metadata (`v0.4`).

## Verification

```bash
lake build Challenge
lake --wfail build Solution
lake comparator --config comparator.json
```

Author: **Yuji Tsuzuki** (AI-assisted; see `formalization.yaml`).
