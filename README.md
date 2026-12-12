# Disproof of Conjecture 1 of arXiv:2609.24936v1 and Exact Facility Advantage $k^*(\ell) = 2\ell - 1$

Lean 4 (`v4.35.0`) formalization and complete resolution of **Conjecture 1** from:

> Tamal Maharaj,  
> *The Facility Advantage in the One-Round Discrete Voronoi Game on a Line*,  
> [arXiv:2609.24936v1](https://arxiv.org/abs/2609.24936) [cs.DS], September 21, 2026.

## Result

In the one-round discrete Voronoi game on $\mathbb{R}$, given a finite multiset $V \subset \mathbb{R}$ of $n$ voters, player $\mathcal{P}$ places $k$ facilities $P \subset \mathbb{R}$, player $\mathcal{Q}$ responds with $\ell$ facilities $Q \subset \mathbb{R}$, each voter goes to the nearest facility (ties to $\mathcal{P}$), and $\mathcal{P}$ wins if it keeps at least $n/2$ voters. The facility advantage $k^*(\ell)$ is the least $k \ge 1$ for which $\mathcal{P}$ wins every finite multiset $V \subset \mathbb{R}$ against $\ell$ facilities.

Maharaj proved $k^*(\ell) \le 2\ell - 1$ (Theorem 4.1) and $k^*(\ell) \ge \ell + 1$ for $2 \le \ell \le 6$ (Theorem 4.2), and posed **Conjecture 1**: $k^*(\ell) = \ell + 1$ for every $\ell \ge 2$.

We **refute Conjecture 1 for every $\ell \ge 3$** and establish the exact formula for all $\ell \ge 1$:

- **Exact facility advantage (`facilityAdvantage_eq`):**
  $$k^*(\ell) = 2\ell - 1 \qquad (\forall \ell \ge 1).$$
- **Unweighted distinct-voter & disjoint-placement version (`facilityAdvantageDistinctDisjoint_eq`):** The exact same threshold $2\ell - 1$ holds even when voters are distinct (multiplicity $1$) and $Q$ must be disjoint from $P$ ($P \cap Q = \emptyset$).
- **Explicit counterexample family:** For $\ell \ge 2$, the unweighted doubling set $V_m = \{2^0, 2^1, \dots, 2^{m-1}\}$ with $m = 8\ell^2 - 10\ell + 1$ defeats every $k \le 2\ell - 2$ (in particular, $V_{43}$ witnesses $\Gamma_{4,3}(V_{43}) < 43/2$ and $k^*(3) = 5 \ne 4$ in `concrete_counterexample_ell3`). Because exponential spacing collapses inner-gap second marginals to at most $1$, a single facility of $\mathcal{Q}$ in any inner gap $G_i = (p_{i-1}, p_i)$ captures all but the single largest voter in $G_i$.

## Files

- `Challenge.lean`: Self-contained formalization of Sections 1 and 4 (Definition 1) and the six target theorems.
- `Solution.lean`: Complete proofs plus kernel-checked sanity verifications for $k^*(1) = 1$, $k^*(2) = 3$, Proposition 1 ($U_4$), and Theorem 4.2 ($F(2)$).
- `comparator.json`: Palomar Comparator configuration.
- `formalization.yaml`: Palomar metadata (`v0.4`).

## Verification

```bash
lake build Challenge
lake --wfail build Solution
lake comparator --config comparator.json
```

Author: **Yuji Tsuzuki** (AI-assisted; see `formalization.yaml`).
