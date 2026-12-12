# Written on the Wall II (Graffiti.pc) — Conjecture 418b

Complete Lean 4 (`v4.35.0`) proof of **Conjecture 418b** from Ermelinda DeLaViña's *Written on the Wall II: Conjectures of Graffiti.pc*, matching `google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture418b.lean`) verbatim.

## Result

For every finite simple connected graph $G$ on $n \ge 2$ vertices (the conjecture assumes $n > 3$):
$$i(G) \le \alpha(G[V - A]) + |E(G[N(A)])| \cdot p(G),$$
where $i(G)$ is the independent domination number, $A$ is the set of vertices of minimum degree, $N(A)$ is the open neighborhood of $A$, and $p(G)$ is the path cover number.

For every non-regular connected graph ($A \subsetneq V$), we prove the strictly stronger, sharp additive bound (`conjecture418b_nonregular_additive`):
- $i(G) \le \alpha(G[V - A])$ if $E(G[N(A)]) = \emptyset$;
- $i(G) \le \alpha(G[V - A]) + |E(G[N(A)])| + p(G) - 1$ if $|E(G[N(A)])| \ge 1$.

## Verification

```bash
lake build Challenge
lake --wfail build Solution
lake comparator --config comparator.json
```

Author: **Yuji Tsuzuki** (AI-assisted; see `formalization.yaml`).
