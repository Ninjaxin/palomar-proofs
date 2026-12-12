# OEIS A228304 Formalization (Lean 4)

Self-contained Lean 4 formalization and proof of both Hankel determinant congruence conjectures of
Zhi-Wei Sun on [OEIS A228304](https://oeis.org/A228304), packaged for verification by Lean's
`lake comparator` and the [Palomar Registry](https://palomar-registry.org/).

## Statements

The definitions `a`, `c` and the two theorem statements in [`Challenge.lean`](Challenge.lean) are
copied verbatim from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/OEIS/228304.lean)
(Apache-2.0, commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`). For any odd prime $p$:

- **`OeisA228304.conjecture_1`**: With $a(n) = \sum_{k=0}^n (-1)^k \binom{n}{k}^4$,
  $$\det\bigl(a(i+j)\bigr)_{0 \le i, j < p} \equiv (-1)^{(p-1)/2} \pmod p.$$
- **`OeisA228304.conjecture_2`**: With
  $c(n) = \sum_{k=0}^n (-1)^k \binom{n}{k}^2 \binom{2k}{k} \binom{2(n-k)}{n-k}$,
  $$\det\bigl(c(i+j)\bigr)_{0 \le i, j < p} \equiv 1 \pmod p.$$

## Proof Overview

In [`Solution.lean`](Solution.lean), we show that both $p \times p$ Hankel matrices become
upper-left anti-triangular modulo $p$:

1. **Anti-triangular Hankel determinant:** If $f(n) \equiv 0 \pmod p$ for all $p \le n < 2p$, then
   in the Leibniz expansion of $\det(f(i+j)) \pmod p$ only the reversal permutation
   $\sigma(i) = p - 1 - i$ survives. Writing it as $(p-1)/2$ disjoint swaps yields
   $\operatorname{sgn}(\sigma) = (-1)^{(p-1)/2}$, and Fermat's Little Theorem collapses the
   anti-diagonal product to
   $\det(f(i+j)) \equiv (-1)^{(p-1)/2} f(p-1)^p \equiv (-1)^{(p-1)/2} f(p-1) \pmod p$.
2. **Vanishing for $p \le n < 2p$:** Writing $n = p + r$ ($0 \le r < p$), Lucas's theorem kills
   every middle term $r < k < p$, while the outer terms $k$ and $p + k$ ($0 \le k \le r$) cancel
   pairwise using $(-1)^{p+k} = -(-1)^k$, $\binom{p+r}{k} \equiv \binom{r}{k} \equiv \binom{p+r}{p+k} \pmod p$,
   and $\binom{2(p+m)}{p+m} \equiv 2\binom{2m}{m} \pmod p$.
3. **Anti-diagonal values at $n = p - 1$:** Using $\binom{p-1}{k} \equiv (-1)^k \pmod p$, we get
   $a(p-1) \equiv \sum_{k=0}^{p-1} (-1)^k = 1 \pmod p$; for $c(p-1)$, $\binom{2m}{m} \equiv 0 \pmod p$
   whenever $(p-1)/2 < m < p$, leaving only the middle term $k = (p-1)/2$, which evaluates to
   $(-1)^{(p-1)/2} \pmod p$.

## Building and Verifying

```bash
lake exe cache get
lake --wfail build Solution
lake comparator --config comparator.json
```

Both theorems depend strictly on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

## Attribution and AI Disclosure

- Problem source: Zhi-Wei Sun, [OEIS A228304](https://oeis.org/A228304) (Aug 19, 2013).
- Independent prior proof: T. Adamczewski, *OEIS Open: How many conjectures can language models turn
  into theorems?*, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) (2026).
- Statement formalization: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
  (Apache-2.0).
- Proof & packaging: Developed by Ninjaxin with AI coding-agent assistance; see
  [`formalization.yaml`](formalization.yaml) for full provenance and automation details.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
