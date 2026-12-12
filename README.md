# OEIS A206911 Formalization (Lean 4)

Self-contained Lean 4 formalization and proof of both conjectures of Clark Kimberling on
[OEIS A206911](https://oeis.org/A206911) (joint ranking of harmonic partial sums $H_n$ and
$\{\log(k + 1) : k \ge 1\}$), packaged for verification by Lean's `lake comparator` and the
[Palomar Registry](https://palomar-registry.org/).

## Statements

The definitions `a`, `diff`, `count3`, `count2` and the two theorem statements in
[`Challenge.lean`](Challenge.lean) are copied verbatim from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/2055e5adadae0b2e392365938faa82ef6f1464f0/FormalConjectures/OEIS/206911.lean)
(Apache-2.0, commit `2055e5adadae0b2e392365938faa82ef6f1464f0`):

- **`OeisA206911.conjecture_1`**: For every $n \ge 1$, the first difference $d(n) = a(n+1) - a(n)$
  satisfies $d(n) \in \{2, 3\}$.
- **`OeisA206911.conjecture_2`**: As $N \to \infty$, the ratio
  $\text{count}_3(N) / \text{count}_2(N)$ converges to a limit $l \in (3.5, 3.6)$
  (specifically $l = \frac{e^\gamma - 1}{2 - e^\gamma} \approx 3.56238$).

## Proof Overview

In [`Solution.lean`](Solution.lean), we define the midpoint-corrected sequences
$$U(n) = H_n - \log\!\left(n + \tfrac{1}{2}\right), \qquad L(n) = U(n) - \frac{1}{16 n^2}.$$
Using Taylor bounds for $\log\!\left(\frac{1+t}{1-t}\right)$ at $t = \frac{1}{2(n+1)}$, we prove
that $U(n)$ is strictly decreasing and $L(n)$ is strictly increasing for $n \ge 1$, both converging
to the Euler–Mascheroni constant $\gamma$. Evaluating at $n = 12$ gives
$0.576 < \gamma < 0.5776$ and therefore $16/9 < e^\gamma < 41/23$.

1. For $n \ge 5$, these bounds imply $1 < e^{H_{n+1}} - e^{H_n} < 2$, so consecutive floors differ
   by $1$ or $2$ and $d(n) \in \{2, 3\}$. The cases $1 \le n \le 4$ are verified directly.
2. Since every difference is $2$ or $3$, telescoping yields
   $\text{count}_2(N) + \text{count}_3(N) = N$ and
   $2\,\text{count}_2(N) + 3\,\text{count}_3(N) = a(N+1) - 2$. Combining this with
   $a(N+1)/N \to 1 + e^\gamma$ yields
   $\text{count}_3(N) / \text{count}_2(N) \to \frac{e^\gamma - 1}{2 - e^\gamma} \in (3.5, 3.6)$.

## Building and Verifying

```bash
lake exe cache get
lake --wfail build Challenge Solution
```

To verify `Solution` against `Challenge` using Lean's bundled `lake comparator` (requires
`bwrap` on Linux):

```bash
lake comparator --config comparator.json
```

Both theorems depend only on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

## Attribution and AI Disclosure

- Problem source: Clark Kimberling, [OEIS A206911](https://oeis.org/A206911) (Feb 13, 2012).
- Independent prior proof: T. Adamczewski, *OEIS Open: How many conjectures can language models turn
  into theorems?*, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) (2026).
- Statement formalization: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
  (Apache-2.0).
- Proof & packaging: Developed by Ninjaxin with AI coding-agent assistance; see
  [`formalization.yaml`](formalization.yaml) for full provenance and automation details.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
