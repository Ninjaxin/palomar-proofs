# Palomar Proofs (Lean 4)

Standalone Lean 4 (`v4.35.0`) formal proofs and disproofs by **Yuji Tsuzuki** (AI-assisted; full provenance disclosed in each branch's `formalization.yaml`), organized with **one orphan branch per Palomar submission**.

Every branch uses Palomar's default root layout (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`), passes Lean's `module` header and source checks, compiles with `lake --wfail build Solution` and strict unused-variable / unused-tactic linters, and passes `lake comparator` across **three independent kernels** (Lean default kernel, `con-ron`, and `nanoda`) using only `[propext, Classical.choice, Quot.sound]`.

## Branches & Pinned Commit SHAs

### Net-New Mathematical Results

| Branch | Result | Pinned Commit SHA |
|---|---|---|
| [`arxiv-2612-03291-recaman-dial`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2612-03291-recaman-dial) | **Solution to Problem 9.2 of `arXiv:2612.03291v1`** (*Recamán's sequence at high altitude*, Dec 2, 2026): proves $W \le \frac{5}{3} D$ (`Dial (5/3)`, beating $c = 2$) via height-indexed discharging, improving the dial reach rate from $\rho \le 1/3$ to $\rho \le 1/4$ and Recamán dial growth from $1/6$ to $1/8$ | `a56bd7242e45c3066faf7940539a1ae22bfd8c67` |
| [`arxiv-2609-24936-voronoi`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2609-24936-voronoi) | **Exact Facility Advantage $k^*(\ell) = 2\ell - 1$ & Disproof of Conjecture 1 of `arXiv:2609.24936v1`** (*One-Round Discrete Voronoi Game on a Line*, Sep 21, 2026): refutes $k^*(\ell) = \ell + 1$ for every $\ell \ge 3$ via unweighted doubling sets $V_m = \{2^0, \dots, 2^{m-1}\}$ ($m = 8\ell^2 - 10\ell + 1$; $V_{43}$ for $\ell = 3$) | `6c01da5fe6a78ab1cc143d63a4644ea156588e88` |
| [`arxiv-2612-02839-burning`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2612-02839-burning) | **Disproof of Conjecture 3.3 of `arXiv:2612.02839v1`** (*Vertex-Weighted Graph Burning*, Dec 1, 2026): exact 20-vertex tree counterexample $b_w(T_4) = 11 > 10 = \lceil\sqrt{20 \cdot 5}\rceil$ and infinite family $b_w(T_{3m+1}) > \frac{4}{\sqrt{15}}\sqrt{n w_{\max}}$ | `92f7fa197b22b950f95bd3c23eaa5be83cc4c0ff` |
| [`wowii-conjecture-418b`](https://github.com/Ninjaxin/palomar-proofs/tree/wowii-conjecture-418b) | **Proof of *Written on the Wall II* (Graffiti.pc) Conjecture 418b** (`i(G) ≤ α(G[V-A]) + \|E(G[N(A)])\| · p(G)` for connected graphs), extended to all $n \ge 2$ with a strictly stronger sharp additive bound for non-regular graphs | `8fde2fa08b0ec0fc92357c959d43ac97f28a2524` |

### Formalizations of Unclaimed `research solved` Theorems (`google-deepmind/formal-conjectures`)

| Branch | Result | Pinned Commit SHA |
|---|---|---|
| [`wikipedia-jacobson`](https://github.com/Ninjaxin/palomar-proofs/tree/wikipedia-jacobson) | **Herstein's 1965 Counterexample** to the right-Noetherian Jacobson conjecture (`Jacobson.jacobson_conjecture_of_right_noetherian`) | `a35abba5fc910284d31e40d8b10e53c827d3b0e1` |
| [`wikipedia-weighing-matrix`](https://github.com/Ninjaxin/palomar-proofs/tree/wikipedia-weighing-matrix) | **Asymptotic Existence of Weighing Matrices $W(4m, w)$** (Eades 1976; Geramita–Seberry Thm. 7.17; `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`) | `3d33f9063d4947c00bf0ae1223278cee30d997fc` |
| [`oeis-a206911`](https://github.com/Ninjaxin/palomar-proofs/tree/oeis-a206911) | **OEIS A206911** (Clark Kimberling Conjectures 1 & 2: differences in $\{2, 3\}$ and limiting ratio in $(3.5, 3.6)$) | `67d9fc8774610fa8ce83cf32111807d33c53c7d2` |
| [`oeis-a228304`](https://github.com/Ninjaxin/palomar-proofs/tree/oeis-a228304) | **OEIS A228304** (Zhi-Wei Sun Conjectures 1 & 2: Hankel determinants modulo odd primes) | `3ed6db9268083e987cc9c964337148b4fb0b5d71` |
| [`oeis-a226163`](https://github.com/Ninjaxin/palomar-proofs/tree/oeis-a226163) | **OEIS A226163** (Zhi-Wei Sun Conjecture: vanishing of Legendre-symbol determinant iff $p_n \equiv 3 \pmod 4$) | `e0e5383bfa369147c3f6f16c93179fffc739c96c` |

## Submitting to Palomar

At [`https://submit.palomar-registry.org/`](https://submit.palomar-registry.org/):
1. Enter repository: `Ninjaxin/palomar-proofs`
2. Paste the full 40-character Commit SHA from the table above.
3. Leave the optional project / comparator / metadata paths blank (every branch uses the default root layout).
4. Authenticate with GitHub (`Ninjaxin`) and review the verification report before clicking **Register**.
