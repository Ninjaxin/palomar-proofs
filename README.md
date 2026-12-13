# Palomar Proofs (Lean 4)

Standalone Lean 4 (`v4.35.0`) formal proofs and disproofs by **Yuji Tsuzuki** (AI-assisted; full provenance disclosed in each branch's `formalization.yaml`), organized with **one orphan branch per Palomar submission**.

Every branch uses Palomar's default root layout (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`), passes Lean's `module` header and source checks, compiles with `lake --wfail build Solution` and strict unused-variable / unused-tactic linters, and passes `lake comparator` across independent kernels (Lean default, `con-ron`, `nanoda`; plus Lean paranoid, `lean4lean`, and `con-leche` via `--paranoid`) using only `[propext, Classical.choice, Quot.sound]`.

## Branches & Pinned Commit SHAs

### Net-New Mathematical Results

| Branch | Result | Pinned Commit SHA |
|---|---|---|
| [`arxiv-2612-02839-burning`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2612-02839-burning) | **Disproof of Conjecture 3.3 of `arXiv:2612.02839v1`** (*Vertex-Weighted Graph Burning*, Dec 1, 2026): exact 20-vertex tree counterexample $b_w(T_4) = 11 > 10 = \lceil\sqrt{20 \cdot 5}\rceil$ and infinite family $b_w(T_{3m+1}) > \frac{4}{\sqrt{15}}\sqrt{n w_{\max}}$ | `92f7fa197b22b950f95bd3c23eaa5be83cc4c0ff` |
| [`arxiv-2612-16288-local-antimagic-total`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2612-16288-local-antimagic-total) | **Disproof + Unboundedness for Conjecture 3.1 of `arXiv:2612.16288v1`** (*Local Antimagic Total Coloring of Unicyclic Graphs*, Dec 10, 2026): proves $\chi_{\mathrm{lat}}(C_3 \odot \overline{K_k}) = 4 \ne 3$ for all $k \ge 3$ (12-vertex counterexample $G_3$) and proves $\chi_{\mathrm{lat}}$ is unbounded over connected unicyclic tripartite graphs ($\chi_{\mathrm{lat}}(U_r) \ge r + 3$) | `91dddf24d1a14b0857f15f4c829837652fdbde1d` |
| [`arxiv-2612-03786-subtraction-extremal`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2612-03786-subtraction-extremal) | **Multi-Dimensional Disproof + Exact Replacement for Section 4 of `arXiv:2612.03786v1`** (*Extremal Subtraction Sets*, Dec 2, 2026): refutes Conjecture 4.2, Theorem 4.3, Corollaries 4.5–4.6, and the paper's own example ($W = 5\mathbb{N}_0 + \{0,1\}$, where $S = \{2,3\}$ is the unique minimum element), generalizes with unbounded failure in every dimension $n \ge 1$, and proves the exact essential-move criterion ($S \in \mathscr{S}(W)$ minimum $\iff S \subseteq \operatorname{Ess}(W)$) | `9359c31154cb9f80d45bc195352618aa2edda915` |
| [`arxiv-2609-24936-voronoi`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2609-24936-voronoi) | **Exact Facility Advantage $k^*(\ell) = 2\ell - 1$ & Disproof of Conjecture 1 of `arXiv:2609.24936v1`** (*One-Round Discrete Voronoi Game on a Line*, Sep 21, 2026): refutes $k^*(\ell) = \ell + 1$ for every $\ell \ge 3$ via unweighted doubling sets $V_m = \{2^0, \dots, 2^{m-1}\}$ ($m = 8\ell^2 - 10\ell + 1$; $V_{43}$ for $\ell = 3$) | `6c01da5fe6a78ab1cc143d63a4644ea156588e88` |
| [`arxiv-2606-15761-subquartic-harmonic`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2606-15761-subquartic-harmonic) | **Proof of Conjecture 1 of `arXiv:2606.15761v3`** (*Sharp bounds between the saturation number and the harmonic index*, June 2026): proves $\mu^*(G) \le H_f(G) \le H(G)$ for every finite simple graph with $\Delta(G) \le 4$ (including disconnected graphs) via a modified harmonic potential ($f(2,3) = 47/120$) and three-phase local matching-deletion discharging | `123d633ddf665e45d868ec85048c9ddb7b3e7072` |
| [`arxiv-2612-08962-well-ve-covered`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2612-08962-well-ve-covered) | **Proof of Conjecture 5.5 of `arXiv:2612.08962v1`** (*Girth Bounds for Well-ve-Covered Graphs*, Dec 5, 2026): proves $C_9$ is the unique finite simple connected well-ve-covered graph with $\delta(G) \ge 2$ and $\operatorname{egirth}(G) \ge 8$ (no girth-8 graph exists; proper well-ve-covered bound drops from 8 to 7) | `921f587dc3b0624b94ae1aabc5860651485759af` |
| [`arxiv-2612-14686-overpartition-parity`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2612-14686-overpartition-parity) | **Unconditional Proof of Conjecture 6.12 of `arXiv:2612.14686v1`** (*Higher 2-adic Congruences for the parity bias of missing Integers in Overpartitions*, Dec 9, 2026): proves $c(2^n) \bmod 4 = (0,1,2,1)$ for $n \bmod 4 = (0,1,2,3)$ and $c(2^{n+4}) \equiv c(2^n) \pmod 4$ for all $n \ge 2$ via Zagier-style piecewise-linear bijections, completing the mod-32 periodicity of $\overline{\mathcal{M}}(2^n)$ | `77879a1142f5ce0efc4702413334d662efa4760b` |
| [`arxiv-2612-03291-recaman-dial`](https://github.com/Ninjaxin/palomar-proofs/tree/arxiv-2612-03291-recaman-dial) | **Solution to Problem 9.2 of `arXiv:2612.03291v1`** (*Recamán's sequence at high altitude*, Dec 2, 2026): proves $W \le \frac{5}{3} D$ (`Dial (5/3)`, beating $c = 2$) via height-indexed discharging, improving the dial reach rate from $\rho \le 1/3$ to $\rho \le 1/4$ and Recamán dial growth from $1/6$ to $1/8$ | `a56bd7242e45c3066faf7940539a1ae22bfd8c67` |
| [`wowii-conjecture-242`](https://github.com/Ninjaxin/palomar-proofs/tree/wowii-conjecture-242) | **Proof of *Written on the Wall II* (Graffiti.pc) Conjecture #242** (open since 2007; `formal-conjectures` PR #8788): proves the strictly stronger sharp integer bound $c(G[N[D_2]]) + \operatorname{diam}(G) \le 2\gamma_t(G)$ for all nontrivial finite trees (sharp on $P_4$) | `8de81aa30536d7b9a51b3944cf7b666cf0100ae0` |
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
