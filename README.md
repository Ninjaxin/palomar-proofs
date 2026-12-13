# Proof of Conjecture 6.12 of Sarmah & Kalita (`arXiv:2612.14686v1`)

Standalone Lean 4 (`v4.35.0`) formalization and complete unconditional proof of **Conjecture 6.12** from:

> Bipul Kumar Sarmah and Gitartha Kalita, *Higher 2-adic Congruences for the parity bias of missing Integers in Overpartitions*, [arXiv:2612.14686v1](https://arxiv.org/abs/2612.14686) [math.NT], 9 Dec 2026.

## Main Results

Let $d(m)$ be the positive divisor count and define
$$c(N) = \sum_{k=1}^{\lfloor\sqrt{N-1}\rfloor} (-1)^k d(N - k^2).$$
Sarmah and Kalita checked Conjecture 6.12 computationally for $n \le 30$; this repository proves it unconditionally for all integers $n \ge 2$:

1. **`OverpartitionParityBias.S_odd_two_pow_mod_four`**: $S_{\mathrm{odd}}(2^t) \equiv 2 \pmod 4$ for every $t \ge 2$ (via explicit Zagier-style piecewise-linear combinatorial bijections).
2. **`OverpartitionParityBias.c_two_pow_add_two_mod_four`**: $c(2^{n+2}) \equiv c(2^n) + 2 \cdot \mathbf{1}[2 \mid n] \pmod 4$ for every $n \ge 2$.
3. **`OverpartitionParityBias.conjecture_6_12_mod_four`** & **`OverpartitionParityBias.conjecture_6_12`**: For every $n \ge 2$, $c(2^n) \bmod 4 = (0, 1, 2, 1)$ for $n \bmod 4 = (0, 1, 2, 3)$.
4. **`OverpartitionParityBias.conjecture_6_12_periodic`**: $c(2^{n+4}) \equiv c(2^n) \pmod 4$ for every $n \ge 2$.

Combined with Theorems 6.8 and 6.9 of `arXiv:2612.14686v1`, this completes the modulo-32 periodicity characterization $\overline{\mathcal{M}}(2^{n+8}) \equiv \overline{\mathcal{M}}(2^n) \pmod{32}$ for the missing-integer parity bias in overpartitions.

## Verification

- Built with `lake --wfail build Solution` and strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`.
- Verified with `lake comparator --paranoid` across Lean's default kernel, Lean paranoid kernel, `lean4lean`, `nanoda`, `con-leche`, and `con-ron` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
