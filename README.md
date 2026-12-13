# Quantitative Disproof of Conjecture 24 of Allen–Böttcher–Clemens–Hamann–Skokan–Taraz (`arXiv:2607.03243v1`)

Standalone Lean 4 (`v4.35.0`) formalization and quantitative disproof of **Conjecture 24** (Section 6) from:

> Peter Allen, Julia Böttcher, Dennis Clemens, Fabian Hamann, Jozef Skokan, and Anusch Taraz, *On Ramsey-type problems for paths and cycles with few colour changes*, [arXiv:2607.03243v1](https://arxiv.org/abs/2607.03243) [math.CO], July 2026.

## Main Results

Conjecture 24 asserts that $R_k^k(C_n) = n$ for all $k, n \in \mathbb{N}$. Using balanced blow-ups of an explicit $1$-factorization of $K_{k+1}$ and a monochromatic-arc decomposition analysis, we prove:

1. **Quantitative linear lower bound for all odd $k \ge 3$ and all $n \ge k + 1$ (`cycleColorChangeRamsey_odd_lower_bound`):**
   $$R_k^k(C_n) \ge n + \left\lfloor \frac{n - 1}{k} \right\rfloor > n.$$
   In particular, for the central case $k = 3$ (`cycleColorChangeRamsey_three_lower_bound`), $R_3^3(C_n) \ge n + \lfloor (n - 1) / 3 \rfloor$ for all $n \ge 4$.
2. **Exact threshold values (`cycleColorChangeRamsey_odd_exact_base`, `cycleColorChangeRamsey_three_four`):**
   $$R_k^k(C_{k+1}) = k + 2 \quad (\text{every odd } k \ge 3), \qquad R_3^3(C_4) = 5.$$
3. **Refutation of Conjecture 24 & Spanning Lower Bound (`disprove_conjecture24`, `spanningCycleColorChanges_odd_ge`):**
   Refutes Conjecture 24 and proves $\kappa_k(C_n) \ge k + 1$ for every odd $k \ge 3$ and $n \ge k + 1$.

## Verification

- Built with `lake --wfail build Solution` and strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`.
- Verified with 6-kernel `lake comparator --paranoid` using only `[propext, Classical.choice, Quot.sound]`.
