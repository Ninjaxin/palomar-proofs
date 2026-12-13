# Disproof of Conjecture 3.7 of Booth & Vraciu (`arXiv:2612.00554v1`)

Standalone Lean 4 (`v4.35.0`) formalization and unconditional pure-kernel disproof of **Conjecture 3.7** from:

> Matthew Davidson Booth and Adela Vraciu, *A family of matrices detecting the weak Lefschetz property for monomial almost complete intersections in three variables*, [arXiv:2612.00554v1](https://arxiv.org/abs/2612.00554) [math.AC], Nov 30 / Dec 2, 2026.

## Main Results

Over **every field $\mathbb{F}$ of characteristic zero**, for **both parities $\varepsilon \in \{0, 1\}$**, and even under the **full geometric Assumptions 1.2 and Notation 2.4** of Booth–Vraciu:

- **Smallest counterexample (`(K, L, a₃) = (5, 10, 5)`, $20 \times 20$ matrix, $(a_1, a_2, a_3) = (10, 15, 5)$):** Conjecture 3.7 predicts degree $82$, whereas $\deg(\det A^{(\varepsilon)}(t)) \ge 83$ (in fact $83$) for both $\varepsilon = 0$ and $\varepsilon = 1$.
- **Larger gap (`(K, L, a₃) = (6, 12, 6)`, $24 \times 24$ matrix, $(a_1, a_2, a_3) = (12, 18, 6)$):** Conjecture 3.7 predicts degree $117$, whereas $\deg(\det A^{(\varepsilon)}(t)) \ge 120$ (exceeding the conjecture by at least $3$) for both $\varepsilon = 0$ and $\varepsilon = 1$.
- **Why Conjecture 3.7 fails:** Along the boundary $L = 2K, a_3 = K$, the true degree follows $3K^2 + \lfloor K^2 / 3 \rfloor$, which accidentally coincides with Booth–Vraciu's linear excess $3K^2 + 2K - 3$ at $K = 2, 3, 4$ ($13, 30, 53$) and diverges quadratically starting at $K = 5$.

## Verification

- Zero `sorry`, zero `native_decide`, zero `set_option`.
- Verified with `lake --wfail build Solution`, strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`, Palomar live metadata validators, and 6-kernel `lake comparator --paranoid` using only `[propext, Classical.choice, Quot.sound]`.
