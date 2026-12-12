# Asymptotic Existence of Weighing Matrices $W(4m, w)$

Lean 4 (`v4.35.0`) formalization of Eades's 1976 theorem (Geramita–Seberry, Thm. 7.17), proving `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic` from `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/WeighingMatrix.lean`).

## Proof Overview

1. **Power-of-two order $W(4 \cdot 2^w, w)$:** Anticommuting signed-permutation Clifford families (`cliffordFamily_pow`).
2. **Odd-order $R$-symmetric $W(n, k^2)$:** Trivial for $k \in \{0, 1\}$, explicit circulant $W(7, 4)$ for $k = 2$, Seberry–Whiteman circulant $W(p^2+p+1, p^2)$ via $\mathbb{F}_{p^3}$ trace and quadratic character for odd primes $p$, closed under Kronecker products.
3. **Odd-multiplier $W(4N, w)$:** Lagrange's four-square theorem + fourfold Kronecker products + $4 \times 4$ Goethals–Seidel array.
4. **Asymptotic closure:** Sylvester's Frobenius coin lemma ($\gcd(2^w, N) = 1$) + direct sums.

## Verification

```bash
lake build Challenge
lake --wfail build Solution
lake comparator --config comparator.json
```

Author: **Yuji Tsuzuki** (AI-assisted; see `formalization.yaml`).
