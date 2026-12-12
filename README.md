# Solution to Problem 9.2 of arXiv:2612.03291v1 ($W \le \frac{5}{3} D$)

Lean 4 (`v4.35.0`) formalization and complete proof of **Problem 9.2** from:

> Clément Chardine,  
> *Recamán's sequence at high altitude*,  
> [arXiv:2612.03291v1](https://arxiv.org/abs/2612.03291) [math.CO], December 2, 2026.

## Result

In a $\pm 1$ walk $u : \mathbb{N} \to \mathbb{Z}$, time $s < t$ *witnesses* step $t$ (Definition 3.1) if
$$u_t = u_s + 1 \qquad \text{and} \qquad \sum_{s \le i < t} (u_i - u_s) = -1.$$
Among the first $N$ steps ($0 \le t < N$), let $W$ be the number of witnessed up-steps and $D$ the number of down-steps. Chardine proved $W \le 2 D$ (Proposition 7.2, `Dial 2`), showed that any bound $W \le c D$ (`Dial c`) yields reach rate $\rho \le \frac{c-1}{c+1}$ and Recamán growth $\limsup a(N)/N^2 \le \frac{c-1}{2(c+1)}$ (Theorem 7.1, the dial), and posed:

> **Problem 9.2 (open; probably the place to start).** Prove that $W \le c D$ for some $c < 2$.

We prove **`three_mul_W_le_five_mul_D`** ($3W \le 5D$, i.e. $W \le \frac{5}{3} D$ and **`dial_five_thirds`**: `Dial (5/3)`) for **every** $\pm 1$ walk $u$ and every $N \in \mathbb{N}$. Combined with Chardine's Theorem 7.1, this immediately improves the dial reach-rate bound from $\rho \le 1/3$ to **$\rho \le 1/4$** and the dial Recamán growth bound from $\limsup a(N)/N^2 \le 1/6$ to **$\limsup a(N)/N^2 \le 1/8$**.

### Proof Outline (Height-Indexed Discharging)

Partition down-steps and witnessed up-steps by height $r \in \mathbb{Z}$ into $D_r$ (down-steps $r \to r-1$), $R_r$ (witnessed *return* up-steps $(r-1) \to r$ preceded by a down-step $r \to r-1$), and $F_r$ (witnessed *first* up-steps $(r+1) \to (r+2)$ with no earlier down-step $(r+2) \to (r+1)$). Always $R_r \le D_r$, $F_r \le 1$, and $F_r = 1 \implies D_r \ge 1$. The only heights violating $3(R_r + F_r) \le 5 D_r$ are **bad heights** with $D_r = R_r = F_r = 1$ (excess $+1$), which split into two types by the unique $d \in D_r$ and $a \in R_r$:
- **Type A ($d + 1 < a$):** Parity forces $d + 3 \le a$ and a dip of area $\ge 4$ inside the witness window of $F_r$, requiring at least $3$ visits to $r + 1$ that each step down to $r$, giving $D_{r+1} \ge 3$. Send charge $1$ from $r$ to $r + 1$.
- **Type B ($a = d + 1$):** The witness window of $a$ spends area $\ge 3$ above $r - 2$ after its last visit to $r - 2$, forcing area $\ge 4$ below $r - 2$ before it. Hence $D_{r-2} \ge 1$ and $r - 2$ cannot be Type B. Send charge $1$ from $r$ to $r - 2$ if $r - 2$ is not bad; otherwise $r - 2$ is Type A (so $D_{r-1} \ge 3$), and send charge $1$ to $r - 1$.

Charge conservation holds globally, and every height satisfies $3(R_h + F_h) + \mathrm{inc}(h) - \mathrm{outg}(h) \le 5 D_h$, yielding $3 W \le 5 D$.

## Files

- `Challenge.lean`: Self-contained formalization of Definition 3.1, Section 7 (`W`, `D`, `Dial`), and the seven target theorems.
- `Solution.lean`: Complete discharging proof with zero `sorry` and standard Lean axioms only.
- `comparator.json`: Palomar Comparator configuration.
- `formalization.yaml`: Palomar metadata (`v0.4`).

## Verification

```bash
lake build Challenge
lake --wfail build Solution
lake comparator --config comparator.json
```

Author: **Yuji Tsuzuki** (AI-assisted; see `formalization.yaml`).
