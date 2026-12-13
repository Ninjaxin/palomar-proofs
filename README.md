# Complete Resolution & Multi-Dimensional Disproof of Section 4 of Maki (`arXiv:2612.03786v1`)

Standalone Lean 4 (`v4.35.0`) formalization refuting **Conjecture 4.2**, **Theorem 4.3**, **Corollary 4.5**, **Corollary 4.6**, and the **Section 4 Example** ($W = 5\mathbb{N}_0 + \{0, 1\}$) of:

> Takuto Maki, *Extremal elements of the family of subtraction sets with common $\mathcal{P}$-positions in subtraction games*, [arXiv:2612.03786v1](https://arxiv.org/abs/2612.03786) [math.CO], 2 Dec 2026.

## Main Results

1. **Exact Necessary & Sufficient Replacement Theorem (`isMinInSubFamily_iff_subset_essentialMoves`, `exists_minInSubFamily_iff`):**
   Defining essential moves $\operatorname{Ess}(W) := \{s \in M \mid \exists w \in W,\; (\{w + s\} - M) \cap W = \{w\}\}$ ($M = (W - W)^c$), for every $n \ge 1$ and $S \in \mathscr{S}(W)$, $S$ is minimum in $\mathscr{S}(W)$ iff $S \subseteq \operatorname{Ess}(W)$, and $\mathscr{S}(W)$ has a minimum element iff $\operatorname{Ess}(W) \in \mathscr{S}(W)$.
2. **Instant Refutation via Maki's Own Example (`maki_example_has_min_element`):**
   For $W = 5\mathbb{N}_0 + \{0, 1\}$ (where Maki claimed $\mathscr{S}(W)$ has no minimum assuming Conjecture 4.2), $S = \{2, 3\}$ IS the unique minimum element of $\mathscr{S}(W)$, while $(S - M) \cap W = \{0, 1\} \ne \{0\}$ and $W \setminus \{0\}$ is not reflexive.
3. **Unbounded Multi-Dimensional Refutation (`not_conjecture_4_2`, `conjecture_4_2_unbounded_failure`, `not_theorem_4_3_conclusion`, `not_corollary_4_5_conclusion`, `not_corollary_4_6_conclusion`):**
   In every dimension $n \ge 1$, the two-element minimum subtraction sets $S_{n,m} = \{(m+1)e_0, (2m+1)e_0\}$ for $W_{n,m} = \{x \mid x_0 \bmod (3m+2) \le m\}$ achieve $|(S_{n,m} - M_{n,m}) \cap W_{n,m}| = m + 1 \to \infty$ and refute Conjecture 4.2, Theorem 4.3, Corollary 4.5, and Corollary 4.6 unconditionally.

## Verification

- Built with `lake --wfail build Solution` and strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`.
- Verified with `lake comparator --paranoid` across all **6 independent kernels** (`Lean` default, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) using only `[propext, Classical.choice, Quot.sound]`.
