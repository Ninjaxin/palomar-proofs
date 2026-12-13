# Proof of Written on the Wall II (Graffiti.pc) Conjecture #242

Standalone Lean 4 (`v4.35.0`) formalization and complete proof of **Written on the Wall II (Graffiti.pc) Conjecture #242** (open since 2007; open in `google-deepmind/formal-conjectures` PR #8788), together with a strictly stronger sharp integer diameter bound.

## Main Results

For every nontrivial finite tree $G$, letting $S = N[D_2]$ be the closed neighborhood of the set $D_2$ of vertices of degree $2$, $c(G[S])$ the number of connected components of $G[S]$, and $\gamma_t(G)$ the total domination number of $G$:

1. **`WrittenOnTheWallII.GraphConjecture242.strong_diameter_bound`**:
   $$c(G[S]) + \operatorname{diam}(G) \le 2\,\gamma_t(G)$$
   (attaining equality on $P_4$, where $c = 1$, $\operatorname{diam} = 3$, $\gamma_t = 2$).
2. **`WrittenOnTheWallII.GraphConjecture242.conjecture242`** (exact type match with `FormalConjectures/WrittenOnTheWallII/GraphConjecture242.lean`):
   $$\frac{c(G[S]) + \operatorname{ecc}_{\mathrm{avg}}(G)}{2} \le \gamma_t(G).$$

## Verification

- Built with `lake --wfail build Solution` and strict `-DwarningAsError=true -D linter.unusedVariables=true -D linter.unusedTactic=true`.
- Verified with `lake comparator --paranoid` across Lean's default kernel, Lean paranoid kernel, `lean4lean`, `nanoda`, `con-leche`, and `con-ron` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
