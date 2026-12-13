/-
Copyright 2026 Yuji Tsuzuki.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Written on the Wall II — Conjecture 242

Challenge specification for **Written on the Wall II (Graffiti.pc) Conjecture #242**,
together with a strictly stronger sharp integer diameter bound:

For every nontrivial finite tree $G$, letting $S = N[D_2]$ be the closed neighborhood of the
set $D_2$ of vertices of degree $2$,
$$
  c(G[S]) + \operatorname{diam}(G) \le 2\,\gamma_t(G),
$$
where $c(G[S])$ is the number of connected components of $G[S]$ and $\gamma_t(G)$ is the
total domination number of $G$. Since $\operatorname{ecc}_{\mathrm{avg}}(G) \le
\operatorname{diam}(G)$, this immediately implies Conjecture #242:
$$
  \frac{c(G[S]) + \operatorname{ecc}_{\mathrm{avg}}(G)}{2} \le \gamma_t(G).
$$

*References:*
- [Ermelinda DeLaViña, Written on the Wall II (Conjecture #242)](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
- `google-deepmind/formal-conjectures` PR #8788 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture242.lean`)
-/

@[expose] public section

namespace SimpleGraph

/-- The vertices of degree exactly `d`. -/
def verticesOfDegree {α : Type*} [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (d : ℕ) : Set α :=
  {v | G.degree v = d}

/-- The vertices adjacent to at least one member of `S`.
A member of `S` is included when it is adjacent to another member of `S`. -/
def openNeighborhoodOf {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | ∃ w ∈ S, G.Adj v w}

/-- The union of `S` with its open neighborhood. -/
def closedNeighborhoodOf {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  S ∪ G.openNeighborhoodOf S

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex in `D`. -/
def IsTotalDominating {α : Type*} (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet {α : Type*} {G : SimpleGraph α} (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-- The average eccentricity of a graph `G`: the mean of `G.eccent v` over all vertices,
converted to a real number. Returns 0 if the graph has no vertices. -/
noncomputable def averageEccentricity {α : Type*} [Fintype α] (G : SimpleGraph α) : ℝ :=
  (∑ v : α, (G.eccent v).toNat) / (Fintype.card α : ℝ)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture242

open SimpleGraph

/--
**Stronger sharp integer diameter bound for Written on the Wall II Conjecture 242.**

In a nontrivial finite tree $G$, letting $S = N[D_2]$ be the closed neighborhood of the set of
vertices of degree $2$, the number of connected components of $G[S]$ plus the diameter of $G$ is
at most twice the total domination number of $G$:
$$
  c(G[S]) + \operatorname{diam}(G) \le 2\,\gamma_t(G).
$$
Equality is attained by the $4$-vertex path $P_4$ ($c = 1$, $\operatorname{diam} = 3$,
$\gamma_t = 2$).
-/
theorem strong_diameter_bound {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) :
    let S := G.closedNeighborhoodOf (G.verticesOfDegree 2)
    Nat.card (G.induce S).ConnectedComponent + G.diam ≤ 2 * G.totalDominationNumber := by
  sorry

/--
**Written on the Wall II — Conjecture 242.**

In a nontrivial finite tree, let $S$ be the vertices of degree two. The total
domination number is at least half the sum of the number of components induced by the
closed neighborhood of $S$ and the average vertex eccentricity.
-/
theorem conjecture242 {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) :
    let S := G.closedNeighborhoodOf (G.verticesOfDegree 2)
    ((Nat.card (G.induce S).ConnectedComponent : ℝ) + G.averageEccentricity) / 2 ≤
      (G.totalDominationNumber : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture242
