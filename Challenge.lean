/-
Copyright 2026 Yuji Tsuzuki and The Formal Conjectures Authors.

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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Written on the Wall II (Graffiti.pc) — Conjecture 418b

Statement file (`Challenge.lean`) matching `google-deepmind/formal-conjectures`,
`FormalConjectures/WrittenOnTheWallII/GraphConjecture418b.lean` verbatim, together with the
stronger `n ≥ 2` statement and the sharp additive bound for non-regular connected graphs.

*Reference:*
- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc*, Conjecture 418b,
  https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in `D` or adjacent to
a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An independent dominating set of `G`. -/
def IsIndepDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  G.IsIndepSet D ∧ G.IsDominating D

/-- An `n`-element independent dominating set of `G`. -/
@[mk_iff]
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet (D : Set α)
  isDominating : G.IsDominating (D : Set α)
  card_eq : D.card = n

/-- The independent domination number `i(G)`. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/-- A family of vertex-disjoint paths covering all vertices of `G`. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf {k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P}

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture418b

open SimpleGraph

/--
**Stronger sharp additive bound for non-regular connected graphs**:
For every finite simple connected non-regular graph `G` on `n ≥ 2` vertices, where `A` is the
set of minimum-degree vertices and `N(A)` is its open neighborhood:
- if `E(G[N(A)])` is empty, `i(G) ≤ α(G[V - A])`;
- if `E(G[N(A)])` is nonempty, `i(G) ≤ α(G[V - A]) + |E(G[N(A)])| + p(G) - 1`.
-/
theorem conjecture418b_nonregular_additive {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α)
    (hnonreg : (Finset.univ.filter fun v => G.degree v = G.minDegree) ≠ Finset.univ) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    G.indepDominationNumber ≤
      (G.induce (↑Aᶜ : Set α)).indepNum +
        if (internalEdges G (N A)).card = 0 then 0
        else (internalEdges G (N A)).card + G.pathCoverNumber - 1 := by
  sorry

/--
**Written on the Wall II, Conjecture 418b (for all connected graphs on `n ≥ 2` vertices):**
$$i(G) \le \alpha(G[V - A]) + |E(G[N(A)])| \cdot p(G).$$
-/
theorem conjecture418b_of_one_lt_card {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    G.indepDominationNumber ≤
      (G.induce (↑Aᶜ : Set α)).indepNum + (internalEdges G (N A)).card * G.pathCoverNumber := by
  sorry

/--
WOWII [Conjecture 418b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[V - A]) + |E(G[N(A)])| \, p(G),$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $\alpha(H)$ is the independence number of $H$, $A$ is the set of vertices of minimum degree,
$N(S)$ is the set of vertices adjacent to a vertex of $S$, and $p(G)$ is the path covering number.
-/
theorem conjecture418b {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    G.indepDominationNumber ≤
      (G.induce (↑Aᶜ : Set α)).indepNum + (internalEdges G (N A)).card * G.pathCoverNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture418b
