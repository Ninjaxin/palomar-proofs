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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Proof of Conjecture 5.5 of Büyükçolak & Kuenzel (arXiv:2612.08962v1)

Challenge specification for **Conjecture 5.5** of Yasemin Büyükçolak and Kirsti Kuenzel,
*Girth Bounds for Well-ve-Covered Graphs*,
[arXiv:2612.08962v1](https://arxiv.org/abs/2612.08962) [math.CO] (05 Dec 2026).

In a finite, simple, undirected graph $G = (V, E)$, a vertex $v$ *ve-dominates* an edge
$u w \in E$ if $v \in N[u] \cup N[w]$. A set $D \subseteq V$ is *ve-dominating* if every
edge of $G$ is ve-dominated by some vertex of $D$, and *minimal independent ve-dominating*
if $D$ is independent, ve-dominating, and no proper subset of $D$ is ve-dominating. A graph
$G$ is *well-ve-covered* if all its minimal independent ve-dominating sets have the same
cardinality.

Büyükçolak and Kuenzel proved that every connected well-ve-covered graph $G$ with minimum
degree $\delta(G) \ge 2$ satisfies $g(G) \le 9$, with equality if and only if $G \cong C_9$,
and posed **Conjecture 5.5**: there is no connected well-ve-covered graph $G$ with
$\delta(G) \ge 2$ and $g(G) = 8$.

We prove the stronger structural theorem (`wellVeCovered_egirth_ge_eight_iso_C9`): every
finite, simple, connected, well-ve-covered graph $G$ with $\delta(G) \ge 2$ and
$\operatorname{egirth}(G) \ge 8$ is isomorphic to $C_9$. In particular, no such graph has
girth $8$ (`conjecture_5_5`), and every such graph with $g(G) \ge 8$ has $g(G) = 9$
(`wellVeCovered_girth_ge_eight_eq_nine`). We also verify that $C_9$ itself satisfies all
hypotheses (`cycleGraph_nine_satisfies_hypotheses`).
-/

@[expose] public section

namespace WellVeCoveredGirth8

open SimpleGraph Finset

section Definitions

variable {V : Type*}

/-- A vertex `v` ve-dominates an edge `u ~ w` if `v ∈ N[u] ∪ N[w]`, i.e., `v` is
incident to the edge or adjacent to one of its endpoints. -/
def VeDominatesEdge (G : SimpleGraph V) (v u w : V) : Prop :=
  v = u ∨ G.Adj v u ∨ v = w ∨ G.Adj v w

/-- A set `D : Finset V` is a ve-dominating set of `G` if every edge of `G` is
ve-dominated by some vertex of `D`. -/
def IsVeDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ u w : V, G.Adj u w → ∃ v ∈ D, VeDominatesEdge G v u w

/-- A set `D : Finset V` is an independent set of `G` if no two vertices in `D` are adjacent. -/
def IsIndepFinset (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ u ∈ D, ∀ w ∈ D, ¬ G.Adj u w

/-- A set `D : Finset V` is a minimal independent ve-dominating set of `G` if it is
independent, ve-dominating, and no proper subset of `D` is ve-dominating. -/
def IsMinIndepVeDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsIndepFinset G D ∧ IsVeDominating G D ∧ ∀ D' ⊂ D, ¬ IsVeDominating G D'

/-- A graph `G` is well-ve-covered if all its minimal independent ve-dominating sets
have the same cardinality. -/
def IsWellVeCovered (G : SimpleGraph V) : Prop :=
  ∀ D₁ D₂ : Finset V,
    IsMinIndepVeDominating G D₁ → IsMinIndepVeDominating G D₂ → D₁.card = D₂.card

end Definitions

/-- **Main Structural Theorem (resolving Conjecture 5.5 of Büyükçolak & Kuenzel, arXiv:2612.08962v1):**
Every finite, simple, connected, well-ve-covered graph `G` with `δ(G) ≥ 2` and `egirth G ≥ 8`
is isomorphic to the 9-cycle `C₉`. -/
theorem wellVeCovered_egirth_ge_eight_iso_C9 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth) :
    Nonempty (G ≃g cycleGraph 9) := by
  sorry

/-- **Conjecture 5.5 of Büyükçolak & Kuenzel (arXiv:2612.08962v1):**
There is no finite, simple, connected, well-ve-covered graph `G` with `δ(G) ≥ 2` and `g(G) = 8`. -/
theorem conjecture_5_5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) :
    G.girth ≠ 8 := by
  sorry

/-- **Corollary (girth classification for `g(G) ≥ 8`):**
Every finite, simple, connected, well-ve-covered graph `G` with `δ(G) ≥ 2` and `g(G) ≥ 8`
has `g(G) = 9` (and in fact is isomorphic to `C₉`). -/
theorem wellVeCovered_girth_ge_eight_eq_nine {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) (hg : 8 ≤ G.girth) :
    G.girth = 9 := by
  sorry

/-- **Sanity Check (non-vacuousness):**
The 9-cycle `cycleGraph 9` is connected, well-ve-covered, has `δ(C₉) = 2`, and `g(C₉) = 9`. -/
theorem cycleGraph_nine_satisfies_hypotheses :
    (cycleGraph 9).Connected ∧ IsWellVeCovered (cycleGraph 9) ∧
      2 ≤ (cycleGraph 9).minDegree ∧ (cycleGraph 9).girth = 9 := by
  sorry

end WellVeCoveredGirth8
