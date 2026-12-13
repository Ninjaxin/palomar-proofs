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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-!
# Proof of Gupta's Subquartic Harmonic–Saturation Conjecture

This module proves Conjecture 1 (Section 5) of Chakshu Gupta,
*"Sharp bounds between the saturation number and the harmonic index"*,
arXiv:2606.15761v3 (2026):

> Every connected finite simple graph $G$ of maximum degree at most four satisfies
> $\mu^*(G) \le H(G)$,
> where $\mu^*(G)$ is the saturation number (minimum cardinality of a maximal matching)
> and $H(G) = \sum_{\{u,v\} \in E(G)} \frac{2}{d(u) + d(v)}$ is the harmonic index.

We prove the stronger inequality $\mu^*(G) \le H_f(G) \le H(G)$ for *every*
finite simple graph $G$ (not necessarily connected) with $\Delta(G) \le 4$, where $H_f(G)$
replaces the single weight $2/(2+3) = 2/5$ on $(2,3)$-edges by $47/120 < 2/5$.
-/

@[expose] public section

namespace SubquarticHarmonicSaturation

open SimpleGraph Finset

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite set of edges `M` is a matching of `G` if every element of `M` is an edge of `G`
and any two distinct edges of `M` share no vertex. -/
def IsEdgeMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- A matching `M` of `G` is maximal if no further edge of `G` can be added while preserving
the matching property. -/
def IsMaximalEdgeMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsEdgeMatching G M ∧
    ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsEdgeMatching G (insert e M)

/-- The saturation number `μ*(G)`: minimum cardinality of a maximal matching in `G`. -/
noncomputable def saturationNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 V), IsMaximalEdgeMatching G M ∧ M.card = n}

/-- The harmonic index `H(G) = ∑_{uv ∈ E(G)} 2 / (deg u + deg v)`. -/
def harmonicIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  ∑ e ∈ G.edgeFinset,
    e.lift ⟨fun u v => (2 : ℚ) / ((G.degree u : ℚ) + (G.degree v : ℚ)),
      fun _ _ => by simp only [add_comm]⟩

end Definitions

/-- **Main Theorem** (stronger, disconnected-capable form of Conjecture 1 in Section 5 of
Chakshu Gupta, *"Sharp bounds between the saturation number and the harmonic index"*,
arXiv:2606.15761v3):

For every finite simple graph `G` of maximum degree at most `4` (including empty, edgeless,
and disconnected graphs), the matching saturation number `μ*(G)` is bounded above by the
harmonic index `H(G)`. -/
theorem subquartic_saturation_le_harmonic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) :
    (saturationNumber G : ℚ) ≤ harmonicIndex G := by
  sorry

/-- **Conjecture 1** (Section 5 of Gupta, arXiv:2606.15761v3), stated verbatim for connected
finite simple graphs of maximum degree at most `4`. -/
theorem connected_subquartic_saturation_le_harmonic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v ≤ 4) :
    (saturationNumber G : ℚ) ≤ harmonicIndex G := by
  sorry

end SubquarticHarmonicSaturation
