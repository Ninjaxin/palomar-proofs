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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Disproof of Conjecture 3.3 of arXiv:2612.02839v1 (Vertex-Weighted Graph Burning)

Statement file (`Challenge.lean`) for the disproof of Conjecture 3.3 of:
  Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and Mohammad Reza Rahmani,
  "Vertex-Weighted Graph Burning: Bounds and Algorithms",
  arXiv:2612.02839v1 [cs.DS], 01 Dec 2026.

Conjecture 3.3 asserts that every finite connected simple graph `G` of order `n` with positive
integer vertex weights `w : V → ℤ_{>0}` satisfies
  `b_w(G) ≤ ⌈√(n · w_max)⌉`,
where `w_max = max_{v ∈ V} w(v)` and `b_w(G)` is the vertex-weighted burning number (Definition 2.1).
-/

@[expose] public section

namespace VertexWeightedBurning

open SimpleGraph

/-- The state of a vertex during the vertex-weighted burning process (Definition 2.1).
`inactive` means not yet activated; `active rem` means activated with remaining resistance `rem`
(`rem = 0` means burned). -/
inductive VertexState where
  | inactive : VertexState
  | active (rem : ℕ) : VertexState
  deriving DecidableEq

/-- A vertex is active iff its state is `active rem` for some `rem : ℕ`. -/
def IsActive : VertexState → Prop
  | .inactive => False
  | .active _ => True

/-- Legality of selecting source `src` in a round starting from state `s`:
at most one vertex that is inactive at the start of the round may be selected (Definition 2.1). -/
def LegalStep {V : Type*} (s : V → VertexState) (src : Option V) : Prop :=
  ∀ v, src = some v → s v = .inactive

/-- One round of the vertex-weighted burning process (Definition 2.1).
- Each active vertex with remaining resistance `k + 1` decreases its resistance to `k`.
- Those whose resistance reaches `0` (i.e. `s u = .active 1`) burn and transmit to all neighbors.
- Concurrently, an inactive vertex selected as source or receiving fire becomes `active (w v)`
  (its resistance is not decreased in its activation round).
- Burned vertices (`active 0`) remain burned with zero resistance. -/
noncomputable def burningStep {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (s : V → VertexState) (src : Option V) (v : V) : VertexState :=
  open scoped Classical in
  match s v with
  | .active 0 => .active 0
  | .active (k + 1) => .active k
  | .inactive =>
    if src = some v ∨ ∃ u, G.Adj u v ∧ s u = .active 1 then
      .active (w v)
    else
      .inactive

/-- State of all vertices after `r` rounds under schedule `sched`, where `sched r` is the
optional source selected in round `r` (for `r ≥ 1`). At `r = 0` all vertices are inactive. -/
noncomputable def stateAfter {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (sched : ℕ → Option V) : ℕ → (V → VertexState)
  | 0 => fun _ => .inactive
  | r + 1 => burningStep G w (stateAfter G w sched r) (sched (r + 1))

/-- A schedule is legal for `B` rounds if every chosen source in rounds `1, ..., B` is inactive
at the start of its round. -/
def IsLegalSchedule {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (sched : ℕ → Option V) (B : ℕ) : Prop :=
  ∀ r, r < B → LegalStep (stateAfter G w sched r) (sched (r + 1))

/-- A schedule legally completes the burning process on `G` by round `B`. -/
def CompletesBy {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (sched : ℕ → Option V) (B : ℕ) : Prop :=
  IsLegalSchedule G w sched B ∧ ∀ v, IsActive (stateAfter G w sched B v)

/-- The vertex-weighted burning number `b_w(G)` (Definition 2.1): the minimum completion round
over all legal burning schedules. -/
noncomputable def vertexWeightedBurningNumber {V : Type*} (G : SimpleGraph V) (w : V → ℕ) : ℕ :=
  sInf { B : ℕ | ∃ sched, CompletesBy G w sched B }

/-- Maximum vertex weight `w_max = max_{v ∈ V} w(v)`. -/
def maxWeight {V : Type*} [Fintype V] [Nonempty V] (w : V → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty w

/-- Adjacency relation of the comb-like tree `T_t` on `5t` vertices:
a path spine `0 - 1 - ... - (t - 1)` with two pendant paths of length `2` attached to every spine
vertex `i < t`: `i - (t + 4i) - (t + 4i + 1)` and `i - (t + 4i + 2) - (t + 4i + 3)`. -/
def combEdge (t : ℕ) (u v : Fin (5 * t)) : Prop :=
  (u.val < t ∧ v.val < t ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
  (∃ i < t,
    (u.val = i ∧ (v.val = t + 4 * i ∨ v.val = t + 4 * i + 2)) ∨
    (v.val = i ∧ (u.val = t + 4 * i ∨ u.val = t + 4 * i + 2)) ∨
    (u.val = t + 4 * i ∧ v.val = t + 4 * i + 1) ∨
    (v.val = t + 4 * i ∧ u.val = t + 4 * i + 1) ∨
    (u.val = t + 4 * i + 2 ∧ v.val = t + 4 * i + 3) ∨
    (v.val = t + 4 * i + 2 ∧ u.val = t + 4 * i + 3))

/-- The finite simple graph `T_t` on `5t` vertices. -/
def combTree (t : ℕ) : SimpleGraph (Fin (5 * t)) where
  Adj := combEdge t
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu, hv, h1 | h2⟩ | ⟨i, hi, hcase⟩
    · exact Or.inl ⟨hv, hu, Or.inr h1⟩
    · exact Or.inl ⟨hv, hu, Or.inl h2⟩
    · right; refine ⟨i, hi, ?_⟩
      rcases hcase with h | h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, _, h1 | h2⟩ | ⟨i, hi, hcase⟩
    · omega
    · omega
    · rcases hcase with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩

/-- **Disproof of Conjecture 3.3 of arXiv:2612.02839v1**:
There exists a finite connected simple graph `G` (in fact the 20-vertex tree `T_4`) with positive
integer vertex weights `w` such that `b_w(G) > ⌈√(n · w_max)⌉`. -/
theorem disproof_conjecture_3_3 :
    ¬ (∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (_ : G.Connected)
        (w : Fin n → ℕ) (_ : ∀ v, 0 < w v),
        vertexWeightedBurningNumber G w ≤
          Nat.ceil (Real.sqrt ((n : ℝ) * (maxWeight w : ℝ)))) := by
  sorry

/-- Exact burning number of `T_4` (`n = 20`) with uniform vertex weight `W = 5`:
`b_w(T_4) = 11 > 10 = ⌈√(20 · 5)⌉`. -/
theorem burningNumber_T4_eq_11 :
    vertexWeightedBurningNumber (combTree 4) (fun _ => 5) = 11 := by
  sorry

/-- **Infinite Family Counterexample Theorem**:
For every integer `m ≥ 1`, the connected tree `T_{3m+1}` on `n = 15m + 5` vertices with uniform
weight `W = 4m + 1` (so `1 ≤ W < n` and `w_max = W`) satisfies `b_w(T_{3m+1}) ≥ 8m + 3 > ⌈√(n · w_max)⌉`
and `16 · n · w_max < 15 · (b_w(T_{3m+1}))^2`, i.e., `b_w(T_{3m+1}) > (4 / √15) · √(n · w_max)`. -/
theorem infinite_counterexample_family (m : ℕ) (hm : 1 ≤ m) :
    let t := 3 * m + 1
    let n := 5 * t
    let W := 4 * m + 1
    let w : Fin n → ℕ := fun _ => W
    (combTree t).IsTree ∧
    (∀ v, 0 < w v) ∧
    maxWeight w = W ∧
    8 * m + 3 ≤ vertexWeightedBurningNumber (combTree t) w ∧
    Nat.ceil (Real.sqrt ((n : ℝ) * (maxWeight w : ℝ))) ≤ 8 * m + 2 ∧
    Nat.ceil (Real.sqrt ((n : ℝ) * (maxWeight w : ℝ))) <
      vertexWeightedBurningNumber (combTree t) w ∧
    16 * (n * maxWeight w) < 15 * (vertexWeightedBurningNumber (combTree t) w) ^ 2 := by
  sorry

end VertexWeightedBurning
