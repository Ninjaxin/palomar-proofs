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
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic

/-!
# Disproof of Conjecture 3.3 of arXiv:2612.02839v1

This file formalizes a complete disproof of Conjecture 3.3 from:
  Ali Abdoli Masinan, Ayda Ataiy, Hourieh Mehrabiun, and Mohammad Reza Rahmani,
  "Vertex-Weighted Graph Burning: Bounds and Algorithms",
  arXiv:2612.02839v1 [cs.DS], 01 Dec 2026.

Conjecture 3.3 states that every connected finite simple graph `G` of order `n` with positive
integer vertex weights `w : V → ℤ_{>0}` satisfies
  `b_w(G) ≤ ⌈√(n · w_max)⌉`,
where `w_max = max_{v ∈ V} w(v)` and `b_w(G)` is the vertex-weighted burning number (Definition 2.1).

We construct an infinite family of connected trees `T_t` on `n = 5t` vertices: a path spine
`v_0 - v_1 - ... - v_{t-1}` with two pendant paths of length 2 attached to every spine vertex.
For every `m ≥ 1`, setting `t = 3m + 1` (`n = 15m + 5`) and uniform vertex weight `W = 4m + 1`:
1. `T_{3m+1}` is a connected finite simple tree on `n = 15m + 5` vertices.
2. Every closed ball of radius 1 in `T_t` meets the `4t`-element set `U` of non-spine vertices
   in at most 2 vertices.
3. Directly from Definition 2.1, any burning schedule on a uniformly weighted graph with weight `W`
   activates in `B ≤ 2W` rounds only vertices in the union of at most `B - W` closed radius-1 balls
   and at most `W` singletons, covering at most `2(B - W) + W ≤ 3W` vertices of `U`.
4. Since `3W = 12m + 3 < 12m + 4 = 4t = |U|`, no legal burning schedule completes in `≤ 2W = 8m + 2`
   rounds, so `b_w(T_{3m+1}) ≥ 8m + 3`.
5. Meanwhile `n · W = (15m + 5)(4m + 1) ≤ (8m + 2)^2`, so `⌈√(n · w_max)⌉ ≤ 8m + 2 < b_w(T_{3m+1})`.
   In fact, `15 · (b_w(T_{3m+1}))^2 > 16 · n · w_max`, showing that `b_w(G) / √(n · w_max) > 4 / √15`
   and demonstrating that the `w_max = o(n)` hypothesis of Theorem 3.6 cannot be removed.
6. For `m = 1` (`T_4`, `n = 20`, `W = 5`), we exhibit an explicit 11-round legal burning schedule,
   establishing the exact value `b_w(T_4) = 11 > 10 = ⌈√(20 · 5)⌉`.
-/

@[expose] public section

namespace VertexWeightedBurning

open SimpleGraph

/-! ## Section 1: Exact Definition 2.1 of Vertex-Weighted Burning -/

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

instance (s : VertexState) : Decidable (IsActive s) := by
  cases s <;> unfold IsActive <;> infer_instance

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

/-- Memoized list-based state step on `Fin n` for fast kernel verification (`O(B · n²)`). -/
def stateArrStep {n : ℕ} (adjB : Fin n → Fin n → Bool) (w : Fin n → ℕ)
    (s : List VertexState) (src : Option (Fin n)) : List VertexState :=
  List.ofFn (fun v : Fin n =>
    match s.getD v.val .inactive with
    | .active 0 => .active 0
    | .active (k + 1) => .active k
    | .inactive =>
      if src == some v || (List.finRange n).any (fun u => adjB u v && (s.getD u.val .inactive == .active 1)) then
        .active (w v)
      else
        .inactive)

/-- Memoized list-based state after `r` rounds on `Fin n`. -/
def stateArr {n : ℕ} (adjB : Fin n → Fin n → Bool) (w : Fin n → ℕ)
    (sched : ℕ → Option (Fin n)) : ℕ → List VertexState
  | 0 => List.replicate n .inactive
  | r + 1 => stateArrStep adjB w (stateArr adjB w sched r) (sched (r + 1))

lemma stateArr_length {n : ℕ} (adjB : Fin n → Fin n → Bool) (w : Fin n → ℕ)
    (sched : ℕ → Option (Fin n)) (r : ℕ) :
    (stateArr adjB w sched r).length = n := by
  cases r <;> simp [stateArr, stateArrStep]

lemma stateAfter_eq_stateArr {n : ℕ} (G : SimpleGraph (Fin n))
    (adjB : Fin n → Fin n → Bool) (hadj : ∀ u v, G.Adj u v ↔ adjB u v = true)
    (w : Fin n → ℕ) (sched : ℕ → Option (Fin n)) (r : ℕ) :
    ∀ v : Fin n, stateAfter G w sched r v = (stateArr adjB w sched r).getD v.val .inactive := by
  induction r with
  | zero =>
    intro v
    simp [stateAfter, stateArr, List.getD_eq_getElem?_getD, v.isLt]
  | succ r ih =>
    intro v
    have hrhs : (stateArr adjB w sched (r + 1)).getD v.val .inactive =
        match (stateArr adjB w sched r).getD v.val .inactive with
        | .active 0 => .active 0
        | .active (k + 1) => .active k
        | .inactive =>
          if (sched (r + 1) == some v) ||
              (List.finRange n).any (fun u => adjB u v &&
                ((stateArr adjB w sched r).getD u.val .inactive == .active 1)) then
            .active (w v)
          else
            .inactive := by
      simp only [stateArr, stateArrStep]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [v.isLt, ↓reduceDIte, Option.getD_some, Fin.eta]
    rw [hrhs]
    change burningStep G w (stateAfter G w sched r) (sched (r + 1)) v = _
    unfold burningStep
    rw [ih v]
    cases hs : (stateArr adjB w sched r).getD v.val .inactive with
    | active rem => cases rem <;> rfl
    | inactive =>
      have hiff : (sched (r + 1) = some v ∨
          ∃ u, G.Adj u v ∧ stateAfter G w sched r u = .active 1) ↔
          ((sched (r + 1) == some v) ||
            (List.finRange n).any (fun u => adjB u v &&
              ((stateArr adjB w sched r).getD u.val .inactive == .active 1))) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, ← hadj, ← ih]
      by_cases hp : sched (r + 1) = some v ∨ ∃ u, G.Adj u v ∧ stateAfter G w sched r u = .active 1
      · simp only [hp, hiff.mp hp, ↓reduceIte]
      · have hfalse : ((sched (r + 1) == some v) ||
            (List.finRange n).any (fun u => adjB u v &&
              ((stateArr adjB w sched r).getD u.val .inactive == .active 1))) = false := by
          cases hb : ((sched (r + 1) == some v) ||
            (List.finRange n).any (fun u => adjB u v &&
              ((stateArr adjB w sched r).getD u.val .inactive == .active 1)))
          · rfl
          · exact absurd (hiff.mpr hb) hp
        simp only [hp, hfalse, Bool.false_eq_true, ↓reduceIte]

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

lemma maxWeight_const {V : Type*} [Fintype V] [Nonempty V] (W : ℕ) :
    maxWeight (fun _ : V => W) = W := by
  unfold maxWeight
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun _ _ => le_rfl)
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact Finset.le_sup' (fun _ : V => W) (Finset.mem_univ v)

/-! ## Section 2: Sanity Check Against Figure 1 of arXiv:2612.02839v1 -/

section Figure1SanityCheck

private def P7AdjBool (u v : Fin 7) : Bool :=
  (u.val + 1 == v.val) || (v.val + 1 == u.val)

private def P7 : SimpleGraph (Fin 7) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private lemma P7_adj_iff (u v : Fin 7) : P7.Adj u v ↔ P7AdjBool u v = true := by
  simp [P7, P7AdjBool]

private def wFig1 (v : Fin 7) : ℕ := if v.val = 3 then 1 else 2

private def schedFig1 : ℕ → Option (Fin 7)
  | 1 => some ⟨2, by omega⟩
  | 2 => some ⟨6, by omega⟩
  | 3 => some ⟨0, by omega⟩
  | _ => none

/-- Exact verification of Figure 1 of arXiv:2612.02839v1: on `P_7` with `w(v_4)=1` and all other
weights `2`, selecting `(v_3, v_7, v_1, none)` is legal and produces the exact remaining-resistance
vector `(1, 1, 0, 0, 2, 2, 0)` at the end of round 4. -/
private theorem figure1_sanity_check :
    CompletesBy P7 wFig1 schedFig1 4 ∧
    (List.ofFn (stateAfter P7 wFig1 schedFig1 4)) =
      [.active 1, .active 1, .active 0, .active 0, .active 2, .active 2, .active 0] := by
  have h1 : ∀ r < 4, ∀ v, schedFig1 (r + 1) = some v →
      (stateArr P7AdjBool wFig1 schedFig1 r).getD v.val .inactive = .inactive := by
    intro r hr v hv
    interval_cases r <;> simp [schedFig1] at hv
    all_goals subst hv; decide
  have h2 : ∀ v : Fin 7,
      IsActive ((stateArr P7AdjBool wFig1 schedFig1 4).getD v.val .inactive) := by
    decide
  have h3 : stateArr P7AdjBool wFig1 schedFig1 4 =
      [.active 1, .active 1, .active 0, .active 0, .active 2, .active 2, .active 0] := by
    decide
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro r hr v hv
    rw [stateAfter_eq_stateArr P7 P7AdjBool P7_adj_iff]
    exact h1 r hr v hv
  · intro v
    rw [stateAfter_eq_stateArr P7 P7AdjBool P7_adj_iff]
    exact h2 v
  · have heq : List.ofFn (stateAfter P7 wFig1 schedFig1 4) =
        stateArr P7AdjBool wFig1 schedFig1 4 := by
      apply List.ext_getElem
      · simp [stateArr_length]
      · intro i hi1 hi2
        rw [List.getElem_ofFn, stateAfter_eq_stateArr P7 P7AdjBool P7_adj_iff]
        simp [List.getD_eq_getElem?_getD, hi2]
    rw [heq, h3]

end Figure1SanityCheck

/-! ## Section 3: General Properties of Vertex-Weighted Burning -/

lemma isActive_burningStep {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (s : V → VertexState) (src : Option V) (v : V) (h : IsActive (s v)) :
    IsActive (burningStep G w s src v) := by
  unfold burningStep
  cases hs : s v with
  | inactive => simp [hs, IsActive] at h
  | active rem =>
    cases rem with
    | zero => simp [IsActive]
    | succ k => simp [IsActive]

lemma isActive_mono {V : Type*} (G : SimpleGraph V) (w : V → ℕ)
    (sched : ℕ → Option V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (v : V)
    (ha : IsActive (stateAfter G w sched r₁ v)) :
    IsActive (stateAfter G w sched r₂ v) := by
  induction h with
  | refl => exact ha
  | step _ ih => exact isActive_burningStep G w _ _ v ih

/-- Auxiliary recursive state for constructing the greedy `|V|`-round burning schedule. -/
private noncomputable def greedyState {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) (e : Fin (Fintype.card V) ≃ V) :
    ℕ → (V → VertexState)
  | 0 => fun _ => .inactive
  | r + 1 =>
    open scoped Classical in
    let s := greedyState G w e r
    let src : Option V :=
      if h : r < Fintype.card V then
        if s (e ⟨r, h⟩) = .inactive then some (e ⟨r, h⟩) else none
      else none
    burningStep G w s src

/-- Auxiliary greedy schedule: in round `r + 1`, pick `e r` if it is inactive. -/
private noncomputable def greedySched {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) (e : Fin (Fintype.card V) ≃ V) :
    ℕ → Option V
  | 0 => none
  | r + 1 =>
    open scoped Classical in
    if h : r < Fintype.card V then
      if greedyState G w e r (e ⟨r, h⟩) = .inactive then some (e ⟨r, h⟩) else none
    else none

private lemma greedyState_eq_stateAfter {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℕ) (e : Fin (Fintype.card V) ≃ V) (r : ℕ) :
    greedyState G w e r = stateAfter G w (greedySched G w e) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [greedyState, stateAfter, greedySched, ih]

/-- Every finite graph has a legal burning schedule completing in at most `|V|` rounds. -/
lemma exists_completesBy_card {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ) :
    ∃ sched, CompletesBy G w sched (Fintype.card V) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨greedySched G w e, ?_, ?_⟩
  · intro r hr v hv
    rw [← greedyState_eq_stateAfter]
    simp only [greedySched, hr, ↓reduceDIte] at hv
    split_ifs at hv with hia
    have hveq : e ⟨r, hr⟩ = v := Option.some.inj hv
    rw [← hveq]; exact hia
  · intro v
    let idx := e.symm v
    have hidx : idx.val < Fintype.card V := idx.isLt
    have hact_step : IsActive (stateAfter G w (greedySched G w e) (idx.val + 1) v) := by
      have hv_eq : e ⟨idx.val, hidx⟩ = v := by simp [idx]
      rw [← greedyState_eq_stateAfter]
      simp only [greedyState, hidx, ↓reduceDIte, hv_eq]
      cases hs : greedyState G w e idx.val v with
      | inactive =>
        simp [burningStep, hs, IsActive]
      | active rem =>
        have : IsActive (greedyState G w e idx.val v) := by simp [hs, IsActive]
        exact isActive_burningStep G w _ _ v this
    exact isActive_mono G w (greedySched G w e) (Nat.succ_le_of_lt hidx) v hact_step

/-- **Activation-time bound for uniform vertex weight `W`**:
if vertex `v` is in state `active k` at round `r` and `k + r ≤ W + d`, then `v` was already
active by round `d`. -/
lemma active_by_round_of_rem_add_round {V : Type*} (G : SimpleGraph V) (W : ℕ)
    (sched : ℕ → Option V) (d : ℕ) :
    ∀ r v k, stateAfter G (fun _ => W) sched r v = .active k →
      k + r ≤ W + d → IsActive (stateAfter G (fun _ => W) sched d v) := by
  intro r
  induction r with
  | zero =>
    intro v k h
    simp [stateAfter] at h
  | succ r ih =>
    intro v k h hle
    change burningStep G (fun _ => W) (stateAfter G (fun _ => W) sched r) (sched (r + 1)) v =
      .active k at h
    unfold burningStep at h
    cases hs : stateAfter G (fun _ => W) sched r v with
    | active rem =>
      cases rem with
      | zero =>
        simp only [hs] at h
        have hk : k = 0 := by injection h with h'; exact h'.symm
        subst k
        exact ih v 0 hs (by omega)
      | succ rem' =>
        simp only [hs] at h
        have hk : k = rem' := by injection h with h'; exact h'.symm
        subst k
        exact ih v (rem' + 1) hs (by omega)
    | inactive =>
      simp only [hs] at h
      open scoped Classical in
      by_cases hcond : sched (r + 1) = some v ∨
          ∃ u, G.Adj u v ∧ stateAfter G (fun _ => W) sched r u = .active 1
      · simp only [hcond, ↓reduceIte] at h
        have hk : k = W := by injection h with h'; exact h'.symm
        subst k
        have hrd : r + 1 ≤ d := by omega
        have hact : IsActive (stateAfter G (fun _ => W) sched (r + 1) v) := by
          change IsActive (burningStep G (fun _ => W) _ _ v)
          unfold burningStep
          simp [hs, hcond, IsActive]
        exact isActive_mono G (fun _ => W) sched hrd v hact
      · simp only [hcond, ↓reduceIte] at h
        cases h

/-- During rounds `r ≤ W`, no vertex has had enough time to transmit, so every active vertex at
round `r` was explicitly chosen as a source in some round `i ∈ {1, ..., r}`. -/
lemma active_le_weight_mem_sources {V : Type*} (G : SimpleGraph V) (W : ℕ)
    (sched : ℕ → Option V) :
    ∀ r, r ≤ W → ∀ v, IsActive (stateAfter G (fun _ => W) sched r v) →
      ∃ i, 1 ≤ i ∧ i ≤ r ∧ sched i = some v := by
  intro r
  induction r with
  | zero =>
    intro _ v h
    simp [stateAfter, IsActive] at h
  | succ r ih =>
    intro hrW v hact
    change IsActive (burningStep G (fun _ => W) (stateAfter G (fun _ => W) sched r) (sched (r + 1)) v)
      at hact
    cases hs : stateAfter G (fun _ => W) sched r v with
    | active rem =>
      have : IsActive (stateAfter G (fun _ => W) sched r v) := by simp [hs, IsActive]
      obtain ⟨i, hi1, hir, hsi⟩ := ih (by omega) v this
      exact ⟨i, hi1, by omega, hsi⟩
    | inactive =>
      unfold burningStep at hact
      simp only [hs] at hact
      open scoped Classical in
      by_cases hcond : sched (r + 1) = some v ∨
          ∃ u, G.Adj u v ∧ stateAfter G (fun _ => W) sched r u = .active 1
      · rcases hcond with hsrc | ⟨u, _, hu1⟩
        · exact ⟨r + 1, by omega, le_rfl, hsrc⟩
        · exfalso
          have h0 := active_by_round_of_rem_add_round G W sched 0 r u 1 hu1 (by omega)
          simp [stateAfter, IsActive] at h0
      · simp [hcond, IsActive] at hact

/-- **Round-`B` coverage characterization for `B ≤ 2W`** (direct from Definition 2.1):
Every vertex active by round `r ≤ B` (when `B ≤ 2W`) is either in the closed radius-1 neighborhood
of a source selected in rounds `1, ..., B - W`, or was itself selected as a source in rounds
`B - W + 1, ..., r`. -/
lemma active_le_two_weight_cover {V : Type*} (G : SimpleGraph V) (W B : ℕ) (hB : B ≤ 2 * W)
    (sched : ℕ → Option V) :
    ∀ r, r ≤ B → ∀ v, IsActive (stateAfter G (fun _ => W) sched r v) →
      (∃ i, 1 ≤ i ∧ i ≤ B - W ∧ ∃ u, sched i = some u ∧ (u = v ∨ G.Adj u v)) ∨
      (∃ i, B - W < i ∧ i ≤ r ∧ sched i = some v) := by
  intro r
  induction r with
  | zero =>
    intro _ v h
    simp [stateAfter, IsActive] at h
  | succ r ih =>
    intro hrB v hact
    change IsActive (burningStep G (fun _ => W) (stateAfter G (fun _ => W) sched r) (sched (r + 1)) v)
      at hact
    cases hs : stateAfter G (fun _ => W) sched r v with
    | active rem =>
      have : IsActive (stateAfter G (fun _ => W) sched r v) := by simp [hs, IsActive]
      rcases ih (by omega) v this with h1 | ⟨i, hi1, hir, hsi⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, hi1, by omega, hsi⟩
    | inactive =>
      unfold burningStep at hact
      simp only [hs] at hact
      open scoped Classical in
      by_cases hcond : sched (r + 1) = some v ∨
          ∃ u, G.Adj u v ∧ stateAfter G (fun _ => W) sched r u = .active 1
      · rcases hcond with hsrc | ⟨u, hadj, hu1⟩
        · by_cases hle : r + 1 ≤ B - W
          · exact Or.inl ⟨r + 1, by omega, hle, v, hsrc, Or.inl rfl⟩
          · exact Or.inr ⟨r + 1, by omega, le_rfl, hsrc⟩
        · have hu_act : IsActive (stateAfter G (fun _ => W) sched (B - W) u) := by
            by_cases hWB : W ≤ B
            · exact active_by_round_of_rem_add_round G W sched (B - W) r u 1 hu1 (by omega)
            · exfalso
              have h0 := active_by_round_of_rem_add_round G W sched 0 r u 1 hu1 (by omega)
              simp [stateAfter, IsActive] at h0
          obtain ⟨i, hi1, hiBW, hsi⟩ :=
            active_le_weight_mem_sources G W sched (B - W) (by omega) u hu_act
          exact Or.inl ⟨i, hi1, hiBW, u, hsi, Or.inr hadj⟩
      · simp [hcond, IsActive] at hact

/-! ## Section 4: The Counterexample Tree Family `T_t` -/

/-- The comb-like tree `T_t` on `5t` vertices:
- Spine vertices `0, 1, ..., t - 1` form a path `P_t` (`i ~ i + 1`).
- For each spine vertex `i < t`, two pendant paths of length 2 are attached:
  `i ~ (t + 4i) ~ (t + 4i + 1)` and `i ~ (t + 4i + 2) ~ (t + 4i + 3)`. -/
def combEdge (t : ℕ) (u v : Fin (5 * t)) : Prop :=
  (u.val < t ∧ v.val < t ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
  (∃ i < t,
    (u.val = i ∧ (v.val = t + 4 * i ∨ v.val = t + 4 * i + 2)) ∨
    (v.val = i ∧ (u.val = t + 4 * i ∨ u.val = t + 4 * i + 2)) ∨
    (u.val = t + 4 * i ∧ v.val = t + 4 * i + 1) ∨
    (v.val = t + 4 * i ∧ u.val = t + 4 * i + 1) ∨
    (u.val = t + 4 * i + 2 ∧ v.val = t + 4 * i + 3) ∨
    (v.val = t + 4 * i + 2 ∧ u.val = t + 4 * i + 3))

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

/-- Fast `O(1)` boolean adjacency oracle for `combTree t`. -/
def combAdjBool (t : ℕ) (u v : Fin (5 * t)) : Bool :=
  if u.val < t then
    if v.val < t then (u.val + 1 == v.val) || (v.val + 1 == u.val)
    else (v.val == t + 4 * u.val) || (v.val == t + 4 * u.val + 2)
  else if v.val < t then
    (u.val == t + 4 * v.val) || (u.val == t + 4 * v.val + 2)
  else
    let iu := (u.val - t) / 4
    let ru := (u.val - t) % 4
    let iv := (v.val - t) / 4
    let rv := (v.val - t) % 4
    (iu == iv) && ((ru == 0 && rv == 1) || (ru == 1 && rv == 0) ||
                   (ru == 2 && rv == 3) || (ru == 3 && rv == 2))

lemma combTree_adj_iff_bool (t : ℕ) (u v : Fin (5 * t)) :
    (combTree t).Adj u v ↔ combAdjBool t u v = true := by
  constructor
  · intro h
    unfold combAdjBool
    rcases h with ⟨hu, hv, h1 | h2⟩ | ⟨i, hi, hcase⟩
    · simp [hu, hv, h1]
    · simp [hu, hv, h2]
    · rcases hcase with ⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
      · have h1 : u.val < t := by omega
        have h2 : ¬ v.val < t := by omega
        simp only [h1, h2, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; omega
      · have h1 : u.val < t := by omega
        have h2 : ¬ v.val < t := by omega
        simp only [h1, h2, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; omega
      · have h1 : ¬ u.val < t := by omega
        have h2 : v.val < t := by omega
        simp only [h1, h2, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; omega
      · have h1 : ¬ u.val < t := by omega
        have h2 : v.val < t := by omega
        simp only [h1, h2, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]; omega
      · have h1 : ¬ u.val < t := by omega
        have h2 : ¬ v.val < t := by omega
        simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        refine ⟨by omega, Or.inl (Or.inl (Or.inl ⟨by omega, by omega⟩))⟩
      · have h1 : ¬ u.val < t := by omega
        have h2 : ¬ v.val < t := by omega
        simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        refine ⟨by omega, Or.inl (Or.inl (Or.inr ⟨by omega, by omega⟩))⟩
      · have h1 : ¬ u.val < t := by omega
        have h2 : ¬ v.val < t := by omega
        simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        refine ⟨by omega, Or.inl (Or.inr ⟨by omega, by omega⟩)⟩
      · have h1 : ¬ u.val < t := by omega
        have h2 : ¬ v.val < t := by omega
        simp only [h1, h2, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        refine ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
  · intro h
    unfold combAdjBool at h
    by_cases hu : u.val < t
    · by_cases hv : v.val < t
      · simp only [hu, hv, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
        exact Or.inl ⟨hu, hv, h⟩
      · simp only [hu, hv, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
        exact Or.inr ⟨u.val, hu, Or.inl ⟨rfl, h⟩⟩
    · by_cases hv : v.val < t
      · simp only [hu, hv, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
        exact Or.inr ⟨v.val, hv, Or.inr (Or.inl ⟨rfl, h⟩)⟩
      · simp only [hu, hv, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with ⟨hi, ((⟨hru, hrv⟩ | ⟨hru, hrv⟩) | ⟨hru, hrv⟩) | ⟨hru, hrv⟩⟩
        · exact Or.inr ⟨(u.val - t) / 4, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
        · exact Or.inr ⟨(u.val - t) / 4, by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩
        · exact Or.inr ⟨(u.val - t) / 4, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))⟩
        · exact Or.inr ⟨(u.val - t) / 4, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩

/-- Every spine vertex `i < t` is reachable from vertex `0` in `combTree t`. -/
lemma combTree_reachable_spine (t : ℕ) (ht : 0 < t) :
    ∀ k (hk : k < t), (combTree t).Reachable ⟨0, by omega⟩ ⟨k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; exact Reachable.refl _
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hadj : (combTree t).Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩ :=
      Or.inl ⟨by dsimp; omega, by dsimp; omega, Or.inl rfl⟩
    exact hprev.trans hadj.reachable

/-- For `t ≥ 1`, `combTree t` is connected. -/
theorem combTree_connected (t : ℕ) (ht : 0 < t) : (combTree t).Connected := by
  have : Nonempty (Fin (5 * t)) := ⟨⟨0, by omega⟩⟩
  refine Connected.mk ?_
  intro u v
  suffices h0 : ∀ x : Fin (5 * t), (combTree t).Reachable ⟨0, by omega⟩ x from
    (h0 u).symm.trans (h0 v)
  intro x
  by_cases hx : x.val < t
  · exact combTree_reachable_spine t ht x.val hx
  · have hi : (x.val - t) / 4 < t := by omega
    set i := (x.val - t) / 4
    set r := (x.val - t) % 4
    have hxr : x.val = t + 4 * i + r := by omega
    have hspine := combTree_reachable_spine t ht i hi
    have hr4 : r < 4 := Nat.mod_lt _ (by omega)
    interval_cases r
    · have hadj : (combTree t).Adj ⟨i, by omega⟩ x :=
        Or.inr ⟨i, hi, Or.inl ⟨rfl, Or.inl (by omega)⟩⟩
      exact hspine.trans hadj.reachable
    · have hadj1 : (combTree t).Adj ⟨i, by omega⟩ ⟨t + 4 * i, by omega⟩ :=
        Or.inr ⟨i, hi, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      have hadj2 : (combTree t).Adj ⟨t + 4 * i, by omega⟩ x :=
        Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
      exact (hspine.trans hadj1.reachable).trans hadj2.reachable
    · have hadj : (combTree t).Adj ⟨i, by omega⟩ x :=
        Or.inr ⟨i, hi, Or.inl ⟨rfl, Or.inr (by omega)⟩⟩
      exact hspine.trans hadj.reachable
    · have hadj1 : (combTree t).Adj ⟨i, by omega⟩ ⟨t + 4 * i + 2, by omega⟩ :=
        Or.inr ⟨i, hi, Or.inl ⟨rfl, Or.inr rfl⟩⟩
      have hadj2 : (combTree t).Adj ⟨t + 4 * i + 2, by omega⟩ x :=
        Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))⟩
      exact (hspine.trans hadj1.reachable).trans hadj2.reachable

/-- Rooted parent function on `combTree t` (with root `0`), used to certify acyclicity. -/
private def combParent (t : ℕ) (v : Fin (5 * t)) : ℕ :=
  if v.val = 0 then 0
  else if v.val < t then v.val - 1
  else
    let i := (v.val - t) / 4
    let r := (v.val - t) % 4
    if r = 0 ∨ r = 2 then i else v.val - 1

/-- Every edge of `combTree t` connects a vertex to its unique parent in the rooted tree order. -/
private lemma combTree_adj_parent (t : ℕ) {u v : Fin (5 * t)} (h : (combTree t).Adj u v) :
    (u.val < v.val ∧ combParent t v = u.val) ∨ (v.val < u.val ∧ combParent t u = v.val) := by
  rcases h with ⟨hu, hv, h1 | h2⟩ | ⟨i, hi, hcase⟩
  · left; refine ⟨by omega, ?_⟩
    unfold combParent; simp [show v.val ≠ 0 by omega, hv]; omega
  · right; refine ⟨by omega, ?_⟩
    unfold combParent; simp [show u.val ≠ 0 by omega, hu]; omega
  · rcases hcase with ⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · left; refine ⟨by omega, ?_⟩
      unfold combParent
      have h1 : v.val ≠ 0 := by omega
      have h2 : ¬ v.val < t := by omega
      have h3 : (v.val - t) / 4 = i := by omega
      have h4 : (v.val - t) % 4 = 0 := by omega
      simp [h1, h2, h3, h4, hu]
    · left; refine ⟨by omega, ?_⟩
      unfold combParent
      have h1 : v.val ≠ 0 := by omega
      have h2 : ¬ v.val < t := by omega
      have h3 : (v.val - t) / 4 = i := by omega
      have h4 : (v.val - t) % 4 = 2 := by omega
      simp [h1, h2, h3, h4, hu]
    · right; refine ⟨by omega, ?_⟩
      unfold combParent
      have h1 : u.val ≠ 0 := by omega
      have h2 : ¬ u.val < t := by omega
      have h3 : (u.val - t) / 4 = i := by omega
      have h4 : (u.val - t) % 4 = 0 := by omega
      simp [h1, h2, h3, h4, hv]
    · right; refine ⟨by omega, ?_⟩
      unfold combParent
      have h1 : u.val ≠ 0 := by omega
      have h2 : ¬ u.val < t := by omega
      have h3 : (u.val - t) / 4 = i := by omega
      have h4 : (u.val - t) % 4 = 2 := by omega
      simp [h1, h2, h3, h4, hv]
    · left; refine ⟨by omega, ?_⟩
      unfold combParent
      have h1 : v.val ≠ 0 := by omega
      have h2 : ¬ v.val < t := by omega
      have h4 : (v.val - t) % 4 = 1 := by omega
      simp [h1, h2, h4]; omega
    · right; refine ⟨by omega, ?_⟩
      unfold combParent
      have h1 : u.val ≠ 0 := by omega
      have h2 : ¬ u.val < t := by omega
      have h4 : (u.val - t) % 4 = 1 := by omega
      simp [h1, h2, h4]; omega
    · left; refine ⟨by omega, ?_⟩
      unfold combParent
      have h1 : v.val ≠ 0 := by omega
      have h2 : ¬ v.val < t := by omega
      have h4 : (v.val - t) % 4 = 3 := by omega
      simp [h1, h2, h4]; omega
    · right; refine ⟨by omega, ?_⟩
      unfold combParent
      have h1 : u.val ≠ 0 := by omega
      have h2 : ¬ u.val < t := by omega
      have h4 : (u.val - t) % 4 = 3 := by omega
      simp [h1, h2, h4]; omega

/-- For every `t`, `combTree t` is acyclic: a cycle's vertex of maximum index would have two
distinct smaller neighbors, contradicting uniqueness of `combParent`. -/
theorem combTree_isAcyclic (t : ℕ) : (combTree t).IsAcyclic := by
  intro v p hp
  have hsupp_ne : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨m, hm_mem, hm_max⟩ :=
    p.support.toFinset.exists_max_image (fun x : Fin (5 * t) => x.val) hsupp_ne
  have hm_supp : m ∈ p.support := List.mem_toFinset.mp hm_mem
  let q := p.rotate m hm_supp
  have hq : q.IsCycle := (Walk.isCycle_rotate hm_supp).mpr hp
  have hq_max : ∀ x : Fin (5 * t), x ∈ q.support → x.val ≤ m.val := by
    intro x hx
    have hx' : x ∈ p.support := (p.mem_support_rotate_iff m hm_supp).mp hx
    exact hm_max x (List.mem_toFinset.mpr hx')
  have hlen : 3 ≤ q.length := hq.three_le_length
  cases hq_eq : q with
  | nil => rw [hq_eq] at hlen; simp at hlen
  | cons hadj1 rest =>
    rename_i a
    cases hrev : rest.reverse with
    | nil =>
      have : rest.length = 0 := by
        have := congrArg Walk.length hrev
        simpa using this
      rw [hq_eq] at hlen
      simp [this] at hlen
    | cons hadj2 rest2 =>
      rename_i b
      have ha_le : a.val ≤ m.val := by
        apply hq_max a
        rw [hq_eq]; simp
      have hb_supp : b ∈ rest.support := by
        have : b ∈ rest.reverse.support := by rw [hrev]; simp
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have hb_le : b.val ≤ m.val := by
        apply hq_max b
        rw [hq_eq]; simp [hb_supp]
      have ha_eq : a.val = combParent t m := by
        rcases combTree_adj_parent t hadj1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact h2.symm
      have hb_eq : b.val = combParent t m := by
        rcases combTree_adj_parent t hadj2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact h2.symm
      have hab : a = b := Fin.ext (ha_eq.trans hb_eq.symm)
      rw [hq_eq] at hq hlen
      have htail_nodup : (Walk.cons hadj1 rest).support.tail.Nodup := hq.support_nodup
      have hrest_nodup : rest.support.Nodup := by simpa using htail_nodup
      have hrev_nodup : rest.reverse.support.Nodup := by
        rw [Walk.support_reverse]
        exact List.nodup_reverse.mpr hrest_nodup
      rw [hrev] at hrev_nodup
      have hrest2_len : 1 ≤ rest2.length := by
        have h1 : rest.reverse.length = rest.length := Walk.length_reverse rest
        rw [hrev] at h1
        simp only [Walk.length_cons] at h1 hlen
        omega
      have hrest2_nodup : rest2.support.Nodup := by
        simp only [Walk.support_cons, List.nodup_cons] at hrev_nodup
        exact hrev_nodup.2
      cases rest2 with
      | nil => simp at hrest2_len
      | cons hadj3 rest3 =>
        simp only [Walk.support_cons, List.nodup_cons] at hrest2_nodup
        have ha_end : a ∈ rest3.support := rest3.end_mem_support
        have hb_end : b ∈ rest3.support := hab ▸ ha_end
        exact hrest2_nodup.1 hb_end

/-- For every `t ≥ 1`, `combTree t` is a tree (`Connected` and `IsAcyclic`). -/
theorem combTree_isTree (t : ℕ) (ht : 0 < t) : (combTree t).IsTree :=
  ⟨combTree_connected t ht, combTree_isAcyclic t⟩

/-! ## Section 5: The Key Packing Bound on `U_legs` and Lower Bound on `b_w(T_t)` -/

/-- The `4t`-element set of non-spine (leg) vertices of `combTree t`. -/
def legVertices (t : ℕ) : Finset (Fin (5 * t)) :=
  Finset.univ.filter (fun v : Fin (5 * t) => t ≤ v.val)

lemma card_legVertices (t : ℕ) : (legVertices t).card = 4 * t := by
  have hbij : (legVertices t).card = (Finset.univ : Finset (Fin (4 * t))).card := by
    apply Finset.card_bij (fun (v : Fin (5 * t)) (hv : v ∈ legVertices t) =>
      ⟨v.val - t, by
        simp only [legVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        omega⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb h
      simp only [legVertices, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h' : a.val - t = b.val - t := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨t + j.val, by omega⟩, ?_, ?_⟩
      · simp [legVertices]
      · exact Fin.ext (by simp)
  simpa using hbij

/-- Closed radius-1 neighborhood of `u` intersected with `legVertices t`. -/
noncomputable def closedNbrInLegs (t : ℕ) (u : Fin (5 * t)) : Finset (Fin (5 * t)) :=
  open scoped Classical in
  (legVertices t).filter (fun v => u = v ∨ (combTree t).Adj u v)

/-- **Core Lemma**: Every closed radius-1 ball in `combTree t` contains at most 2 leg vertices. -/
lemma card_closedNbrInLegs_le_two (t : ℕ) (u : Fin (5 * t)) :
    (closedNbrInLegs t u).card ≤ 2 := by
  by_cases hu : u.val < t
  · let p1 : Fin (5 * t) := ⟨t + 4 * u.val, by omega⟩
    let p2 : Fin (5 * t) := ⟨t + 4 * u.val + 2, by omega⟩
    have hsub : closedNbrInLegs t u ⊆ {p1, p2} := by
      intro v hv
      simp only [closedNbrInLegs, legVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨hvt, rfl | hadj⟩
      · omega
      · rcases hadj with ⟨_, hvlt, _⟩ | ⟨i, _, hcase⟩
        · omega
        · rcases hcase with ⟨hui, hv1 | hv2⟩ | ⟨hvi, _ | _⟩ | ⟨hui, _⟩ | ⟨hvi, _⟩ |
              ⟨hui, _⟩ | ⟨hvi, _⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            left; exact Fin.ext (by dsimp [p1]; omega)
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            right; exact Fin.ext (by dsimp [p2]; omega)
          all_goals omega
    calc (closedNbrInLegs t u).card ≤ ({p1, p2} : Finset (Fin (5 * t))).card :=
          Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · set i := (u.val - t) / 4
    set r := (u.val - t) % 4
    have hi : i < t := by omega
    have hr : r < 4 := Nat.mod_lt _ (by omega)
    by_cases hr01 : r < 2
    · let p1 : Fin (5 * t) := ⟨t + 4 * i, by omega⟩
      let p2 : Fin (5 * t) := ⟨t + 4 * i + 1, by omega⟩
      have hsub : closedNbrInLegs t u ⊆ {p1, p2} := by
        intro v hv
        simp only [closedNbrInLegs, legVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨hvt, rfl | hadj⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hr0 : r = 0
          · left; exact Fin.ext (by dsimp [p1]; omega)
          · right; exact Fin.ext (by dsimp [p2]; omega)
        · rcases hadj with ⟨hult, _, _⟩ | ⟨j, _, hcase⟩
          · omega
          · rcases hcase with ⟨huj, _ | _⟩ | ⟨hvj, _ | _⟩ | ⟨huj, hvj⟩ | ⟨hvj, huj⟩ |
                ⟨huj, _⟩ | ⟨_, huj⟩
            · omega
            · omega
            · omega
            · omega
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              right; exact Fin.ext (by dsimp [p2]; omega)
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              left; exact Fin.ext (by dsimp [p1]; omega)
            · omega
            · omega
      calc (closedNbrInLegs t u).card ≤ ({p1, p2} : Finset (Fin (5 * t))).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    · let p1 : Fin (5 * t) := ⟨t + 4 * i + 2, by omega⟩
      let p2 : Fin (5 * t) := ⟨t + 4 * i + 3, by omega⟩
      have hsub : closedNbrInLegs t u ⊆ {p1, p2} := by
        intro v hv
        simp only [closedNbrInLegs, legVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨hvt, rfl | hadj⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases hr2 : r = 2
          · left; exact Fin.ext (by dsimp [p1]; omega)
          · right; exact Fin.ext (by dsimp [p2]; omega)
        · rcases hadj with ⟨hult, _, _⟩ | ⟨j, _, hcase⟩
          · omega
          · rcases hcase with ⟨huj, _ | _⟩ | ⟨hvj, _ | _⟩ | ⟨huj, _⟩ | ⟨_, huj⟩ |
                ⟨huj, hvj⟩ | ⟨hvj, huj⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · omega
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              right; exact Fin.ext (by dsimp [p2]; omega)
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              left; exact Fin.ext (by dsimp [p1]; omega)
      calc (closedNbrInLegs t u).card ≤ ({p1, p2} : Finset (Fin (5 * t))).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two

/-- **No-completion lemma**: If `3W < 4t`, then no burning schedule on `combTree t` with uniform
weight `W` completes in `B ≤ 2W` rounds. -/
theorem not_completesBy_combTree (t W B : ℕ) (h3W : 3 * W < 4 * t) (hB : B ≤ 2 * W)
    (sched : ℕ → Option (Fin (5 * t))) :
    ¬ CompletesBy (combTree t) (fun _ => W) sched B := by
  intro ⟨_, hall⟩
  let S1 : Finset (Fin (5 * t)) :=
    (Finset.Icc 1 (B - W)).biUnion (fun i =>
      match sched i with
      | none => ∅
      | some u => closedNbrInLegs t u)
  let S2 : Finset (Fin (5 * t)) :=
    (Finset.Ioc (B - W) B).biUnion (fun i =>
      match sched i with
      | none => ∅
      | some u => {u})
  have hsub : legVertices t ⊆ S1 ∪ S2 := by
    intro v hv
    rw [Finset.mem_union]
    rcases active_le_two_weight_cover (combTree t) W B hB sched B le_rfl v (hall v) with
      ⟨i, hi1, hiBW, u, hsi, huv⟩ | ⟨i, hi1, hiB, hsi⟩
    · left
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, hiBW⟩, ?_⟩
      simp only [hsi, closedNbrInLegs, Finset.mem_filter]
      exact ⟨hv, huv⟩
    · right
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_Ioc.mpr ⟨hi1, hiB⟩, ?_⟩
      simp [hsi]
  have hcard1 : S1.card ≤ 2 * (B - W) := by
    calc S1.card
        ≤ ∑ i ∈ Finset.Icc 1 (B - W),
            (match sched i with | none => (∅ : Finset _) | some u => closedNbrInLegs t u).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.Icc 1 (B - W), 2 := by
          apply Finset.sum_le_sum
          intro i _
          cases sched i with
          | none => simp
          | some u => exact card_closedNbrInLegs_le_two t u
      _ = (Finset.Icc 1 (B - W)).card * 2 := by simp
      _ = 2 * (B - W) := by simp [Nat.card_Icc]; ring
  have hcard2 : S2.card ≤ W := by
    calc S2.card
        ≤ ∑ i ∈ Finset.Ioc (B - W) B,
            (match sched i with | none => (∅ : Finset _) | some u => ({u} : Finset _)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.Ioc (B - W) B, 1 := by
          apply Finset.sum_le_sum
          intro i _
          cases sched i with
          | none => simp
          | some u => simp
      _ = (Finset.Ioc (B - W) B).card := by simp
      _ = B - (B - W) := by simp [Nat.card_Ioc]
      _ ≤ W := by omega
  have htotal : 4 * t ≤ 3 * W := by
    calc 4 * t = (legVertices t).card := (card_legVertices t).symm
      _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
      _ ≤ 2 * (B - W) + W := Nat.add_le_add hcard1 hcard2
      _ ≤ 3 * W := by omega
  omega

/-- General lower bound: whenever `3W < 4t`, `b_w(T_t) ≥ 2W + 1`. -/
theorem burningNumber_combTree_ge (t W : ℕ) (h3W : 3 * W < 4 * t) :
    2 * W + 1 ≤ vertexWeightedBurningNumber (combTree t) (fun _ => W) := by
  unfold vertexWeightedBurningNumber
  have hne : { B : ℕ | ∃ sched, CompletesBy (combTree t) (fun _ => W) sched B }.Nonempty :=
    ⟨Fintype.card (Fin (5 * t)), exists_completesBy_card (combTree t) (fun _ => W)⟩
  apply le_csInf hne
  intro B ⟨sched, hcomp⟩
  by_contra hlt
  push Not at hlt
  exact not_completesBy_combTree t W B h3W (by omega) sched hcomp

/-! ## Section 6: Exact Value `b_w(T_4) = 11` and Disproof of Conjecture 3.3 -/

/-- Explicit 11-round legal burning schedule on `T_4` with uniform weight `W = 5`. -/
def schedT4 : ℕ → Option (Fin 20)
  | 1 => some ⟨1, by omega⟩
  | 2 => some ⟨16, by omega⟩
  | 3 => some ⟨18, by omega⟩
  | 4 => some ⟨5, by omega⟩
  | 5 => some ⟨7, by omega⟩
  | 6 => some ⟨13, by omega⟩
  | 7 => some ⟨15, by omega⟩
  | _ => none

lemma completesBy_T4_11 : CompletesBy (combTree 4) (fun _ => 5) schedT4 11 := by
  have hlegal : ∀ r < 11, ∀ v, schedT4 (r + 1) = some v →
      (stateArr (combAdjBool 4) (fun _ => 5) schedT4 r).getD v.val .inactive = .inactive := by
    intro r hr v hv
    interval_cases r <;> simp [schedT4] at hv
    all_goals subst hv; decide
  have hall : ∀ v : Fin 20,
      IsActive ((stateArr (combAdjBool 4) (fun _ => 5) schedT4 11).getD v.val .inactive) := by
    decide
  refine ⟨?_, ?_⟩
  · intro r hr v hv
    rw [stateAfter_eq_stateArr (combTree 4) (combAdjBool 4) (combTree_adj_iff_bool 4)]
    exact hlegal r hr v hv
  · intro v
    rw [stateAfter_eq_stateArr (combTree 4) (combAdjBool 4) (combTree_adj_iff_bool 4)]
    exact hall v

/-- Exact burning number of `T_4` with uniform weight `5`: `b_w(T_4) = 11`. -/
theorem burningNumber_T4_eq_11 :
    vertexWeightedBurningNumber (combTree 4) (fun _ => 5) = 11 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨schedT4, completesBy_T4_11⟩
  · exact burningNumber_combTree_ge 4 5 (by omega)

/-- For `T_4` (`n = 20`, `w_max = 5`), the conjectured bound is `⌈√(20 · 5)⌉ = 10`. -/
lemma ceil_sqrt_100 : Nat.ceil (Real.sqrt (((20 : ℕ) : ℝ) * ((5 : ℕ) : ℝ))) = 10 := by
  have h100 : Real.sqrt (((20 : ℕ) : ℝ) * ((5 : ℕ) : ℝ)) = 10 := by
    have : ((20 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) = (10 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
  rw [h100]
  exact Nat.ceil_natCast 10

/-- **Main Theorem (Disproof of Conjecture 3.3 of arXiv:2612.02839v1)**:
There exists a finite connected simple graph `G` (in fact a tree on 20 vertices) with positive
integer vertex weights `w` such that `b_w(G) > ⌈√(n · w_max)⌉`. -/
theorem disproof_conjecture_3_3 :
    ¬ (∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (_ : G.Connected)
        (w : Fin n → ℕ) (_ : ∀ v, 0 < w v),
        vertexWeightedBurningNumber G w ≤
          Nat.ceil (Real.sqrt ((n : ℝ) * (maxWeight w : ℝ)))) := by
  intro hconj
  have hbound := hconj 20 (combTree 4) (combTree_connected 4 (by omega))
    (fun _ => 5) (fun _ => by omega)
  rw [burningNumber_T4_eq_11, maxWeight_const, ceil_sqrt_100] at hbound
  omega

/-! ## Section 7: Infinite Family & Failure of `(1 + o(1))√(n · w_max)` Without `w_max = o(n)` -/

/-- **Infinite Family Counterexample Theorem**:
For every integer `m ≥ 1`, the connected tree `T_{3m+1}` on `n = 15m + 5` vertices with uniform
weight `W = 4m + 1` (so `1 ≤ W < n` and `w_max = W`) satisfies:
1. `(combTree (3 * m + 1)).IsTree`,
2. `8 * m + 3 ≤ b_w(T_{3m+1})`,
3. `⌈√(n · w_max)⌉ ≤ 8 * m + 2 < b_w(T_{3m+1})`,
4. `16 · n · w_max < 15 · (b_w(T_{3m+1}))^2`, i.e., `b_w(T_{3m+1}) > (4 / √15) · √(n · w_max)`. -/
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
  dsimp only
  have ht : 0 < 3 * m + 1 := by omega
  have : Nonempty (Fin (5 * (3 * m + 1))) := ⟨⟨0, by omega⟩⟩
  have htree : (combTree (3 * m + 1)).IsTree := combTree_isTree (3 * m + 1) ht
  have hwpos : ∀ v : Fin (5 * (3 * m + 1)), 0 < (4 * m + 1) := fun _ => by omega
  have hwmax : maxWeight (fun _ : Fin (5 * (3 * m + 1)) => 4 * m + 1) = 4 * m + 1 :=
    maxWeight_const _
  have hburn : 8 * m + 3 ≤ vertexWeightedBurningNumber (combTree (3 * m + 1)) (fun _ => 4 * m + 1) := by
    have h := burningNumber_combTree_ge (3 * m + 1) (4 * m + 1) (by omega)
    omega
  have hceil : Nat.ceil (Real.sqrt ((5 * (3 * m + 1) : ℕ) * (4 * m + 1 : ℕ) : ℝ)) ≤ 8 * m + 2 := by
    rw [Nat.ceil_le]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hnat : (5 * (3 * m + 1)) * (4 * m + 1) ≤ (8 * m + 2) ^ 2 := by
      nlinarith
    exact_mod_cast hnat
  have hstrict : Nat.ceil (Real.sqrt ((5 * (3 * m + 1) : ℕ) * (4 * m + 1 : ℕ) : ℝ)) <
      vertexWeightedBurningNumber (combTree (3 * m + 1)) (fun _ => 4 * m + 1) := by
    omega
  have hratio : 16 * (5 * (3 * m + 1) * (4 * m + 1)) <
      15 * (vertexWeightedBurningNumber (combTree (3 * m + 1)) (fun _ => 4 * m + 1)) ^ 2 := by
    have h1 : 16 * (5 * (3 * m + 1) * (4 * m + 1)) < 15 * (8 * m + 3) ^ 2 := by nlinarith
    have h2 : (8 * m + 3) ^ 2 ≤
        (vertexWeightedBurningNumber (combTree (3 * m + 1)) (fun _ => 4 * m + 1)) ^ 2 :=
      Nat.pow_le_pow_left hburn 2
    nlinarith
  refine ⟨htree, hwpos, hwmax, hburn, ?_, ?_, ?_⟩
  · simpa [hwmax] using hceil
  · simpa [hwmax] using hstrict
  · simpa [hwmax] using hratio

end VertexWeightedBurning
