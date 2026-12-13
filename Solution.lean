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

/-! ### Modified Harmonic Weight, Penalty Function, and Pairwise Tables -/

/-- Modified edge weight `f(a, b) ≤ 2/(a + b)` obtained by lowering `f(2,3) = f(3,2)` from
`2/5 = 48/120` to `47/120`. -/
def modW (a b : ℕ) : ℚ :=
  if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 47 / 120
  else (2 : ℚ) / ((a : ℚ) + (b : ℚ))

/-- Integer-scaled `840 * modW(a, b)` for fast kernel `decide` checks on `1 ≤ a, b ≤ 4`. -/
def modW840 (a b : ℕ) : ℤ :=
  if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 329
  else if a + b = 0 then 0 else (1680 : ℤ) / ((a + b : ℕ) : ℤ)

lemma modW_eq_div840 {a b : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    modW a b = (modW840 a b : ℚ) / 840 := by
  interval_cases a <;> interval_cases b <;> norm_num [modW, modW840]

lemma modW_symm (a b : ℕ) : modW a b = modW b a := by
  unfold modW
  split_ifs with h1 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rw [add_comm]

lemma modW_le_harm (a b : ℕ) : modW a b ≤ (2 : ℚ) / ((a : ℚ) + (b : ℚ)) := by
  unfold modW
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · exact le_rfl

lemma modW_ge_four {a b : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    modW 4 b ≤ modW a b := by
  rw [modW_eq_div840 (by omega) (by omega) hb1 hb4, modW_eq_div840 ha1 ha4 hb1 hb4]
  have h : ∀ x y : Fin 5, 1 ≤ x.1 → 1 ≤ y.1 → modW840 4 y.1 ≤ modW840 x.1 y.1 := by decide
  have hi : modW840 4 b ≤ modW840 a b := h ⟨a, by omega⟩ ⟨b, by omega⟩ ha1 hb1
  have hq : (modW840 4 b : ℚ) ≤ (modW840 a b : ℚ) := by exact_mod_cast hi
  linarith

lemma modW_ge_four_right {a b : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    modW a 4 ≤ modW a b := by
  rw [modW_symm a 4, modW_symm a b]
  exact modW_ge_four hb1 hb4 ha1 ha4

/-- Penalty function `p_f(a, b) = 1/(2a) + 1/(2b) - f(a, b)` for `1 ≤ a, b ≤ 4`. -/
def penF (a b : ℕ) : ℚ :=
  if a = 0 ∨ b = 0 then 0
  else (1 : ℚ) / (2 * (a : ℚ)) + (1 : ℚ) / (2 * (b : ℚ)) - modW a b

/-- Integer-scaled `840 * penF(a, b)` for `1 ≤ a, b ≤ 4`. -/
def penF840 (a b : ℕ) : ℤ :=
  if a = 0 ∨ b = 0 then 0
  else 420 / (a : ℤ) + 420 / (b : ℤ) - modW840 a b

lemma penF_eq_div840 {a b : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    penF a b = (penF840 a b : ℚ) / 840 := by
  interval_cases a <;> interval_cases b <;> norm_num [penF, modW, penF840, modW840]

lemma penF_symm (a b : ℕ) : penF a b = penF b a := by
  unfold penF
  split_ifs with h1 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rw [modW_symm]; ring

lemma modW_add_penF {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    modW a b + penF a b = (1 : ℚ) / (2 * (a : ℚ)) + (1 : ℚ) / (2 * (b : ℚ)) := by
  unfold penF
  have h : ¬ (a = 0 ∨ b = 0) := by omega
  simp only [h, ↓reduceIte]
  ring

lemma penF_nonneg {a b : ℕ} (ha : 1 ≤ a) (ha4 : a ≤ 4) (hb : 1 ≤ b) (hb4 : b ≤ 4) :
    0 ≤ penF a b := by
  rw [penF_eq_div840 ha ha4 hb hb4]
  have h : ∀ x y : Fin 5, 1 ≤ x.1 → 1 ≤ y.1 → 0 ≤ penF840 x.1 y.1 := by decide
  have hi : 0 ≤ penF840 a b := h ⟨a, by omega⟩ ⟨b, by omega⟩ ha hb
  have hq : (0 : ℚ) ≤ (penF840 a b : ℚ) := by exact_mod_cast hi
  linarith

/-- Vertex-charging table `φ_f(a, a')` bounding edge-weight increases on surviving non-leaf edges. -/
def phiF840 (a a' : ℕ) : ℤ :=
  if a' = a then 0
  else match a, a' with
  | 2, 1 => 210
  | 3, 2 => 91
  | 3, 1 => 301
  | 4, 3 => 49
  | 4, 2 => 140
  | 4, 1 => 350
  | _, _ => 0

def phiF (a a' : ℕ) : ℚ := (phiF840 a a' : ℚ) / 840

lemma phiF_self (a : ℕ) : phiF a a = 0 := by simp [phiF, phiF840]

lemma phiF_bound {a a' b b' : ℕ}
    (ha : 2 ≤ a) (ha4 : a ≤ 4) (ha'1 : 1 ≤ a') (ha' : a' ≤ a)
    (hb : 2 ≤ b) (hb4 : b ≤ 4) (hb'1 : 1 ≤ b') (hb' : b' ≤ b) :
    modW a' b' - modW a b ≤ phiF a a' + phiF b b' := by
  rw [modW_eq_div840 ha'1 (by omega) hb'1 (by omega),
      modW_eq_div840 (by omega) ha4 (by omega) hb4]
  unfold phiF
  have h : ∀ (x x' y y' : Fin 5),
      2 ≤ x.1 → 1 ≤ x'.1 → x'.1 ≤ x.1 → 2 ≤ y.1 → 1 ≤ y'.1 → y'.1 ≤ y.1 →
      modW840 x'.1 y'.1 - modW840 x.1 y.1 ≤ phiF840 x.1 x'.1 + phiF840 y.1 y'.1 := by decide
  have hi := h ⟨a, by omega⟩ ⟨a', by omega⟩ ⟨b, by omega⟩ ⟨b', by omega⟩ ha ha'1 ha' hb hb'1 hb'
  have hq : (modW840 a' b' : ℚ) - (modW840 a b : ℚ) ≤
      (phiF840 a a' : ℚ) + (phiF840 b b' : ℚ) := by exact_mod_cast hi
  linarith

/-- Refined penalty-drop charging table `edgeRho(a, a', b)` for surviving non-leaf edges. -/
def edgeRho840 (a a' b : ℕ) : ℤ :=
  if a' = a then 0
  else match a, a' with
  | 2, 1 => 0
  | 3, 2 => if b = 2 then 21 else 0
  | 3, 1 => 21
  | 4, 3 => if b = 2 then 14 else 5
  | 4, 2 => 35
  | 4, 1 => 35
  | _, _ => 0

def edgeRho (a a' b : ℕ) : ℚ := (edgeRho840 a a' b : ℚ) / 840

lemma edgeRho_self (a b : ℕ) : edgeRho a a b = 0 := by simp [edgeRho, edgeRho840]

lemma edgeRho_bound {a a' b b' : ℕ}
    (ha : 2 ≤ a) (ha4 : a ≤ 4) (ha'1 : 1 ≤ a') (ha' : a' ≤ a)
    (hb : 2 ≤ b) (hb4 : b ≤ 4) (hb'1 : 1 ≤ b') (hb' : b' ≤ b) :
    penF a b - penF a' b' ≤ edgeRho a a' b + edgeRho b b' a := by
  rw [penF_eq_div840 (by omega) ha4 (by omega) hb4,
      penF_eq_div840 ha'1 (by omega) hb'1 (by omega)]
  unfold edgeRho
  have h : ∀ (x x' y y' : Fin 5),
      2 ≤ x.1 → 1 ≤ x'.1 → x'.1 ≤ x.1 → 2 ≤ y.1 → 1 ≤ y'.1 → y'.1 ≤ y.1 →
      penF840 x.1 y.1 - penF840 x'.1 y'.1 ≤ edgeRho840 x.1 x'.1 y.1 + edgeRho840 y.1 y'.1 x.1 := by
    decide
  have hi := h ⟨a, by omega⟩ ⟨a', by omega⟩ ⟨b, by omega⟩ ⟨b', by omega⟩ ha ha'1 ha' hb hb'1 hb'
  have hq : (penF840 a b : ℚ) - (penF840 a' b' : ℚ) ≤
      (edgeRho840 a a' b : ℚ) + (edgeRho840 b b' a : ℚ) := by exact_mod_cast hi
  linarith

lemma edgeRho_nonneg (a a' b : ℕ) : 0 ≤ edgeRho a a' b := by
  unfold edgeRho
  have hi : 0 ≤ edgeRho840 a a' b := by
    unfold edgeRho840
    split_ifs <;> first | omega | (split <;> omega)
  have hq : (0 : ℚ) ≤ (edgeRho840 a a' b : ℚ) := by exact_mod_cast hi
  linarith

/-! ### Graph Infrastructure: Modified Index, Penalty, Vertex Deletion, Matching Induction -/

section GraphInfra

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma degree_pos_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    0 < G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- Edge weight `modW(deg u, deg v)` lifted to `Sym2 V`. -/
def edgeModW (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : ℚ :=
  e.lift ⟨fun u v => modW (G.degree u) (G.degree v),
    fun u v => modW_symm (G.degree u) (G.degree v)⟩

/-- Edge penalty `penF(deg u, deg v)` lifted to `Sym2 V`. -/
def edgePenF (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : ℚ :=
  e.lift ⟨fun u v => penF (G.degree u) (G.degree v),
    fun u v => penF_symm (G.degree u) (G.degree v)⟩

/-- Modified harmonic index `H_f(G) = ∑_{uv ∈ E(G)} modW(deg u, deg v)`. -/
def modHarmonic (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  ∑ e ∈ G.edgeFinset, edgeModW G e

/-- Total irregularity penalty `P_f(G) = ∑_{uv ∈ E(G)} penF(deg u, deg v)`. -/
def totalPenalty (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ :=
  ∑ e ∈ G.edgeFinset, edgePenF G e

omit [DecidableEq V] in
lemma modHarmonic_le_harmonicIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    modHarmonic G ≤ harmonicIndex G := by
  unfold modHarmonic harmonicIndex edgeModW
  refine Finset.sum_le_sum fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => exact modW_le_harm (G.degree u) (G.degree v)

/-- Exact double-counting on any subset `E ⊆ G.edgeFinset`:
`∑_{uv ∈ E} (c u v + c v u) = ∑_u ∑_{v ∈ N(u), uv ∈ E} c u v`. -/
lemma sum_edgeSet_symm_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset) (c : V → V → ℚ) :
    (∑ e ∈ E, e.lift ⟨fun u v => c u v + c v u, fun _ _ => add_comm _ _⟩) =
      ∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), c u v := by
  have h2 : 2 * (∑ e ∈ E, e.lift ⟨fun u v => c u v + c v u, fun _ _ => add_comm _ _⟩) =
      ∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), (c u v + c v u) := by
    rw [Finset.mul_sum]
    have hdart_lhs :
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.edge ∈ E), (c d.fst d.snd + c d.snd d.fst) =
        ∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), (c u v + c v u) := by
      have hsig : (∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), (c u v + c v u)) =
          ∑ p ∈ Finset.univ.sigma (fun u : V => (G.neighborFinset u).filter (fun v => s(u, v) ∈ E)),
            (c p.1 p.2 + c p.2 p.1) :=
        (Finset.sum_sigma Finset.univ
          (fun u : V => (G.neighborFinset u).filter (fun v => s(u, v) ∈ E))
          (fun p => c p.1 p.2 + c p.2 p.1)).symm
      rw [hsig]
      refine Finset.sum_bij (fun d _ => ⟨d.fst, d.snd⟩) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, mem_neighborFinset, true_and]
        exact ⟨d.adj, hd⟩
      · intro d₁ _ d₂ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Dart.ext _ _ (Prod.ext h.1 h.2)
      · intro ⟨u, v⟩ h
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, mem_neighborFinset, true_and] at h
        refine ⟨⟨(u, v), h.1⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h.2
      · intro d _; rfl
    rw [← hdart_lhs]
    have hfiber :
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.edge ∈ E), (c d.fst d.snd + c d.snd d.fst) =
        ∑ e ∈ E, ∑ d ∈ (Finset.univ.filter (fun d : G.Dart => d.edge ∈ E)).filter (fun d => d.edge = e),
          (c d.fst d.snd + c d.snd d.fst) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart => d.edge)]
      intro d hd
      exact (Finset.mem_filter.mp hd).2
    rw [hfiber]
    refine Finset.sum_congr rfl fun e he => ?_
    have heG : e ∈ G.edgeFinset := hE he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.mp heG
      have hne : u ≠ v := huv.ne
      have hfilt : (Finset.univ.filter (fun d : G.Dart => d.edge ∈ E)).filter (fun d => d.edge = s(u, v)) =
          {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hde⟩
          change s(d.fst, d.snd) = s(u, v) at hde
          rw [Sym2.eq_iff] at hde
          rcases hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact Dart.ext _ _ (Prod.ext h1 h2)
          · right; exact Dart.ext _ _ (Prod.ext h1 h2)
        · rintro (rfl | rfl)
          · exact ⟨he, rfl⟩
          · refine ⟨?_, Sym2.eq_swap⟩
            change s(v, u) ∈ E
            rwa [Sym2.eq_swap]
      rw [hfilt, Finset.sum_pair]
      · simp only [Sym2.lift_mk]; ring
      · intro h
        have := congrArg (fun d : G.Dart => d.fst) h
        exact hne this
  have hrhs : ∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), (c u v + c v u) =
      2 * ∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), c u v := by
    simp only [Finset.sum_add_distrib]
    have hswap : (∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), c v u) =
        ∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), c u v := by
      have h1 : ∀ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), c v u =
          ∑ v : V, if G.Adj u v ∧ s(u, v) ∈ E then c v u else 0 := by
        intro u
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, mem_neighborFinset, true_and]
      have h2' : ∀ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), c u v =
          ∑ v : V, if G.Adj u v ∧ s(u, v) ∈ E then c u v else 0 := by
        intro u
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, mem_neighborFinset, true_and]
      simp only [h1, h2']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hcond : (G.Adj v u ∧ s(v, u) ∈ E) ↔ (G.Adj u v ∧ s(u, v) ∈ E) := by
        rw [adj_comm, Sym2.eq_swap]
      simp only [hcond]
    rw [hswap]; ring
  linarith

/-- Symmetric double-counting upper bound on any subset `E ⊆ G.edgeFinset`. -/
lemma sum_edgeFinset_le_sum_neighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 V)) (hE : E ⊆ G.edgeFinset)
    (w : V → V → ℚ) (hw : ∀ u v, w u v = w v u)
    (c : V → V → ℚ) (hbound : ∀ u v, s(u, v) ∈ E → w u v ≤ c u v + c v u) :
    (∑ e ∈ E, e.lift ⟨w, hw⟩) ≤
      ∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), c u v := by
  calc (∑ e ∈ E, e.lift ⟨w, hw⟩)
      ≤ ∑ e ∈ E, e.lift ⟨fun u v => c u v + c v u, fun _ _ => add_comm _ _⟩ := by
        refine Finset.sum_le_sum fun e he => ?_
        induction e using Sym2.ind with
        | _ u v => exact hbound u v he
    _ = ∑ u : V, ∑ v ∈ (G.neighborFinset u).filter (fun v => s(u, v) ∈ E), c u v :=
        sum_edgeSet_symm_eq G E hE c

/-- Double counting on edges: `∑_{uv ∈ E(G)} (g u + g v) = ∑_{v} (deg v) * g v`. -/
lemma sum_edgeFinset_add (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ℚ) :
    (∑ e ∈ G.edgeFinset, e.lift ⟨fun u v => g u + g v, fun _ _ => add_comm _ _⟩) =
      ∑ v : V, (G.degree v : ℚ) * g v := by
  rw [sum_edgeSet_symm_eq G G.edgeFinset Subset.rfl (fun u _ => g u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hfilt : (G.neighborFinset u).filter (fun v => s(u, v) ∈ G.edgeFinset) = G.neighborFinset u := by
    ext v; simp [mem_neighborFinset, mem_edgeFinset]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]

/-- Exact Penalty Identity: `H_f(G) = |V_+(G)| / 2 - P_f(G)`. -/
lemma modHarmonic_eq_half_active_sub_penalty (G : SimpleGraph V) [DecidableRel G.Adj] :
    modHarmonic G = ((Finset.univ.filter (fun v : V => 0 < G.degree v)).card : ℚ) / 2 -
      totalPenalty G := by
  have hsum : modHarmonic G + totalPenalty G =
      ((Finset.univ.filter (fun v : V => 0 < G.degree v)).card : ℚ) / 2 := by
    unfold modHarmonic totalPenalty edgeModW edgePenF
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ e ∈ G.edgeFinset,
        e.lift ⟨fun u v => modW (G.degree u) (G.degree v), fun u v => modW_symm _ _⟩ +
        e.lift ⟨fun u v => penF (G.degree u) (G.degree v), fun u v => penF_symm _ _⟩ =
        e.lift ⟨fun u v => (1 : ℚ) / (2 * (G.degree u : ℚ)) + (1 : ℚ) / (2 * (G.degree v : ℚ)),
          fun _ _ => add_comm _ _⟩ := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := mem_edgeFinset.mp he
        have hu : G.degree u ≠ 0 := Nat.ne_of_gt (degree_pos_of_adj G huv)
        have hv : G.degree v ≠ 0 := Nat.ne_of_gt (degree_pos_of_adj G huv.symm)
        exact modW_add_penF hu hv
    rw [Finset.sum_congr rfl hterm]
    rw [sum_edgeFinset_add G (fun u => (1 : ℚ) / (2 * (G.degree u : ℚ)))]
    have hvert : ∀ v : V, (G.degree v : ℚ) * ((1 : ℚ) / (2 * (G.degree v : ℚ))) =
        if 0 < G.degree v then (1 / 2 : ℚ) else 0 := by
      intro v
      by_cases h : 0 < G.degree v
      · have hne : (G.degree v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h)
        simp only [h, ↓reduceIte]
        field_simp
      · have h0 : G.degree v = 0 := by omega
        simp [h0]
    simp only [hvert, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Deleting all edges incident to a vertex set `S` (keeping the same vertex type `V`). -/
def deleteVerts (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∉ S ∧ v ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (deleteVerts G S).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ∉ S ∧ v ∉ S))

lemma deleteVerts_neighborFinset_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {u : V} (hu : u ∈ S) :
    (deleteVerts G S).neighborFinset u = ∅ := by
  ext v
  rw [mem_neighborFinset]
  simp [deleteVerts, hu]

lemma deleteVerts_degree_of_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {u : V} (hu : u ∈ S) :
    (deleteVerts G S).degree u = 0 := by
  rw [← card_neighborFinset_eq_degree, deleteVerts_neighborFinset_of_mem G S hu, card_empty]

lemma deleteVerts_neighborFinset_of_not_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {u : V} (hu : u ∉ S) :
    (deleteVerts G S).neighborFinset u = G.neighborFinset u \ S := by
  ext v
  rw [mem_neighborFinset, Finset.mem_sdiff, mem_neighborFinset]
  simp [deleteVerts, hu]

lemma deleteVerts_degree_of_not_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {u : V} (hu : u ∉ S) :
    (deleteVerts G S).degree u = G.degree u - (G.neighborFinset u ∩ S).card := by
  rw [← card_neighborFinset_eq_degree, deleteVerts_neighborFinset_of_not_mem G S hu]
  have h := Finset.card_sdiff_add_card_inter (G.neighborFinset u) S
  rw [card_neighborFinset_eq_degree] at h
  omega

lemma deleteVerts_degree_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u : V) :
    (deleteVerts G S).degree u ≤ G.degree u := by
  by_cases hu : u ∈ S
  · rw [deleteVerts_degree_of_mem G S hu]; exact Nat.zero_le _
  · rw [deleteVerts_degree_of_not_mem G S hu]; exact Nat.sub_le _ _

lemma deleteVerts_edgeFinset_subset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (deleteVerts G S).edgeFinset ⊆ G.edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset] at he ⊢
    exact he.1

lemma mem_deleteVerts_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (e : Sym2 V) :
    e ∈ (deleteVerts G S).edgeFinset ↔ e ∈ G.edgeFinset ∧ ∀ x ∈ e, x ∉ S := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeFinset]
    change (G.Adj u v ∧ u ∉ S ∧ v ∉ S) ↔ G.Adj u v ∧ ∀ x ∈ s(u, v), x ∉ S
    simp

/-- Vertex set covered by a matching `M`. -/
def matchingVerts (M : Finset (Sym2 V)) : Finset V :=
  M.biUnion Sym2.toFinset

omit [Fintype V] in
lemma mem_matchingVerts {M : Finset (Sym2 V)} {v : V} :
    v ∈ matchingVerts M ↔ ∃ e ∈ M, v ∈ e := by
  simp [matchingVerts]

omit [Fintype V] in
lemma card_matchingVerts (G : SimpleGraph V) {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    (matchingVerts M).card = 2 * M.card := by
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Sym2.mem_toFinset] at hv₁ hv₂
    rcases hM.2 e₁ he₁ e₂ he₂ with rfl | hdis
    · exact hne rfl
    · exact hdis v ⟨hv₁, hv₂⟩
  rw [matchingVerts, Finset.card_biUnion hdisj]
  have h2 : ∀ e ∈ M, e.toFinset.card = 2 := by
    intro e he
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM.1 e he))
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

lemma degree_pos_of_mem_matchingVerts (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) {v : V} (hv : v ∈ matchingVerts M) :
    0 < G.degree v := by
  obtain ⟨e, heM, hve⟩ := mem_matchingVerts.mp hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact degree_pos_of_adj G (hM.1 s(v, w) heM)

/-- Every finite graph admits a maximal matching (extending any matching greedily). -/
lemma exists_maximal_matching_superset (G : SimpleGraph V) :
    ∀ M : Finset (Sym2 V), IsEdgeMatching G M →
      ∃ M' : Finset (Sym2 V), M ⊆ M' ∧ IsMaximalEdgeMatching G M' := by
  classical
  intro M
  suffices ∀ k : ℕ, ∀ M : Finset (Sym2 V), (G.edgeFinset \ M).card = k →
      IsEdgeMatching G M → ∃ M' : Finset (Sym2 V), M ⊆ M' ∧ IsMaximalEdgeMatching G M' from
    this (G.edgeFinset \ M).card M rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro M hk hM
    by_cases hmax : ∀ e ∈ G.edgeSet, e ∉ M → ¬ IsEdgeMatching G (insert e M)
    · exact ⟨M, Subset.rfl, hM, hmax⟩
    · push Not at hmax
      obtain ⟨e, heG, heM, hins⟩ := hmax
      have hlt : (G.edgeFinset \ insert e M).card < k := by
        rw [← hk]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨e, Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr heG, heM⟩,
            fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self e M)⟩
        · exact Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert e M)
      obtain ⟨M', hsub, hmax'⟩ := ih _ hlt (insert e M) rfl hins
      exact ⟨M', (Finset.subset_insert e M).trans hsub, hmax'⟩

omit [Fintype V] in
lemma saturationNumber_le_of_maximal (G : SimpleGraph V) {M : Finset (Sym2 V)}
    (hM : IsMaximalEdgeMatching G M) : saturationNumber G ≤ M.card :=
  Nat.sInf_le ⟨M, hM, rfl⟩

lemma saturationNumber_eq_zero_of_edgeFinset_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset = ∅) : saturationNumber G = 0 := by
  have hmax : IsMaximalEdgeMatching G ∅ := by
    refine ⟨⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩,
      fun e he _ _ => ?_⟩
    have : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
    rw [hE] at this
    exact Finset.notMem_empty e this
  exact Nat.eq_zero_of_le_zero (saturationNumber_le_of_maximal G hmax)

/-- Core inductive step for saturation number: deleting the endpoints of any matching `M₀`
satisfies `μ*(G) ≤ |M₀| + μ*(G - V(M₀))`. -/
lemma saturationNumber_le_add_deleteVerts (G : SimpleGraph V)
    {M₀ : Finset (Sym2 V)} (hM₀ : IsEdgeMatching G M₀) :
    saturationNumber G ≤ M₀.card + saturationNumber (deleteVerts G (matchingVerts M₀)) := by
  classical
  set S := matchingVerts M₀
  set G' := deleteVerts G S
  have hne : {n | ∃ M : Finset (Sym2 V), IsMaximalEdgeMatching G' M ∧ M.card = n}.Nonempty := by
    obtain ⟨M', _, hmax'⟩ := exists_maximal_matching_superset G' ∅
      ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    exact ⟨M'.card, M', hmax', rfl⟩
  obtain ⟨M', hM'max, hM'card⟩ := Nat.sInf_mem hne
  have hdisj : Disjoint M₀ M' := by
    rw [Finset.disjoint_left]
    intro e he₀ he'
    have heG' : e ∈ G'.edgeSet := hM'max.1.1 e he'
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ S := mem_matchingVerts.mpr ⟨s(u, v), he₀, Sym2.mem_mk_left u v⟩
      exact heG'.2.1 hu
  have hmatch : IsEdgeMatching G (M₀ ∪ M') := by
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ => ?_⟩
    · rcases Finset.mem_union.mp he with h | h
      · exact hM₀.1 e h
      · have h' := hM'max.1.1 e h
        induction e using Sym2.ind with
        | _ u v => exact h'.1
    · rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
      · exact hM₀.2 e₁ h1 e₂ h2
      · right; intro v ⟨hv1, hv2⟩
        have hvS : v ∈ S := mem_matchingVerts.mpr ⟨e₁, h1, hv1⟩
        have he2G' := hM'max.1.1 e₂ h2
        induction e₂ using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hv2 with rfl | rfl
          · exact he2G'.2.1 hvS
          · exact he2G'.2.2 hvS
      · right; intro v ⟨hv1, hv2⟩
        have hvS : v ∈ S := mem_matchingVerts.mpr ⟨e₂, h2, hv2⟩
        have he1G' := hM'max.1.1 e₁ h1
        induction e₁ using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hv1 with rfl | rfl
          · exact he1G'.2.1 hvS
          · exact he1G'.2.2 hvS
      · exact hM'max.1.2 e₁ h1 e₂ h2
  have hmax : IsMaximalEdgeMatching G (M₀ ∪ M') := by
    refine ⟨hmatch, fun e heG heU hins => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huS : u ∉ S := by
        intro hu
        obtain ⟨f, hfM₀, huf⟩ := mem_matchingVerts.mp hu
        have hfu : f ∈ M₀ ∪ M' := Finset.mem_union_left M' hfM₀
        rcases hins.2 s(u, v) (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hfu) with h | h
        · exact heU (h ▸ hfu)
        · exact h u ⟨Sym2.mem_mk_left u v, huf⟩
      have hvS : v ∉ S := by
        intro hv
        obtain ⟨f, hfM₀, hvf⟩ := mem_matchingVerts.mp hv
        have hfv : f ∈ M₀ ∪ M' := Finset.mem_union_left M' hfM₀
        rcases hins.2 s(u, v) (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hfv) with h | h
        · exact heU (h ▸ hfv)
        · exact h v ⟨Sym2.mem_mk_right u v, hvf⟩
      have heG' : s(u, v) ∈ G'.edgeSet := ⟨heG, huS, hvS⟩
      have heM' : s(u, v) ∉ M' := fun h => heU (Finset.mem_union_right M₀ h)
      refine hM'max.2 s(u, v) heG' heM' ⟨fun f hf => ?_, fun f₁ hf₁ f₂ hf₂ => ?_⟩
      · rcases Finset.mem_insert.mp hf with rfl | hf'
        · exact heG'
        · exact hM'max.1.1 f hf'
      · refine hins.2 f₁ ?_ f₂ ?_
        · rcases Finset.mem_insert.mp hf₁ with rfl | hf'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right M₀ hf')
        · rcases Finset.mem_insert.mp hf₂ with rfl | hf'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right M₀ hf')
  have hle := saturationNumber_le_of_maximal G hmax
  rw [Finset.card_union_of_disjoint hdisj, hM'card] at hle
  exact hle

/-- Exact Penalty Difference for deleting the endpoints of a matching `M₀`. -/
lemma deltaModHarmonic_sub_card_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {M₀ : Finset (Sym2 V)} (hM₀ : IsEdgeMatching G M₀) :
    modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) - (M₀.card : ℚ) =
      ((Finset.univ.filter (fun v : V =>
          v ∉ matchingVerts M₀ ∧ 0 < G.degree v ∧
            (deleteVerts G (matchingVerts M₀)).degree v = 0)).card : ℚ) / 2 +
        totalPenalty (deleteVerts G (matchingVerts M₀)) - totalPenalty G := by
  set S := matchingVerts M₀
  set G' := deleteVerts G S
  rw [modHarmonic_eq_half_active_sub_penalty G, modHarmonic_eq_half_active_sub_penalty G']
  have hpart : (Finset.univ.filter (fun v : V => 0 < G.degree v)).card =
      S.card +
      (Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card +
      (Finset.univ.filter (fun v : V => 0 < G'.degree v)).card := by
    have h1 : Finset.univ.filter (fun v : V => 0 < G.degree v) =
        S ∪ (Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0) ∪
          Finset.univ.filter (fun v : V => 0 < G'.degree v)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hv
        by_cases hvS : v ∈ S
        · exact Or.inl hvS
        · by_cases hv0 : G'.degree v = 0
          · exact Or.inr (Or.inl ⟨hvS, hv, hv0⟩)
          · exact Or.inr (Or.inr (Nat.pos_of_ne_zero hv0))
      · rintro (hvS | ⟨_, hv, _⟩ | hv')
        · exact degree_pos_of_mem_matchingVerts G hM₀ hvS
        · exact hv
        · exact lt_of_lt_of_le hv' (deleteVerts_degree_le G S v)
    have hd2 : Disjoint
        (Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0))
        (Finset.univ.filter (fun v : V => 0 < G'.degree v)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hd1 : Disjoint S
        (Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0) ∪
          Finset.univ.filter (fun v : V => 0 < G'.degree v)) := by
      rw [Finset.disjoint_left]
      intro v hvS h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨hns, _, _⟩ | hv'
      · exact hns hvS
      · have h0 : G'.degree v = 0 := deleteVerts_degree_of_mem G S hvS
        omega
    rw [h1, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
  have hS : (S.card : ℚ) = 2 * (M₀.card : ℚ) := by
    exact_mod_cast card_matchingVerts G hM₀
  have hpartQ : ((Finset.univ.filter (fun v : V => 0 < G.degree v)).card : ℚ) =
      (S.card : ℚ) +
      ((Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) +
      ((Finset.univ.filter (fun v : V => 0 < G'.degree v)).card : ℚ) := by
    exact_mod_cast hpart
  linarith

/-! ### Master Charging Lemmas (`phiF` and `edgeRho`) -/

/-- Number of surviving degree-1 neighbors (in `G`) of a vertex `x` outside `S`. -/
def leafSurv (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℕ :=
  ((deleteVerts G S).neighborFinset x |>.filter (fun y => G.degree y = 1)).card

lemma leafSurv_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    leafSurv G S x ≤ (deleteVerts G S).degree x := by
  unfold leafSurv
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- Per-vertex surplus under the `φ_f` charging scheme for `x ∉ S`. -/
def phiSurplus (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℚ :=
  let G' := deleteVerts G S
  let L := leafSurv G S x
  (∑ s ∈ G.neighborFinset x ∩ S, modW (G.degree s) (G.degree x)) -
    if G'.degree x = 0 ∨ G'.degree x = G.degree x then 0
    else (L : ℚ) * (modW (G'.degree x) 1 - modW (G.degree x) 1) +
      ((G'.degree x - L : ℕ) : ℚ) * phiF (G.degree x) (G'.degree x)

/-- Master Lemma 1 (`φ_f` vertex-charging lower bound on `ΔH_f(S)`). -/
lemma deltaModHarmonic_ge_of_phi (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) (S : Finset V) :
    (∑ e ∈ G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S), edgeModW G e) +
      (∑ x ∈ Finset.univ.filter (fun x => x ∉ S), phiSurplus G S x) ≤
      modHarmonic G - modHarmonic (deleteVerts G S) := by
  set G' := deleteVerts G S
  have hsub : G'.edgeFinset ⊆ G.edgeFinset := deleteVerts_edgeFinset_subset G S
  have hdiff : modHarmonic G - modHarmonic G' =
      (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgeModW G e) -
      (∑ e ∈ G'.edgeFinset, (edgeModW G' e - edgeModW G e)) := by
    unfold modHarmonic
    rw [← Finset.sum_sdiff hsub, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  set E_in := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)
  set E_cut := (G.edgeFinset \ G'.edgeFinset).filter (fun e => ¬ ∀ x ∈ e, x ∈ S)
  have hdel_split : (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgeModW G e) =
      (∑ e ∈ E_in, edgeModW G e) + (∑ e ∈ E_cut, edgeModW G e) := by
    have heq : G.edgeFinset \ G'.edgeFinset = E_in ∪ E_cut := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union, E_in, E_cut, Finset.mem_filter]
      constructor
      · intro ⟨heG, hnot⟩
        by_cases hall : ∀ x ∈ e, x ∈ S
        · exact Or.inl ⟨heG, hall⟩
        · exact Or.inr ⟨⟨heG, hnot⟩, hall⟩
      · rintro (⟨heG, hall⟩ | ⟨⟨heG, hnot⟩, _⟩)
        · refine ⟨heG, fun h => ?_⟩
          rw [mem_deleteVerts_edgeFinset] at h
          induction e using Sym2.ind with
          | _ u v => exact h.2 u (Sym2.mem_mk_left u v) (hall u (Sym2.mem_mk_left u v))
        · exact ⟨heG, hnot⟩
    have hdisj : Disjoint E_in E_cut := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [heq, Finset.sum_union hdisj]
  have hcut_eq : (∑ e ∈ E_cut, edgeModW G e) =
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
        ∑ s ∈ G.neighborFinset x ∩ S, modW (G.degree s) (G.degree x) := by
    have hEcut_sub : E_cut ⊆ G.edgeFinset :=
      (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have h1 : (∑ e ∈ E_cut, edgeModW G e) =
        ∑ e ∈ E_cut, e.lift ⟨fun u v =>
          (if u ∉ S ∧ v ∈ S then modW (G.degree v) (G.degree u) else 0) +
          (if v ∉ S ∧ u ∈ S then modW (G.degree u) (G.degree v) else 0),
          fun _ _ => add_comm _ _⟩ := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he_cut := Finset.mem_filter.mp he
      have he_sdiff := Finset.mem_sdiff.mp he_cut.1
      induction e using Sym2.ind with
      | _ u v =>
        have hnot_all : ¬ (u ∈ S ∧ v ∈ S) := by
          intro ⟨hu, hv⟩
          apply he_cut.2
          intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        have hnot_none : ¬ (u ∉ S ∧ v ∉ S) := by
          intro ⟨hu, hv⟩
          apply he_sdiff.2
          rw [mem_deleteVerts_edgeFinset]
          refine ⟨he_sdiff.1, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        unfold edgeModW
        simp only [Sym2.lift_mk]
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · exfalso; exact hnot_all ⟨hu, hv⟩
        · simp [hu, hv]
        · simp [hu, hv, modW_symm]
        · exfalso; exact hnot_none ⟨hu, hv⟩
    rw [h1, sum_edgeSet_symm_eq G E_cut hEcut_sub]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∉ S
    · simp only [hx]
      have hsub_s : (G.neighborFinset x).filter (fun v => s(x, v) ∈ E_cut) = G.neighborFinset x ∩ S := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, E_cut,
          Finset.mem_sdiff, mem_edgeFinset]
        constructor
        · rintro ⟨hxv, ⟨_, hnot⟩, _⟩
          refine ⟨hxv, ?_⟩
          by_contra hv
          exact hnot ⟨hxv, hx, hv⟩
        · rintro ⟨hxv, hvS⟩
          refine ⟨hxv, ⟨hxv, fun h => h.2.2 hvS⟩,
            fun hall => hx (hall x (Sym2.mem_mk_left x v))⟩
      rw [hsub_s]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsS : s ∈ S := (Finset.mem_inter.mp hs).2
      simp [hsS]
    · simp only [hx]
      symm
      refine Finset.sum_eq_zero fun v _ => ?_
      simp
  let c : V → V → ℚ := fun u v =>
    if G'.degree u = G.degree u then 0
    else if G.degree v = 1 then modW (G'.degree u) 1 - modW (G.degree u) 1
    else phiF (G.degree u) (G'.degree u)
  have hsurv_le : (∑ e ∈ G'.edgeFinset, (edgeModW G' e - edgeModW G e)) ≤
      ∑ u : V, ∑ v ∈ G'.neighborFinset u, c u v := by
    have h1 : (∑ e ∈ G'.edgeFinset, (edgeModW G' e - edgeModW G e)) =
        ∑ e ∈ G'.edgeFinset, e.lift ⟨fun u v => modW (G'.degree u) (G'.degree v) - modW (G.degree u) (G.degree v),
          fun u v => by dsimp only; rw [modW_symm (G'.degree u), modW_symm (G.degree u)]⟩ := by
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => rfl
    rw [h1]
    have h2 := sum_edgeFinset_le_sum_neighbors G' G'.edgeFinset Subset.rfl
      (fun u v => modW (G'.degree u) (G'.degree v) - modW (G.degree u) (G.degree v))
      (fun u v => by rw [modW_symm (G'.degree u), modW_symm (G.degree u)])
      c ?_
    · refine h2.trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [mem_neighborFinset, mem_edgeFinset]
    · intro u v huv
      have huv' : G'.Adj u v := mem_edgeFinset.mp huv
      have hu'pos : 1 ≤ G'.degree u := degree_pos_of_adj G' huv'
      have hv'pos : 1 ≤ G'.degree v := degree_pos_of_adj G' huv'.symm
      have hu_le : G'.degree u ≤ G.degree u := deleteVerts_degree_le G S u
      have hv_le : G'.degree v ≤ G.degree v := deleteVerts_degree_le G S v
      have hu4 : G.degree u ≤ 4 := hdeg u
      have hv4 : G.degree v ≤ 4 := hdeg v
      by_cases hu1 : G.degree u = 1
      · have hu'1 : G'.degree u = 1 := by omega
        have hueq : G'.degree u = G.degree u := by omega
        by_cases hv1 : G.degree v = 1
        · have hv'1 : G'.degree v = 1 := by omega
          have hveq : G'.degree v = G.degree v := by omega
          simp [c, hueq, hveq]
        · by_cases hveq : G'.degree v = G.degree v
          · simp [c, hueq, hveq]
          · simp [c, hueq, hveq, hu1, modW_symm]
      · by_cases hv1 : G.degree v = 1
        · have hv'1 : G'.degree v = 1 := by omega
          have hveq : G'.degree v = G.degree v := by omega
          by_cases hueq : G'.degree u = G.degree u
          · simp [c, hueq, hveq]
          · simp [c, hueq, hveq, hv1]
        · have hu2 : 2 ≤ G.degree u := by omega
          have hv2 : 2 ≤ G.degree v := by omega
          have hphi := phiF_bound hu2 hu4 hu'pos hu_le hv2 hv4 hv'pos hv_le
          have hcu : phiF (G.degree u) (G'.degree u) = c u v := by
            simp only [c, hv1, ↓reduceIte]
            split_ifs with hueq
            · rw [hueq, phiF_self]
            · rfl
          have hcv : phiF (G.degree v) (G'.degree v) = c v u := by
            simp only [c, hu1, ↓reduceIte]
            split_ifs with hveq
            · rw [hveq, phiF_self]
            · rfl
          linarith
  have hsurv_eq : (∑ u : V, ∑ v ∈ G'.neighborFinset u, c u v) =
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
        if G'.degree x = 0 ∨ G'.degree x = G.degree x then 0
        else (leafSurv G S x : ℚ) * (modW (G'.degree x) 1 - modW (G.degree x) 1) +
          ((G'.degree x - leafSurv G S x : ℕ) : ℚ) * phiF (G.degree x) (G'.degree x) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∉ S
    · simp only [hx]
      by_cases h0 : G'.degree x = 0
      · have hemp : G'.neighborFinset x = ∅ := by
          rw [← Finset.card_eq_zero, card_neighborFinset_eq_degree]; exact h0
        simp [h0, hemp]
      · by_cases heq : G'.degree x = G.degree x
        · simp [c, heq]
        · simp only [h0, heq, or_self, ↓reduceIte, c]
          symm
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hpart : ((G'.neighborFinset x).filter (fun y => G.degree y = 1)).card +
              ((G'.neighborFinset x).filter (fun y => ¬ G.degree y = 1)).card = G'.degree x := by
            rw [← Finset.card_union_of_disjoint, ← card_neighborFinset_eq_degree]
            · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter]; tauto
            · rw [Finset.disjoint_left]; intro y h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hsub_card : ((G'.neighborFinset x).filter (fun y => ¬ G.degree y = 1)).card =
              G'.degree x - leafSurv G S x := by
            unfold leafSurv
            change ((G'.neighborFinset x).filter (fun y => ¬ G.degree y = 1)).card =
              G'.degree x - ((G'.neighborFinset x).filter (fun y => G.degree y = 1)).card
            omega
          rw [hsub_card]; rfl
    · have hxS : x ∈ S := by tauto
      have hemp : G'.neighborFinset x = ∅ := deleteVerts_neighborFinset_of_mem G S hxS
      simp [hx, hemp]
  have hphi_sum : (∑ x ∈ Finset.univ.filter (fun x => x ∉ S), phiSurplus G S x) =
      (∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
        ∑ s ∈ G.neighborFinset x ∩ S, modW (G.degree s) (G.degree x)) -
      (∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
        if G'.degree x = 0 ∨ G'.degree x = G.degree x then 0
        else (leafSurv G S x : ℚ) * (modW (G'.degree x) 1 - modW (G.degree x) 1) +
          ((G'.degree x - leafSurv G S x : ℕ) : ℚ) * phiF (G.degree x) (G'.degree x)) := by
    unfold phiSurplus
    rw [Finset.sum_sub_distrib]
  linarith

/-- Per-vertex penalty-drop charge under the `edgeRho` charging scheme for `x ∉ S`,
excluding an optional set `E_ex` of surviving edges evaluated directly. -/
def rhoCharge (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (E_ex : Finset (Sym2 V)) (x : V) : ℚ :=
  let G' := deleteVerts G S
  ∑ y ∈ (G'.neighborFinset x).filter (fun y => s(x, y) ∉ E_ex),
    if G'.degree x = G.degree x then 0
    else if G.degree y = 1 then penF (G.degree x) 1 - penF (G'.degree x) 1
    else edgeRho (G.degree x) (G'.degree x) (G.degree y)

/-- Master Lemma 2 (`edgeRho` vertex-charging upper bound on `P_f(G) - P_f(G - S)`). -/
lemma totalPenalty_sub_le_of_edgeRho (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) (S : Finset V)
    (E_ex : Finset (Sym2 V)) (hE_ex : E_ex ⊆ (deleteVerts G S).edgeFinset) :
    totalPenalty G - totalPenalty (deleteVerts G S) ≤
      (∑ e ∈ G.edgeFinset \ (deleteVerts G S).edgeFinset, edgePenF G e) +
      (∑ e ∈ E_ex, (edgePenF G e - edgePenF (deleteVerts G S) e)) +
      ∑ x ∈ Finset.univ.filter (fun x =>
          x ∉ S ∧ 0 < (deleteVerts G S).degree x ∧ (deleteVerts G S).degree x < G.degree x),
        rhoCharge G S E_ex x := by
  set G' := deleteVerts G S
  have hsub : G'.edgeFinset ⊆ G.edgeFinset := deleteVerts_edgeFinset_subset G S
  have hE' : E_ex ⊆ G'.edgeFinset := hE_ex
  have hdiff : totalPenalty G - totalPenalty G' =
      (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgePenF G e) +
      (∑ e ∈ E_ex, (edgePenF G e - edgePenF G' e)) +
      (∑ e ∈ G'.edgeFinset \ E_ex, (edgePenF G e - edgePenF G' e)) := by
    unfold totalPenalty
    have h1 : (∑ e ∈ G.edgeFinset, edgePenF G e) =
        (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgePenF G e) +
        (∑ e ∈ G'.edgeFinset \ E_ex, edgePenF G e) +
        (∑ e ∈ E_ex, edgePenF G e) := by
      rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hE']
      ring
    have h2 : (∑ e ∈ G'.edgeFinset, edgePenF G' e) =
        (∑ e ∈ G'.edgeFinset \ E_ex, edgePenF G' e) +
        (∑ e ∈ E_ex, edgePenF G' e) := by
      rw [← Finset.sum_sdiff hE']
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have hrem : (∑ e ∈ G'.edgeFinset \ E_ex, (edgePenF G e - edgePenF G' e)) ≤
      ∑ x ∈ Finset.univ.filter (fun x => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
        rhoCharge G S E_ex x := by
    let c : V → V → ℚ := fun u v =>
      if G'.degree u = G.degree u then 0
      else if G.degree v = 1 then penF (G.degree u) 1 - penF (G'.degree u) 1
      else edgeRho (G.degree u) (G'.degree u) (G.degree v)
    have h1 : (∑ e ∈ G'.edgeFinset \ E_ex, (edgePenF G e - edgePenF G' e)) =
        ∑ e ∈ G'.edgeFinset \ E_ex, e.lift ⟨fun u v => penF (G.degree u) (G.degree v) - penF (G'.degree u) (G'.degree v),
          fun u v => by dsimp only; rw [penF_symm (G.degree u), penF_symm (G'.degree u)]⟩ := by
      refine Finset.sum_congr rfl fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => rfl
    rw [h1]
    have h2 := sum_edgeFinset_le_sum_neighbors G' (G'.edgeFinset \ E_ex) Finset.sdiff_subset
      (fun u v => penF (G.degree u) (G.degree v) - penF (G'.degree u) (G'.degree v))
      (fun u v => by rw [penF_symm (G.degree u), penF_symm (G'.degree u)])
      c ?_
    · refine h2.trans (le_of_eq ?_)
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hfilt_eq : (G'.neighborFinset x).filter (fun y => s(x, y) ∈ G'.edgeFinset \ E_ex) =
          (G'.neighborFinset x).filter (fun y => s(x, y) ∉ E_ex) := by
        ext y; simp [mem_neighborFinset, mem_edgeFinset]
      rw [hfilt_eq]
      by_cases hcond : x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x
      · simp only [hcond]; rfl
      · simp only [hcond, ↓reduceIte]
        symm
        by_cases hxS : x ∈ S
        · have hemp : G'.neighborFinset x = ∅ := deleteVerts_neighborFinset_of_mem G S hxS
          simp [hemp]
        · by_cases h0 : G'.degree x = 0
          · have hemp : G'.neighborFinset x = ∅ := by
              rw [← Finset.card_eq_zero, card_neighborFinset_eq_degree]; exact h0
            simp [hemp]
          · have hle : G'.degree x ≤ G.degree x := deleteVerts_degree_le G S x
            have hpos : 0 < G'.degree x := Nat.pos_of_ne_zero h0
            have heq : G'.degree x = G.degree x := by
              by_contra hne
              exact hcond ⟨hxS, hpos, by omega⟩
            refine Finset.sum_eq_zero fun y _ => ?_
            simp [c, heq]
    · intro u v huv
      have huv' : G'.Adj u v := mem_edgeFinset.mp (Finset.mem_sdiff.mp huv).1
      have hu'pos : 1 ≤ G'.degree u := degree_pos_of_adj G' huv'
      have hv'pos : 1 ≤ G'.degree v := degree_pos_of_adj G' huv'.symm
      have hu_le : G'.degree u ≤ G.degree u := deleteVerts_degree_le G S u
      have hv_le : G'.degree v ≤ G.degree v := deleteVerts_degree_le G S v
      have hu4 : G.degree u ≤ 4 := hdeg u
      have hv4 : G.degree v ≤ 4 := hdeg v
      by_cases hu1 : G.degree u = 1
      · have hu'1 : G'.degree u = 1 := by omega
        have hueq : G'.degree u = G.degree u := by omega
        by_cases hv1 : G.degree v = 1
        · have hv'1 : G'.degree v = 1 := by omega
          have hveq : G'.degree v = G.degree v := by omega
          simp [c, hueq, hveq]
        · by_cases hveq : G'.degree v = G.degree v
          · simp [c, hueq, hveq]
          · simp [c, hueq, hveq, hu1, penF_symm]
      · by_cases hv1 : G.degree v = 1
        · have hv'1 : G'.degree v = 1 := by omega
          have hveq : G'.degree v = G.degree v := by omega
          by_cases hueq : G'.degree u = G.degree u
          · simp [c, hueq, hveq]
          · simp [c, hueq, hveq, hv1]
        · have hu2 : 2 ≤ G.degree u := by omega
          have hv2 : 2 ≤ G.degree v := by omega
          have hrho := edgeRho_bound hu2 hu4 hu'pos hu_le hv2 hv4 hv'pos hv_le
          have hcu : edgeRho (G.degree u) (G'.degree u) (G.degree v) = c u v := by
            simp only [c, hv1, ↓reduceIte]
            split_ifs with hueq
            · rw [hueq, edgeRho_self]
            · rfl
          have hcv : edgeRho (G.degree v) (G'.degree v) (G.degree u) = c v u := by
            simp only [c, hu1, ↓reduceIte]
            split_ifs with hveq
            · rw [hveq, edgeRho_self]
            · rfl
          linarith
  linarith

/-! ### Master Induction Reduction -/

/-- If every nonempty subquartic graph has a nonempty matching `M₀` with `ΔH_f(M₀) ≥ |M₀|`,
then `μ*(G) ≤ H_f(G)` for every subquartic graph `G`. -/
lemma saturationNumber_le_modHarmonic_of_step
    (hstep : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, G.degree v ≤ 4) → G.edgeFinset.Nonempty →
      ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
        (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀))) :
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, G.degree v ≤ 4) → (saturationNumber G : ℚ) ≤ modHarmonic G := by
  classical
  intro G _ hdeg
  suffices ∀ m : ℕ, ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → (∀ v : V, G.degree v ≤ 4) →
      (saturationNumber G : ℚ) ≤ modHarmonic G from
    this G.edgeFinset.card G rfl hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hdeg
    rcases G.edgeFinset.eq_empty_or_nonempty with hE | hE
    · rw [saturationNumber_eq_zero_of_edgeFinset_empty G hE]
      unfold modHarmonic
      rw [hE, Finset.sum_empty]; norm_num
    · obtain ⟨M₀, hM₀, hM₀ne, hΔ⟩ := hstep G hdeg hE
      set S := matchingVerts M₀
      set G' := deleteVerts G S
      have hlt : G'.edgeFinset.card < m := by
        rw [← hm]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset (deleteVerts_edgeFinset_subset G S)]
        obtain ⟨e, heM₀⟩ := hM₀ne
        refine ⟨e, mem_edgeFinset.mpr (hM₀.1 e heM₀), ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_deleteVerts_edgeFinset]
          rintro ⟨_, hns⟩
          exact hns u (Sym2.mem_mk_left u v)
            (mem_matchingVerts.mpr ⟨s(u, v), heM₀, Sym2.mem_mk_left u v⟩)
      have hdeg' : ∀ v : V, G'.degree v ≤ 4 :=
        fun v => (deleteVerts_degree_le G S v).trans (hdeg v)
      have hIH : (saturationNumber G' : ℚ) ≤ modHarmonic G' := ih _ hlt G' rfl hdeg'
      have hsat : (saturationNumber G : ℚ) ≤ (M₀.card : ℚ) + (saturationNumber G' : ℚ) := by
        exact_mod_cast saturationNumber_le_add_deleteVerts G hM₀
      linarith

end GraphInfra

/-! ### Helper Toolkit: Matchings, Small Neighborhoods, `phiSurplus` & Budget Master Lemmas -/

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma isEdgeMatching_singleton (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    IsEdgeMatching G {s(u, v)} := by
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ => ?_⟩
  · rw [Finset.mem_singleton.mp he]; exact h
  · left; rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂]

omit [Fintype V] in
lemma matchingVerts_singleton (u v : V) :
    matchingVerts ({s(u, v)} : Finset (Sym2 V)) = {u, v} := by
  ext x; simp [mem_matchingVerts]

omit [Fintype V] in
lemma isEdgeMatching_pair (G : SimpleGraph V) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h22 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂) :
    IsEdgeMatching G {s(u₁, v₁), s(u₂, v₂)} := by
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ => ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | h
    · exact h₁
    · rw [Finset.mem_singleton.mp h]; exact h₂
  · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
    rcases Finset.mem_insert.mp he₂ with rfl | h2
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp h2]
      right; intro x ⟨hx1, hx2⟩
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hx2 with h | h <;> first | exact h12 h | exact h13 h | exact h22 h | exact h23 h
    · rw [Finset.mem_singleton.mp h1]
      right; intro x ⟨hx1, hx2⟩
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hx2 with h | h <;> first | exact h12 h.symm | exact h13 h.symm | exact h22 h.symm | exact h23 h.symm
    · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]; exact Or.inl rfl

omit [Fintype V] in
lemma card_pair_matching {u₁ v₁ u₂ v₂ : V} (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) :
    ({s(u₁, v₁), s(u₂, v₂)} : Finset (Sym2 V)).card = 2 := by
  refine Finset.card_pair ?_
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact h12 h
  · exact h13 h

omit [Fintype V] in
lemma matchingVerts_pair (u₁ v₁ u₂ v₂ : V) :
    matchingVerts ({s(u₁, v₁), s(u₂, v₂)} : Finset (Sym2 V)) = {u₁, v₁, u₂, v₂} := by
  ext x; simp [mem_matchingVerts]; tauto

omit [Fintype V] in
lemma isEdgeMatching_triple (G : SimpleGraph V) {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃)
    (d12 : u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂)
    (d13 : u₁ ≠ u₃ ∧ u₁ ≠ v₃ ∧ v₁ ≠ u₃ ∧ v₁ ≠ v₃)
    (d23 : u₂ ≠ u₃ ∧ u₂ ≠ v₃ ∧ v₂ ≠ u₃ ∧ v₂ ≠ v₃) :
    IsEdgeMatching G {s(u₁, v₁), s(u₂, v₂), s(u₃, v₃)} := by
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ => ?_⟩
  · rcases Finset.mem_insert.mp he with rfl | he
    · exact h₁
    · rcases Finset.mem_insert.mp he with rfl | he
      · exact h₂
      · rw [Finset.mem_singleton.mp he]; exact h₃
  · rcases Finset.mem_insert.mp he₁ with rfl | he₁
    · rcases Finset.mem_insert.mp he₂ with rfl | he₂
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp he₂ with rfl | he₂
        · right; intro x ⟨hx1, hx2⟩
          rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
            simp_all
        · rw [Finset.mem_singleton.mp he₂]; right; intro x ⟨hx1, hx2⟩
          rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
            simp_all
    · rcases Finset.mem_insert.mp he₁ with rfl | he₁
      · rcases Finset.mem_insert.mp he₂ with rfl | he₂
        · right; intro x ⟨hx1, hx2⟩
          rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
            simp_all [eq_comm]
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂
          · exact Or.inl rfl
          · rw [Finset.mem_singleton.mp he₂]; right; intro x ⟨hx1, hx2⟩
            rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
              simp_all
      · rw [Finset.mem_singleton.mp he₁]
        rcases Finset.mem_insert.mp he₂ with rfl | he₂
        · right; intro x ⟨hx1, hx2⟩
          rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
            simp_all [eq_comm]
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂
          · right; intro x ⟨hx1, hx2⟩
            rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hx2 with h | h <;>
              simp_all [eq_comm]
          · rw [Finset.mem_singleton.mp he₂]; exact Or.inl rfl

omit [Fintype V] in
lemma card_triple_matching {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (d12 : u₁ ≠ u₂ ∧ u₁ ≠ v₂) (d13 : u₁ ≠ u₃ ∧ u₁ ≠ v₃) (d23 : u₂ ≠ u₃ ∧ u₂ ≠ v₃) :
    ({s(u₁, v₁), s(u₂, v₂), s(u₃, v₃)} : Finset (Sym2 V)).card = 3 := by
  rw [Finset.card_insert_of_notMem, card_pair_matching d23.1 d23.2]
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]
  exact ⟨by tauto, by tauto⟩

omit [Fintype V] in
lemma matchingVerts_triple (u₁ v₁ u₂ v₂ u₃ v₃ : V) :
    matchingVerts ({s(u₁, v₁), s(u₂, v₂), s(u₃, v₃)} : Finset (Sym2 V)) =
      {u₁, v₁, u₂, v₂, u₃, v₃} := by
  ext x; simp [mem_matchingVerts]; tauto

/-! #### Small-cardinality finset decomposition lemmas -/

omit [Fintype V] in
lemma exists_pair_of_card_two {s : Finset V} (h : s.card = 2) :
    ∃ x y : V, x ≠ y ∧ s = {x, y} :=
  Finset.card_eq_two.mp h

omit [Fintype V] in
lemma exists_triple_of_card_three {s : Finset V} (h : s.card = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} :=
  Finset.card_eq_three.mp h

omit [Fintype V] in
lemma exists_quad_of_card_four {s : Finset V} (h : s.card = 4) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h3 : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := Finset.card_eq_three.mp h3
  have hab : a ≠ b := fun h => by
    have : a ∈ s.erase a := by rw [heq, h]; simp
    exact (Finset.mem_erase.mp this).1 rfl
  have hac : a ≠ c := fun h => by
    have : a ∈ s.erase a := by rw [heq, h]; simp
    exact (Finset.mem_erase.mp this).1 rfl
  have had : a ≠ d := fun h => by
    have : a ∈ s.erase a := by rw [heq, h]; simp
    exact (Finset.mem_erase.mp this).1 rfl
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  rw [← Finset.insert_erase ha, heq]

omit [Fintype V] in
lemma exists_distinct_pair_or_eq_singleton {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) :
    (∃ a ∈ A, ∃ b ∈ B, a ≠ b) ∨ (∃ q : V, A = {q} ∧ B = {q}) := by
  by_cases h : ∃ a ∈ A, ∃ b ∈ B, a ≠ b
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨q, hqA⟩ := hA
    obtain ⟨r, hrB⟩ := hB
    have hqr : q = r := h q hqA r hrB
    subst hqr
    refine ⟨q, ?_, ?_⟩
    · ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => h x hx q hrB, fun hx => hx ▸ hqA⟩
    · ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => (h q hqA x hx).symm, fun hx => hx ▸ hrB⟩

omit [Fintype V] in
lemma exists_triple_distinct_or_eq_pair {A B C : Finset V}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hC : 2 ≤ C.card) :
    (∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
      (∃ x y : V, x ≠ y ∧ A = {x, y} ∧ B = {x, y} ∧ C = {x, y}) := by
  by_cases h : ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c
  · exact Or.inl h
  · right
    -- Pick two distinct elements x, y in A.
    obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hA' : (A.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA]; omega)
    obtain ⟨y, hyA'⟩ := hA'
    have hyx : y ≠ x := (Finset.mem_erase.mp hyA').1
    have hyA : y ∈ A := (Finset.mem_erase.mp hyA').2
    -- Any element outside {x, y} in A ∪ B ∪ C would yield a distinct triple!
    have hsub : ∀ S ∈ ({A, B, C} : Finset (Finset V)), S ⊆ {x, y} := by
      -- Prove individually for C, B, A.
      intro S hS
      have hC_sub : C ⊆ {x, y} := by
        intro c hcC
        by_contra hcxy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcxy
        -- Pick b ∈ B with b ≠ c (exists since |B| ≥ 2).
        have hB' : (B.erase c).Nonempty :=
          Finset.card_pos.mp (by
            by_cases hcb : c ∈ B
            · rw [Finset.card_erase_of_mem hcb]; omega
            · rw [Finset.erase_eq_of_notMem hcb]; omega)
        obtain ⟨b, hb'⟩ := hB'
        have hbc : b ≠ c := (Finset.mem_erase.mp hb').1
        have hbB : b ∈ B := (Finset.mem_erase.mp hb').2
        by_cases hbx : b = x
        · exact h ⟨y, hyA, b, hbB, c, hcC, by rw [hbx]; exact hyx, Ne.symm hcxy.2, hbc⟩
        · exact h ⟨x, hxA, b, hbB, c, hcC, Ne.symm hbx, Ne.symm hcxy.1, hbc⟩
      have hB_sub : B ⊆ {x, y} := by
        intro b hbB
        by_contra hbxy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbxy
        have hC' : (C.erase b).Nonempty :=
          Finset.card_pos.mp (by
            by_cases hbc : b ∈ C
            · rw [Finset.card_erase_of_mem hbc]; omega
            · rw [Finset.erase_eq_of_notMem hbc]; omega)
        obtain ⟨c, hc'⟩ := hC'
        have hcb : c ≠ b := (Finset.mem_erase.mp hc').1
        have hcC : c ∈ C := (Finset.mem_erase.mp hc').2
        by_cases hcx : c = x
        · exact h ⟨y, hyA, b, hbB, c, hcC, Ne.symm hbxy.2, by rw [hcx]; exact hyx, hcb.symm⟩
        · exact h ⟨x, hxA, b, hbB, c, hcC, Ne.symm hbxy.1, Ne.symm hcx, hcb.symm⟩
      have hA_sub : A ⊆ {x, y} := by
        intro a haA
        by_contra haxy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haxy
        -- Since B ⊆ {x,y} and |B| ≥ 2, B = {x,y}; similarly C = {x,y}.
        have hB_eq : B = {x, y} := Finset.eq_of_subset_of_card_le hB_sub
          (by rw [Finset.card_pair hyx.symm]; exact hB)
        have hC_eq : C = {x, y} := Finset.eq_of_subset_of_card_le hC_sub
          (by rw [Finset.card_pair hyx.symm]; exact hC)
        exact h ⟨a, haA, x, by rw [hB_eq]; simp, y, by rw [hC_eq]; simp, haxy.1, haxy.2, hyx.symm⟩
      rcases Finset.mem_insert.mp hS with rfl | hS
      · exact hA_sub
      · rcases Finset.mem_insert.mp hS with rfl | hS
        · exact hB_sub
        · rw [Finset.mem_singleton.mp hS]; exact hC_sub
    have hAeq : A = {x, y} := Finset.eq_of_subset_of_card_le
      (hsub A (by simp)) (by rw [Finset.card_pair hyx.symm]; exact hA)
    have hBeq : B = {x, y} := Finset.eq_of_subset_of_card_le
      (hsub B (by simp)) (by rw [Finset.card_pair hyx.symm]; exact hB)
    have hCeq : C = {x, y} := Finset.eq_of_subset_of_card_le
      (hsub C (by simp)) (by rw [Finset.card_pair hyx.symm]; exact hC)
    exact ⟨x, y, hyx.symm, hAeq, hBeq, hCeq⟩

/-! #### `phiSurplus` Lower Bounds -/

/-- Number of degree-1 neighbors of `u` in `G`. -/
def leafCount (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ((G.neighborFinset u).filter (fun v => G.degree v = 1)).card

lemma leafSurv_le_leafCount (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    leafSurv G S x ≤ leafCount G x := by
  unfold leafSurv leafCount
  refine Finset.card_le_card fun y hy => ?_
  simp only [Finset.mem_filter, mem_neighborFinset] at hy ⊢
  exact ⟨hy.1.1, hy.2⟩

/-- Worst-case `φ_f` surplus for a vertex of degree `a` dropping to `a'` with `L` surviving leaves. -/
def phiDropBound840 (a a' L : ℕ) : ℤ :=
  ((a - a' : ℕ) : ℤ) * modW840 4 a - (L : ℤ) * (modW840 a' 1 - modW840 a 1) -
    ((a' - L : ℕ) : ℤ) * phiF840 a a'

def phiDropBound (a a' L : ℕ) : ℚ := (phiDropBound840 a a' L : ℚ) / 840

lemma phiDropBound_le_phiSurplus (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) (S : Finset V) {x : V} (hx : x ∉ S)
    (hpos : 0 < (deleteVerts G S).degree x) (hlt : (deleteVerts G S).degree x < G.degree x) :
    phiDropBound (G.degree x) ((deleteVerts G S).degree x) (leafSurv G S x) ≤ phiSurplus G S x := by
  set G' := deleteVerts G S
  set a := G.degree x
  set a' := G'.degree x
  set L := leafSurv G S x
  have ha1 : 1 ≤ a := by omega
  have ha4 : a ≤ 4 := hdeg x
  have ha'1 : 1 ≤ a' := hpos
  have ha'4 : a' ≤ 4 := by omega
  have hcut : (G.neighborFinset x ∩ S).card = a - a' := by
    have h : a' = a - (G.neighborFinset x ∩ S).card := deleteVerts_degree_of_not_mem G S hx
    have hle : (G.neighborFinset x ∩ S).card ≤ a := by
      change (G.neighborFinset x ∩ S).card ≤ G.degree x
      rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.inter_subset_left
    omega
  have hdel : ((a - a' : ℕ) : ℚ) * modW 4 a ≤
      ∑ s ∈ G.neighborFinset x ∩ S, modW (G.degree s) a := by
    calc ((a - a' : ℕ) : ℚ) * modW 4 a
        = ∑ _s ∈ G.neighborFinset x ∩ S, modW 4 a := by
          rw [Finset.sum_const, nsmul_eq_mul, hcut]
      _ ≤ ∑ s ∈ G.neighborFinset x ∩ S, modW (G.degree s) a := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsx : G.Adj s x := ((G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1).symm
          exact modW_ge_four (degree_pos_of_adj G hsx) (hdeg s) ha1 ha4
  have hcond : ¬ (a' = 0 ∨ a' = a) := by omega
  unfold phiSurplus
  change phiDropBound a a' L ≤
    (∑ s ∈ G.neighborFinset x ∩ S, modW (G.degree s) a) -
      if a' = 0 ∨ a' = a then 0
      else (L : ℚ) * (modW a' 1 - modW a 1) + ((a' - L : ℕ) : ℚ) * phiF a a'
  simp only [hcond, ↓reduceIte]
  unfold phiDropBound phiDropBound840 phiF
  rw [modW_eq_div840 (by omega) (by omega) ha1 ha4] at hdel
  rw [modW_eq_div840 ha'1 ha'4 (by omega) (by omega),
      modW_eq_div840 ha1 ha4 (by omega) (by omega)]
  push_cast
  linarith

lemma phiDropBound_ge_neg_1_20 {a a' L : ℕ}
    (ha4 : a ≤ 4) (ha'1 : 1 ≤ a') (hlt : a' < a) (hL : L ≤ a') (hLa : L ≤ a - 1) :
    -(1 / 20 : ℚ) * ((a - a' : ℕ) : ℚ) ≤ phiDropBound a a' L := by
  unfold phiDropBound
  have h : ∀ (x x' l : Fin 5), 1 ≤ x'.1 → x'.1 < x.1 → l.1 ≤ x'.1 → l.1 ≤ x.1 - 1 →
      -42 * ((x.1 - x'.1 : ℕ) : ℤ) ≤ phiDropBound840 x.1 x'.1 l.1 := by decide
  have hi := h ⟨a, by omega⟩ ⟨a', by omega⟩ ⟨L, by omega⟩ ha'1 hlt hL hLa
  have hq : (-42 : ℚ) * ((a - a' : ℕ) : ℚ) ≤ (phiDropBound840 a a' L : ℚ) := by exact_mod_cast hi
  linarith

lemma phiDropBound_ge_neg_1_21 {a a' L : ℕ}
    (ha4 : a ≤ 4) (ha'1 : 1 ≤ a') (hlt : a' < a) (hL : L ≤ a') (hL2 : L ≤ 2) :
    -(1 / 21 : ℚ) * ((a - a' : ℕ) : ℚ) ≤ phiDropBound a a' L := by
  unfold phiDropBound
  have h : ∀ (x x' l : Fin 5), 1 ≤ x'.1 → x'.1 < x.1 → l.1 ≤ x'.1 → l.1 ≤ 2 →
      -40 * ((x.1 - x'.1 : ℕ) : ℤ) ≤ phiDropBound840 x.1 x'.1 l.1 := by decide
  have hi := h ⟨a, by omega⟩ ⟨a', by omega⟩ ⟨L, by omega⟩ ha'1 hlt hL hL2
  have hq : (-40 : ℚ) * ((a - a' : ℕ) : ℚ) ≤ (phiDropBound840 a a' L : ℚ) := by exact_mod_cast hi
  linarith

lemma phiDropBound_ge_neg_1_60 {a a' L : ℕ}
    (ha4 : a ≤ 4) (ha'1 : 1 ≤ a') (hlt : a' < a) (hL : L ≤ a') (hL2 : L ≤ 2)
    (hnot32 : ¬ (a = 3 ∧ L = 2)) :
    -(1 / 60 : ℚ) * ((a - a' : ℕ) : ℚ) ≤ phiDropBound a a' L := by
  unfold phiDropBound
  have h : ∀ (x x' l : Fin 5), 1 ≤ x'.1 → x'.1 < x.1 → l.1 ≤ x'.1 → l.1 ≤ 2 →
      ¬ (x.1 = 3 ∧ l.1 = 2) → -14 * ((x.1 - x'.1 : ℕ) : ℤ) ≤ phiDropBound840 x.1 x'.1 l.1 := by
    decide
  have hi := h ⟨a, by omega⟩ ⟨a', by omega⟩ ⟨L, by omega⟩ ha'1 hlt hL hL2 hnot32
  have hq : (-14 : ℚ) * ((a - a' : ℕ) : ℚ) ≤ (phiDropBound840 a a' L : ℚ) := by exact_mod_cast hi
  linarith

lemma phiDropBound_ge_zero {a a' L : ℕ}
    (ha4 : a ≤ 4) (ha'1 : 1 ≤ a') (hlt : a' < a) (hL : L ≤ a') (hL1 : L ≤ 1) :
    0 ≤ phiDropBound a a' L := by
  unfold phiDropBound
  have h : ∀ (x x' l : Fin 5), 1 ≤ x'.1 → x'.1 < x.1 → l.1 ≤ x'.1 → l.1 ≤ 1 →
      0 ≤ phiDropBound840 x.1 x'.1 l.1 := by decide
  have hi := h ⟨a, by omega⟩ ⟨a', by omega⟩ ⟨L, by omega⟩ ha'1 hlt hL hL1
  have hq : (0 : ℚ) ≤ (phiDropBound840 a a' L : ℚ) := by exact_mod_cast hi
  linarith

lemma phiDropBound_ge_29_420 {a a' : ℕ}
    (ha4 : a ≤ 4) (ha'1 : 1 ≤ a') (hlt : a' < a) :
    (29 / 420 : ℚ) * ((a - a' : ℕ) : ℚ) ≤ phiDropBound a a' 0 := by
  unfold phiDropBound
  have h : ∀ (x x' : Fin 5), 1 ≤ x'.1 → x'.1 < x.1 →
      58 * ((x.1 - x'.1 : ℕ) : ℤ) ≤ phiDropBound840 x.1 x'.1 0 := by decide
  have hi := h ⟨a, by omega⟩ ⟨a', by omega⟩ ha'1 hlt
  have hq : (58 : ℚ) * ((a - a' : ℕ) : ℚ) ≤ (phiDropBound840 a a' 0 : ℚ) := by exact_mod_cast hi
  linarith

lemma phiSurplus_of_deg_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V}
    (hx : x ∉ S) (heq : (deleteVerts G S).degree x = G.degree x) :
    phiSurplus G S x = 0 := by
  have h0 : (G.neighborFinset x ∩ S).card = 0 := by
    have h := deleteVerts_degree_of_not_mem G S hx
    have hle : (G.neighborFinset x ∩ S).card ≤ G.degree x := by
      rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.inter_subset_left
    omega
  have hemp : G.neighborFinset x ∩ S = ∅ := Finset.card_eq_zero.mp h0
  simp [phiSurplus, hemp, heq]

lemma phiSurplus_of_deg_zero (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V}
    (h0 : (deleteVerts G S).degree x = 0) :
    phiSurplus G S x = ∑ s ∈ G.neighborFinset x ∩ S, modW (G.degree s) (G.degree x) := by
  simp [phiSurplus, h0]

lemma phiSurplus_nonneg_of_deg_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) (S : Finset V) {x : V}
    (h0 : (deleteVerts G S).degree x = 0) :
    0 ≤ phiSurplus G S x := by
  rw [phiSurplus_of_deg_zero G S h0]
  refine Finset.sum_nonneg fun s hs => ?_
  have hsx : G.Adj s x := ((G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1).symm
  have h1 := modW_ge_four (degree_pos_of_adj G hsx) (hdeg s)
    (degree_pos_of_adj G hsx.symm) (hdeg x)
  have h2 : (0 : ℚ) ≤ modW 4 (G.degree x) := by
    have hx1 : 1 ≤ G.degree x := degree_pos_of_adj G hsx.symm
    have hx4 : G.degree x ≤ 4 := hdeg x
    interval_cases (G.degree x) <;> norm_num [modW]
  linarith

/-! #### Double-Counting Cut Edges and Master Per-External-Edge Budget Lemma -/

/-- Double counting across a cut `(S, V \ S)`:
`∑_{x ∈ X} ∑_{s ∈ N(x) ∩ S} g s x = ∑_{s ∈ S} ∑_{x ∈ N(s) ∩ X} g s x`. -/
lemma sum_cut_swap (G : SimpleGraph V) [DecidableRel G.Adj] (S X : Finset V) (g : V → V → ℚ) :
    (∑ x ∈ X, ∑ s ∈ G.neighborFinset x ∩ S, g s x) =
      ∑ s ∈ S, ∑ x ∈ G.neighborFinset s ∩ X, g s x := by
  have h1 : ∀ x, ∑ s ∈ G.neighborFinset x ∩ S, g s x =
      ∑ s ∈ S, if G.Adj x s then g s x else 0 := by
    intro x
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext s; simp [Finset.mem_inter, mem_neighborFinset, and_comm]
  have h2 : ∀ s, ∑ x ∈ G.neighborFinset s ∩ X, g s x =
      ∑ x ∈ X, if G.Adj x s then g s x else 0 := by
    intro s
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp [Finset.mem_inter, mem_neighborFinset, adj_comm, and_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- Master Budget Lemma: decomposes `totalPenalty G - totalPenalty G'` for a matching `M₀`
with vertex set `S = matchingVerts M₀`, known isolated set `I₀`, known internal edges `E₀`,
and per-external-edge budget `B : ℕ → ℚ`. -/
lemma deltaModHarmonic_ge_of_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    {M₀ : Finset (Sym2 V)} (hM₀ : IsEdgeMatching G M₀)
    (I₀ : Finset V)
    (hI₀ : ∀ x ∈ I₀, x ∉ matchingVerts M₀ ∧ 0 < G.degree x ∧
      (deleteVerts G (matchingVerts M₀)).degree x = 0)
    (E₀ : Finset (Sym2 V))
    (hE₀ : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ matchingVerts M₀))
    (B : ℕ → ℚ) (hB_nn : ∀ s ∈ matchingVerts M₀, 0 ≤ B (G.degree s))
    (hB_in : ∀ u ∈ matchingVerts M₀, ∀ v ∈ matchingVerts M₀, G.Adj u v → s(u, v) ∉ E₀ →
      penF (G.degree u) (G.degree v) ≤ B (G.degree u) + B (G.degree v))
    (hB_iso : ∀ x : V, x ∉ matchingVerts M₀ → 0 < G.degree x →
      (deleteVerts G (matchingVerts M₀)).degree x = 0 → x ∉ I₀ →
      (∑ s ∈ G.neighborFinset x ∩ matchingVerts M₀, penF (G.degree s) (G.degree x)) ≤ 1 / 2)
    (hB_drop : ∀ x : V, x ∉ matchingVerts M₀ →
      0 < (deleteVerts G (matchingVerts M₀)).degree x →
      (deleteVerts G (matchingVerts M₀)).degree x < G.degree x →
      (∑ s ∈ G.neighborFinset x ∩ matchingVerts M₀, penF (G.degree s) (G.degree x)) +
        rhoCharge G (matchingVerts M₀) ∅ x ≤
      ∑ s ∈ G.neighborFinset x ∩ matchingVerts M₀, B (G.degree s))
    (hbudget :
      (∑ e ∈ E₀, edgePenF G e) +
      (∑ x ∈ I₀, ∑ s ∈ G.neighborFinset x ∩ matchingVerts M₀, penF (G.degree s) (G.degree x)) +
      (∑ s ∈ matchingVerts M₀,
        (((G.neighborFinset s).filter (fun t => t ∉ I₀ ∧ s(s, t) ∉ E₀)).card : ℚ) *
          B (G.degree s)) ≤
      (I₀.card : ℚ) / 2) :
    (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  set S := matchingVerts M₀
  set G' := deleteVerts G S
  set I_S := Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)
  set X_drop := Finset.univ.filter (fun x : V => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x)
  have hI₀_sub : I₀ ⊆ I_S := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI₀ x hx⟩
  -- Apply exact penalty difference and Master Lemma 2 with E_ex = ∅.
  have heq := deltaModHarmonic_sub_card_eq G hM₀
  have hpen := totalPenalty_sub_le_of_edgeRho G hdeg S ∅ (Finset.empty_subset _)
  simp only [Finset.sum_empty, add_zero] at hpen
  -- Partition deleted edges G.edgeFinset \ G'.edgeFinset into E₀, E_extra, E_iso, E_drop.
  set E_in := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)
  set E_cut := (G.edgeFinset \ G'.edgeFinset).filter (fun e => ¬ ∀ x ∈ e, x ∈ S)
  have hdel_split : (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgePenF G e) =
      (∑ e ∈ E₀, edgePenF G e) + (∑ e ∈ E_in \ E₀, edgePenF G e) + (∑ e ∈ E_cut, edgePenF G e) := by
    have heq_del : G.edgeFinset \ G'.edgeFinset = E_in ∪ E_cut := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_union, E_in, E_cut, Finset.mem_filter]
      constructor
      · intro ⟨heG, hnot⟩
        by_cases hall : ∀ x ∈ e, x ∈ S
        · exact Or.inl ⟨heG, hall⟩
        · exact Or.inr ⟨⟨heG, hnot⟩, hall⟩
      · rintro (⟨heG, hall⟩ | ⟨⟨heG, hnot⟩, _⟩)
        · refine ⟨heG, fun h => ?_⟩
          rw [mem_deleteVerts_edgeFinset] at h
          induction e using Sym2.ind with
          | _ u v => exact h.2 u (Sym2.mem_mk_left u v) (hall u (Sym2.mem_mk_left u v))
        · exact ⟨heG, hnot⟩
    have hdisj : Disjoint E_in E_cut := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [heq_del, Finset.sum_union hdisj, ← Finset.sum_sdiff hE₀]
    ring
  -- Rewrite E_cut sum as ∑_{x ∉ S} ∑_{s ∈ N(x) ∩ S} penF(deg s, deg x), split over I₀, I_S \ I₀, X_drop!
  have hcut_eq : (∑ e ∈ E_cut, edgePenF G e) =
      (∑ x ∈ I₀, ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) +
      (∑ x ∈ I_S \ I₀, ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) +
      (∑ x ∈ X_drop, ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) := by
    have hEcut_sub : E_cut ⊆ G.edgeFinset := (Finset.filter_subset _ _).trans Finset.sdiff_subset
    have h1 : (∑ e ∈ E_cut, edgePenF G e) =
        ∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
          ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x) := by
      have ha : (∑ e ∈ E_cut, edgePenF G e) =
          ∑ e ∈ E_cut, e.lift ⟨fun u v =>
            (if u ∉ S ∧ v ∈ S then penF (G.degree v) (G.degree u) else 0) +
            (if v ∉ S ∧ u ∈ S then penF (G.degree u) (G.degree v) else 0),
            fun _ _ => add_comm _ _⟩ := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he_cut := Finset.mem_filter.mp he
        have he_sd := Finset.mem_sdiff.mp he_cut.1
        induction e using Sym2.ind with
        | _ u v =>
          unfold edgePenF; simp only [Sym2.lift_mk]
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
          · exfalso; apply he_cut.2; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
          · simp [hu, hv]
          · simp [hu, hv, penF_symm]
          · exfalso; apply he_sd.2; rw [mem_deleteVerts_edgeFinset]
            refine ⟨he_sd.1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
      rw [ha, sum_edgeSet_symm_eq G E_cut hEcut_sub]
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∉ S
      · simp only [hx]
        have hsub_s : (G.neighborFinset x).filter (fun v => s(x, v) ∈ E_cut) = G.neighborFinset x ∩ S := by
          ext v; simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, E_cut,
            Finset.mem_sdiff, mem_edgeFinset]
          constructor
          · rintro ⟨hxv, ⟨_, hnot⟩, _⟩
            refine ⟨hxv, ?_⟩; by_contra hv; exact hnot ⟨hxv, hx, hv⟩
          · rintro ⟨hxv, hvS⟩
            refine ⟨hxv, ⟨hxv, fun h => h.2.2 hvS⟩, fun hall => hx (hall x (Sym2.mem_mk_left x v))⟩
        rw [hsub_s]; refine Finset.sum_congr rfl fun s hs => ?_
        simp [(Finset.mem_inter.mp hs).2]
      · simp only [hx]; symm; refine Finset.sum_eq_zero fun _ _ => by simp
    rw [h1]
    -- Every x ∉ S with (N(x) ∩ S).Nonempty is in I_S ∪ X_drop!
    have hdisj_IX : Disjoint I_S X_drop := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [I_S, X_drop, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hsub_IX : I_S ∪ X_drop ⊆ Finset.univ.filter (fun x => x ∉ S) := by
      intro x hx
      simp only [Finset.mem_union, I_S, X_drop, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      tauto
    have hzero_rem : ∀ x ∈ (Finset.univ.filter (fun x => x ∉ S)) \ (I_S ∪ X_drop),
        (∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) = 0 := by
      intro x hx
      have hx_ns : x ∉ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      have hx_not : x ∉ I_S ∪ X_drop := (Finset.mem_sdiff.mp hx).2
      have hemp : G.neighborFinset x ∩ S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have hxs : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1
        have hpos : 0 < G.degree x := degree_pos_of_adj G hxs
        have hlt : G'.degree x < G.degree x := by
          have h : G'.degree x = G.degree x - (G.neighborFinset x ∩ S).card :=
            deleteVerts_degree_of_not_mem G S hx_ns
          have hc : 0 < (G.neighborFinset x ∩ S).card := Finset.card_pos.mpr ⟨s, hs⟩
          omega
        by_cases h0 : G'.degree x = 0
        · exact hx_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ns, hpos, h0⟩))
        · exact hx_not (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hx_ns, Nat.pos_of_ne_zero h0, hlt⟩))
      rw [hemp, Finset.sum_empty]
    rw [← Finset.sum_sdiff hsub_IX, Finset.sum_eq_zero hzero_rem, zero_add,
        Finset.sum_union hdisj_IX, ← Finset.sum_sdiff hI₀_sub]
    ring
  -- Bound E_in \ E₀ using hB_in!
  have hEin_le : (∑ e ∈ E_in \ E₀, edgePenF G e) ≤
      ∑ s ∈ S, ∑ t ∈ (G.neighborFinset s).filter (fun t => t ∈ S ∧ s(s, t) ∉ E₀), B (G.degree s) := by
    have hsub_in : E_in \ E₀ ⊆ G.edgeFinset := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    have h1 := sum_edgeFinset_le_sum_neighbors G (E_in \ E₀) hsub_in
      (fun u v => penF (G.degree u) (G.degree v)) (fun u v => penF_symm _ _)
      (fun u _ => B (G.degree u)) (fun u v huv => by
        have hmem := Finset.mem_sdiff.mp huv
        have hfi := Finset.mem_filter.mp hmem.1
        exact hB_in u (hfi.2 u (Sym2.mem_mk_left u v)) v (hfi.2 v (Sym2.mem_mk_right u v))
          (mem_edgeFinset.mp hfi.1) hmem.2)
    refine h1.trans (le_of_eq ?_)
    symm
    have hS_eq : (∑ s ∈ S, ∑ t ∈ (G.neighborFinset s).filter (fun t => t ∈ S ∧ s(s, t) ∉ E₀), B (G.degree s)) =
        ∑ u : V, if u ∈ S then ∑ t ∈ (G.neighborFinset u).filter (fun t => t ∈ S ∧ s(u, t) ∉ E₀), B (G.degree u) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp
    rw [hS_eq]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_sdiff, E_in, mem_edgeFinset]
      constructor
      · rintro ⟨huv, hvS, hnot⟩
        exact ⟨huv, ⟨huv, fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩, hnot⟩
      · rintro ⟨huv, ⟨_, hall⟩, hnot⟩
        exact ⟨huv, hall v (Sym2.mem_mk_right u v), hnot⟩
    · simp only [hu, ↓reduceIte]
      have hemp : (G.neighborFinset u).filter (fun v => s(u, v) ∈ E_in \ E₀) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
        have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).2).1).2
        exact hu (h u (Sym2.mem_mk_left u v))
      rw [hemp, Finset.sum_empty]
  -- Bound X_drop term using hB_drop + sum_cut_swap!
  have hXdrop_le : (∑ x ∈ X_drop, ((∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) +
        rhoCharge G S ∅ x)) ≤
      ∑ s ∈ S, ∑ _x ∈ G.neighborFinset s ∩ X_drop, B (G.degree s) := by
    calc (∑ x ∈ X_drop, ((∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) +
            rhoCharge G S ∅ x))
        ≤ ∑ x ∈ X_drop, ∑ s ∈ G.neighborFinset x ∩ S, B (G.degree s) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hf := Finset.mem_filter.mp hx
          exact hB_drop x hf.2.1 hf.2.2.1 hf.2.2.2
      _ = ∑ s ∈ S, ∑ _x ∈ G.neighborFinset s ∩ X_drop, B (G.degree s) :=
          sum_cut_swap G S X_drop (fun s _ => B (G.degree s))
  -- Combine E_in \ E₀ and X_drop neighbor sums at each s ∈ S!
  have hcomb_S : (∑ s ∈ S, ∑ _t ∈ (G.neighborFinset s).filter (fun t => t ∈ S ∧ s(s, t) ∉ E₀), B (G.degree s)) +
      (∑ s ∈ S, ∑ _x ∈ G.neighborFinset s ∩ X_drop, B (G.degree s)) ≤
      ∑ s ∈ S, (((G.neighborFinset s).filter (fun t => t ∉ I₀ ∧ s(s, t) ∉ E₀)).card : ℚ) * B (G.degree s) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hB_nn s hs)
    have hdisj : Disjoint
        ((G.neighborFinset s).filter (fun t => t ∈ S ∧ s(s, t) ∉ E₀))
        (G.neighborFinset s ∩ X_drop) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have htS : t ∈ S := (Finset.mem_filter.mp h1).2.1
      have htNS : t ∉ S := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.1
      exact htNS htS
    have hsub_s : ((G.neighborFinset s).filter (fun t => t ∈ S ∧ s(s, t) ∉ E₀)) ∪
        (G.neighborFinset s ∩ X_drop) ⊆
        (G.neighborFinset s).filter (fun t => t ∉ I₀ ∧ s(s, t) ∉ E₀) := by
      intro t ht
      rcases Finset.mem_union.mp ht with h1 | h2
      · have hf := Finset.mem_filter.mp h1
        refine Finset.mem_filter.mpr ⟨hf.1, fun htI => (hI₀ t htI).1 hf.2.1, hf.2.2⟩
      · have hi := Finset.mem_inter.mp h2
        have hfx := Finset.mem_filter.mp hi.2
        refine Finset.mem_filter.mpr ⟨hi.1, fun htI => ?_, fun hE => ?_⟩
        · have ht0 : G'.degree t = 0 := (hI₀ t htI).2.2
          omega
        · have := (Finset.mem_filter.mp (hE₀ hE)).2 t (Sym2.mem_mk_right s t)
          exact hfx.2.1 this
    have hcard : (((G.neighborFinset s).filter (fun t => t ∈ S ∧ s(s, t) ∉ E₀)).card +
        (G.neighborFinset s ∩ X_drop).card : ℕ) ≤
        ((G.neighborFinset s).filter (fun t => t ∉ I₀ ∧ s(s, t) ∉ E₀)).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub_s
    exact_mod_cast hcard
  -- Bound extra isolated vertices I_S \ I₀!
  have hI_extra : (∑ x ∈ I_S \ I₀, ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) ≤
      ((I_S \ I₀).card : ℚ) / 2 := by
    calc (∑ x ∈ I_S \ I₀, ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x))
        ≤ ∑ _x ∈ I_S \ I₀, (1 / 2 : ℚ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hsd := Finset.mem_sdiff.mp hx
          have hf := Finset.mem_filter.mp hsd.1
          exact hB_iso x hf.2.1 hf.2.2.1 hf.2.2.2 hsd.2
      _ = ((I_S \ I₀).card : ℚ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hI_card : (I_S.card : ℚ) / 2 = (I₀.card : ℚ) / 2 + ((I_S \ I₀).card : ℚ) / 2 := by
    have h := Finset.card_sdiff_add_card_eq_card hI₀_sub
    have hq : ((I_S \ I₀).card : ℚ) + (I₀.card : ℚ) = (I_S.card : ℚ) := by exact_mod_cast h
    linarith
  have hsum_drop : (∑ x ∈ X_drop, ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) +
      (∑ x ∈ X_drop, rhoCharge G S ∅ x) =
      ∑ x ∈ X_drop, ((∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) +
        rhoCharge G S ∅ x) := (Finset.sum_add_distrib).symm
  linarith

end Helpers

/-! ### Phase 3: Graphs with All Active Degrees in `{3, 4}` -/

section Phase3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper for Phase 3: in a `{3,4}`-graph, any matching `M₀` of size `k ≤ 3` isolating at least
one active vertex `w` satisfies `ΔH_f(M₀) ≥ k` (since `(25k - 9)/168 ≤ 66/168 < 1/2`). -/
lemma phase3_of_isolated (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge3 : ∀ v : V, 0 < G.degree v → 3 ≤ G.degree v)
    {M₀ : Finset (Sym2 V)} (hM₀ : IsEdgeMatching G M₀) (hk3 : M₀.card ≤ 3)
    {w : V} (hwS : w ∉ matchingVerts M₀) (hwpos : 0 < G.degree w)
    (hw0 : (deleteVerts G (matchingVerts M₀)).degree w = 0) :
    (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  set S := matchingVerts M₀
  set G' := deleteVerts G S
  have hpen_le : ∀ u v : V, G.Adj u v → penF (G.degree u) (G.degree v) ≤ 1 / 168 := by
    intro u v huv
    have hu3 := hge3 u (degree_pos_of_adj G huv)
    have hv3 := hge3 v (degree_pos_of_adj G huv.symm)
    have hu4 := hdeg u; have hv4 := hdeg v
    interval_cases (G.degree u) <;> interval_cases (G.degree v) <;> norm_num [penF, modW]
  -- Apply Master Budget Lemma with I₀ = {w}, E₀ = M₀, B _ = 4/168 = 1/42!
  -- Wait: for x ∈ X_drop: d(x) ∈ {3, 4}, d'(x) ∈ {1, 2, 3}.
  -- Check rhoCharge G S ∅ x / c_x + 1/168 ≤ 1/28? Let's check exact worst of rhoCharge / c_x for {3,4}!
  -- Wait: for {3,4}-graphs, EVERY edge of G has penF ≤ 1/168, so even WITHOUT edgeRho,
  -- totalPenalty G - totalPenalty G' ≤ (edges touching S ∪ N(S)) * (1/168) ≤ (25k - 9)/168 < 1/2!
  -- Even cleaner: for x ∈ X_drop (d(x) ∈ {3, 4}, ALL neighbors of x have degree ≥ 3!),
  -- EVERY surviving edge (x, y) of x has penF(d x, d y) ≤ 1/168, and penF(d' x, d' y) ≥ 0,
  -- so directly: P_f(G) - P_f(G') ≤ (|E_del| + ∑_{x ∈ X_drop} d'(x)) * (1/168)!
  -- Wait: can we bound using edgePenF G' e ≥ 0 DIRECTLY in 15 lines without even edgeRho?! YES!!
  have hP'_nonneg : 0 ≤ totalPenalty G' := by
    unfold totalPenalty edgePenF
    refine Finset.sum_nonneg fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G'.Adj u v := mem_edgeFinset.mp he
      exact penF_nonneg (degree_pos_of_adj G' huv) ((deleteVerts_degree_le G S u).trans (hdeg u))
        (degree_pos_of_adj G' huv.symm) ((deleteVerts_degree_le G S v).trans (hdeg v))
  -- Split totalPenalty G - totalPenalty G' ≤ ∑_{e ∈ E_aff} edgePenF G e where E_aff = edges touching S ∪ X_drop!
  set X_drop := Finset.univ.filter (fun x : V => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x)
  set E_aff := G.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ S ∨ x ∈ X_drop)
  have hdiff_le : totalPenalty G - totalPenalty G' ≤ ∑ e ∈ E_aff, edgePenF G e := by
    unfold totalPenalty
    have hsub_aff : E_aff ⊆ G.edgeFinset := Finset.filter_subset _ _
    have hG_eq : (∑ e ∈ G.edgeFinset, edgePenF G e) =
        (∑ e ∈ G.edgeFinset \ E_aff, edgePenF G e) + (∑ e ∈ E_aff, edgePenF G e) :=
      (Finset.sum_sdiff hsub_aff).symm
    have hrem_sub : G.edgeFinset \ E_aff ⊆ G'.edgeFinset := by
      intro e he
      have hsd := Finset.mem_sdiff.mp he
      rw [mem_deleteVerts_edgeFinset]
      refine ⟨hsd.1, fun x hx hxS => hsd.2 (Finset.mem_filter.mpr ⟨hsd.1, x, hx, Or.inl hxS⟩)⟩
    have hrem_eq : (∑ e ∈ G.edgeFinset \ E_aff, edgePenF G e) =
        ∑ e ∈ G.edgeFinset \ E_aff, edgePenF G' e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hsd := Finset.mem_sdiff.mp he
      have hnot : ∀ x ∈ e, x ∉ S ∧ x ∉ X_drop := fun x hx =>
        ⟨fun h => hsd.2 (Finset.mem_filter.mpr ⟨hsd.1, x, hx, Or.inl h⟩),
         fun h => hsd.2 (Finset.mem_filter.mpr ⟨hsd.1, x, hx, Or.inr h⟩)⟩
      have heG' : e ∈ G'.edgeFinset := hrem_sub he
      induction e using Sym2.ind with
      | _ u v =>
        have huv' : G'.Adj u v := mem_edgeFinset.mp heG'
        have hu := hnot u (Sym2.mem_mk_left u v)
        have hv := hnot v (Sym2.mem_mk_right u v)
        have hu_eq : G'.degree u = G.degree u := by
          have h1 : G'.degree u ≤ G.degree u := deleteVerts_degree_le G S u
          have h2 := degree_pos_of_adj G' huv'
          by_contra hne; exact hu.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1, h2, by omega⟩)
        have hv_eq : G'.degree v = G.degree v := by
          have h1 : G'.degree v ≤ G.degree v := deleteVerts_degree_le G S v
          have h2 := degree_pos_of_adj G' huv'.symm
          by_contra hne; exact hv.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, h2, by omega⟩)
        unfold edgePenF; simp [hu_eq, hv_eq]
    have hG'_ge : (∑ e ∈ G.edgeFinset \ E_aff, edgePenF G' e) ≤ ∑ e ∈ G'.edgeFinset, edgePenF G' e := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hrem_sub fun e he _ => ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G'.Adj u v := mem_edgeFinset.mp he
        exact penF_nonneg (degree_pos_of_adj G' huv) ((deleteVerts_degree_le G S u).trans (hdeg u))
          (degree_pos_of_adj G' huv.symm) ((deleteVerts_degree_le G S v).trans (hdeg v))
    linarith
  -- Bound E_aff.card ≤ 66!
  have hEaff_card : E_aff.card ≤ 66 := by
    have hsub_u : E_aff ⊆ (G.edgeFinset \ G'.edgeFinset) ∪
        G'.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ X_drop) := by
      intro e he
      have hf := Finset.mem_filter.mp he
      by_cases he' : e ∈ G'.edgeFinset
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he', ?_⟩)
        obtain ⟨x, hx, hxS | hxX⟩ := hf.2
        · exfalso; exact ((mem_deleteVerts_edgeFinset G S e).mp he').2 x hx hxS
        · exact ⟨x, hx, hxX⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hf.1, he'⟩)
    set E_in := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)
    set E_cut := (G.edgeFinset \ G'.edgeFinset).filter (fun e => ¬ ∀ x ∈ e, x ∈ S)
    have hM₀_sub : M₀ ⊆ E_in := by
      intro e he
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (hM₀.1 e he), fun x hx => ?_⟩
      exact mem_matchingVerts.mpr ⟨e, he, hx⟩
    have hdeg_S : (∑ s ∈ S, G.degree s) = 2 * E_in.card + E_cut.card := by
      have hq : (∑ s ∈ S, (G.degree s : ℚ)) = 2 * (E_in.card : ℚ) + (E_cut.card : ℚ) := by
        have h1 : (∑ e ∈ G.edgeFinset, e.lift ⟨fun u v => (if u ∈ S then (1 : ℚ) else 0) +
            (if v ∈ S then (1 : ℚ) else 0), fun _ _ => add_comm _ _⟩) =
            ∑ s ∈ S, (G.degree s : ℚ) := by
          rw [sum_edgeFinset_add G (fun u => if u ∈ S then (1 : ℚ) else 0)]
          simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext s; simp
        rw [← h1]
        have hpart : G.edgeFinset = E_in ∪ (E_cut ∪ G'.edgeFinset) := by
          ext e; simp only [Finset.mem_union, E_in, E_cut, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · intro he
            by_cases he' : e ∈ G'.edgeFinset
            · exact Or.inr (Or.inr he')
            · by_cases hall : ∀ x ∈ e, x ∈ S
              · exact Or.inl ⟨he, hall⟩
              · exact Or.inr (Or.inl ⟨⟨he, he'⟩, hall⟩)
          · rintro (⟨he, _⟩ | ⟨⟨he, _⟩, _⟩ | he')
            · exact he
            · exact he
            · exact deleteVerts_edgeFinset_subset G S he'
        have hd2 : Disjoint E_cut G'.edgeFinset := by
          rw [Finset.disjoint_left]; intro e h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 h2
        have hd1 : Disjoint E_in (E_cut ∪ G'.edgeFinset) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases Finset.mem_union.mp h2 with h | h
          · exact (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h1).2
          · induction e using Sym2.ind with
            | _ u v =>
              exact ((mem_deleteVerts_edgeFinset G S _).mp h).2 u (Sym2.mem_mk_left u v)
                ((Finset.mem_filter.mp h1).2 u (Sym2.mem_mk_left u v))
        rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
        have s1 : (∑ e ∈ E_in, e.lift ⟨fun u v => (if u ∈ S then (1 : ℚ) else 0) +
            (if v ∈ S then (1 : ℚ) else 0), fun _ _ => add_comm _ _⟩) = 2 * (E_in.card : ℚ) := by
          have ht : ∀ e ∈ E_in, e.lift ⟨fun u v => (if u ∈ S then (1 : ℚ) else 0) +
              (if v ∈ S then (1 : ℚ) else 0), fun _ _ => add_comm _ _⟩ = 2 := by
            intro e he; have hall := (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with
            | _ u v =>
              simp [hall u (Sym2.mem_mk_left u v), hall v (Sym2.mem_mk_right u v)]; norm_num
          rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have s2 : (∑ e ∈ E_cut, e.lift ⟨fun u v => (if u ∈ S then (1 : ℚ) else 0) +
            (if v ∈ S then (1 : ℚ) else 0), fun _ _ => add_comm _ _⟩) = (E_cut.card : ℚ) := by
          have ht : ∀ e ∈ E_cut, e.lift ⟨fun u v => (if u ∈ S then (1 : ℚ) else 0) +
              (if v ∈ S then (1 : ℚ) else 0), fun _ _ => add_comm _ _⟩ = 1 := by
            intro e he
            have hf := Finset.mem_filter.mp he
            have hsd := Finset.mem_sdiff.mp hf.1
            induction e using Sym2.ind with
            | _ u v =>
              simp only [Sym2.lift_mk]
              by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
              · exfalso; apply hf.2; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
              · simp [hu, hv]
              · simp [hu, hv]
              · exfalso; apply hsd.2; rw [mem_deleteVerts_edgeFinset]
                exact ⟨hsd.1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
          rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one]
        have s3 : (∑ e ∈ G'.edgeFinset, e.lift ⟨fun u v => (if u ∈ S then (1 : ℚ) else 0) +
            (if v ∈ S then (1 : ℚ) else 0), fun _ _ => add_comm _ _⟩) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hns := ((mem_deleteVerts_edgeFinset G S e).mp he).2
          induction e using Sym2.ind with
          | _ u v => simp [hns u (Sym2.mem_mk_left u v), hns v (Sym2.mem_mk_right u v)]
        rw [s1, s2, s3, add_zero]
      exact_mod_cast hq
    have hdeg_S_le : ∑ s ∈ S, G.degree s ≤ 8 * M₀.card := by
      calc ∑ s ∈ S, G.degree s ≤ ∑ _s ∈ S, 4 := Finset.sum_le_sum fun s _ => hdeg s
        _ = S.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 8 * M₀.card := by rw [card_matchingVerts G hM₀]; ring
    have hEin_ge : M₀.card ≤ E_in.card := Finset.card_le_card hM₀_sub
    have hdel_eq : (G.edgeFinset \ G'.edgeFinset).card = E_in.card + E_cut.card := by
      have heq_del : G.edgeFinset \ G'.edgeFinset = E_in ∪ E_cut := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_union, E_in, E_cut, Finset.mem_filter]
        constructor
        · intro ⟨heG, hnot⟩
          by_cases hall : ∀ x ∈ e, x ∈ S
          · exact Or.inl ⟨heG, hall⟩
          · exact Or.inr ⟨⟨heG, hnot⟩, hall⟩
        · rintro (⟨heG, hall⟩ | ⟨⟨heG, hnot⟩, _⟩)
          · refine ⟨heG, fun h => ?_⟩
            rw [mem_deleteVerts_edgeFinset] at h
            induction e using Sym2.ind with
            | _ u v => exact h.2 u (Sym2.mem_mk_left u v) (hall u (Sym2.mem_mk_left u v))
          · exact ⟨heG, hnot⟩
      have hd : Disjoint E_in E_cut := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [heq_del, Finset.card_union_of_disjoint hd]
    -- Count edges from w to S (at least 3, all in E_cut) and from X_drop to S (all in E_cut)!
    have hX_cut : 3 + ∑ x ∈ X_drop, (G.neighborFinset x ∩ S).card ≤ E_cut.card := by
      have hw3 : 3 ≤ G.degree w := hge3 w hwpos
      have hwS_eq : (G.neighborFinset w ∩ S).card = G.degree w := by
        have h := deleteVerts_degree_of_not_mem G S hwS
        have hle : (G.neighborFinset w ∩ S).card ≤ G.degree w := by
          rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.inter_subset_left
        omega
      have hw_not_X : w ∉ X_drop := fun h => by
        have hposw : 0 < G'.degree w := (Finset.mem_filter.mp h).2.2.1
        have hw0' : G'.degree w = 0 := hw0
        omega
      have hcut_card : (∑ x ∈ insert w X_drop, (G.neighborFinset x ∩ S).card) ≤ E_cut.card := by
        have hq : (∑ x ∈ insert w X_drop, ((G.neighborFinset x ∩ S).card : ℚ)) ≤ (E_cut.card : ℚ) := by
          have hsub_cut : E_cut ⊆ G.edgeFinset := (Finset.filter_subset _ _).trans Finset.sdiff_subset
          have h2 : (E_cut.card : ℚ) = ∑ x ∈ Finset.univ.filter (fun x => x ∉ S),
              ((G.neighborFinset x ∩ S).card : ℚ) := by
            have ha : (E_cut.card : ℚ) = ∑ e ∈ E_cut, e.lift ⟨fun u v =>
                (if u ∉ S ∧ v ∈ S then (1 : ℚ) else 0) + (if v ∉ S ∧ u ∈ S then (1 : ℚ) else 0),
                fun _ _ => add_comm _ _⟩ := by
              trans ∑ _e ∈ E_cut, (1 : ℚ)
              · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              · refine Finset.sum_congr rfl fun e he => ?_
                have hf := Finset.mem_filter.mp he; have hsd := Finset.mem_sdiff.mp hf.1
                induction e using Sym2.ind with
                | _ u v =>
                  simp only [Sym2.lift_mk]
                  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
                  · exfalso; apply hf.2; intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
                  · simp [hu, hv]
                  · simp [hu, hv]
                  · exfalso; apply hsd.2; rw [mem_deleteVerts_edgeFinset]
                    exact ⟨hsd.1, fun z hz => by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
            rw [ha, sum_edgeSet_symm_eq G E_cut hsub_cut]
            symm; rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ S
            · simp only [hx, not_true_eq_false, ↓reduceIte]
              symm; refine Finset.sum_eq_zero fun _ _ => by simp
            · simp only [hx, not_false_eq_true, ↓reduceIte]
              have hsub_s : (G.neighborFinset x).filter (fun v => s(x, v) ∈ E_cut) = G.neighborFinset x ∩ S := by
                ext v; simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset, E_cut,
                  Finset.mem_sdiff, mem_edgeFinset]
                constructor
                · rintro ⟨hxv, ⟨_, hnot⟩, _⟩; refine ⟨hxv, ?_⟩; by_contra hv; exact hnot ⟨hxv, hx, hv⟩
                · rintro ⟨hxv, hvS⟩
                  exact ⟨hxv, ⟨hxv, fun h => h.2.2 hvS⟩, fun hall => hx (hall x (Sym2.mem_mk_left x v))⟩
              rw [hsub_s]; symm
              trans ∑ _s ∈ G.neighborFinset x ∩ S, (1 : ℚ)
              · refine Finset.sum_congr rfl fun s hs => by simp [(Finset.mem_inter.mp hs).2]
              · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h2]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.1⟩
        exact_mod_cast hq
      rw [Finset.sum_insert hw_not_X, hwS_eq] at hcut_card
      omega
    -- Bound surviving edges touching X_drop: ≤ ∑_{x ∈ X_drop} G'.degree x ≤ 3 * ∑_{x ∈ X_drop} (N(x) ∩ S).card!
    have hX_surv : (G'.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ X_drop)).card ≤
        3 * ∑ x ∈ X_drop, (G.neighborFinset x ∩ S).card := by
      have h1 : (G'.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ X_drop)).card ≤
          ∑ x ∈ X_drop, G'.degree x := by
        have hq : ((G'.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ X_drop)).card : ℚ) ≤
            ∑ x ∈ X_drop, (G'.degree x : ℚ) := by
          set F := G'.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ X_drop)
          have ha : (F.card : ℚ) ≤ ∑ e ∈ F, e.lift ⟨fun u v =>
              (if u ∈ X_drop then (1 : ℚ) else 0) + (if v ∈ X_drop then (1 : ℚ) else 0),
              fun _ _ => add_comm _ _⟩ := by
            rw [← mul_one (F.card : ℚ), ← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun e he => ?_
            obtain ⟨x, hx, hxX⟩ := (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with
            | _ u v =>
              simp only [Sym2.lift_mk]
              rcases Sym2.mem_iff.mp hx with rfl | rfl
              · simp only [hxX, ↓reduceIte]; split_ifs <;> norm_num
              · simp only [hxX, ↓reduceIte]; split_ifs <;> norm_num
          have hb := sum_edgeSet_symm_eq G' F (Finset.filter_subset _ _)
            (fun u _ => if u ∈ X_drop then (1 : ℚ) else 0)
          rw [hb] at ha
          refine ha.trans ?_
          have hc : (∑ u : V, ∑ _v ∈ (G'.neighborFinset u).filter (fun v => s(u, v) ∈ F),
              if u ∈ X_drop then (1 : ℚ) else 0) ≤
              ∑ u : V, if u ∈ X_drop then (G'.degree u : ℚ) else 0 := by
            refine Finset.sum_le_sum fun u _ => ?_
            by_cases hu : u ∈ X_drop
            · simp only [hu, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [← card_neighborFinset_eq_degree]
              exact_mod_cast Finset.card_filter_le (G'.neighborFinset u) _
            · simp [hu]
          refine hc.trans (le_of_eq ?_)
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp
        exact_mod_cast hq
      have h2 : ∑ x ∈ X_drop, G'.degree x ≤ 3 * ∑ x ∈ X_drop, (G.neighborFinset x ∩ S).card := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx => ?_
        have hf := Finset.mem_filter.mp hx
        have hd : G'.degree x = G.degree x - (G.neighborFinset x ∩ S).card :=
          deleteVerts_degree_of_not_mem G S hf.2.1
        have h4 := hdeg x
        omega
      omega
    have htot := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
    omega
  -- Final arithmetic: P_f(G) - P_f(G') ≤ 66 / 168 < 1 / 2 ≤ |I_S| / 2!
  have hEaff_pen : ∑ e ∈ E_aff, edgePenF G e ≤ 66 / 168 := by
    calc ∑ e ∈ E_aff, edgePenF G e
        ≤ ∑ _e ∈ E_aff, (1 / 168 : ℚ) := by
          refine Finset.sum_le_sum fun e he => ?_
          have heG : e ∈ G.edgeFinset := Finset.filter_subset _ _ he
          induction e using Sym2.ind with
          | _ u v => exact hpen_le u v (mem_edgeFinset.mp heG)
      _ = (E_aff.card : ℚ) * (1 / 168 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 66 * (1 / 168 : ℚ) := by
          have : (E_aff.card : ℚ) ≤ 66 := by exact_mod_cast hEaff_card
          linarith
      _ = 66 / 168 := by ring
  have hI_ge1 : (1 : ℚ) / 2 ≤
      ((Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) / 2 := by
    have hmem : w ∈ Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS, hwpos, hw0⟩
    have hc : (1 : ℕ) ≤ (Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card :=
      Finset.card_pos.mpr ⟨w, hmem⟩
    have hq : (1 : ℚ) ≤ ((Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) := by
      exact_mod_cast hc
    linarith
  have heq := deltaModHarmonic_sub_card_eq G hM₀
  linarith

/-- Helper for regular components (e.g. `K₄`, `K_{3,3}`, `C₄`, or any `4`-regular graph):
if every edge touching `S = {u, v}` or its neighbors has zero penalty in `G`, then `ΔH_f(u, v) ≥ 1`. -/
lemma deltaModHarmonic_ge_one_of_zero_pen_local (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) {u v : V} (huv : G.Adj u v)
    (hzero : ∀ x ∈ ({u, v} : Finset V), ∀ y, G.Adj x y →
      penF (G.degree x) (G.degree y) = 0 ∧
        ∀ z, G.Adj y z → penF (G.degree y) (G.degree z) = 0) :
    (1 : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, v)})) := by
  have hM := isEdgeMatching_singleton G huv
  set S := matchingVerts ({s(u, v)} : Finset (Sym2 V))
  set G' := deleteVerts G S
  have hS : S = {u, v} := matchingVerts_singleton u v
  -- Every edge in G \ G' or surviving edge touching N(S) has penF G e = 0, and penF G' e ≥ 0!
  have hpen_le : totalPenalty G - totalPenalty G' ≤ 0 := by
    set X_drop := Finset.univ.filter (fun x : V => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x)
    set E_aff := G.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ S ∨ x ∈ X_drop)
    have hzero_aff : ∀ e ∈ E_aff, edgePenF G e = 0 := by
      intro e he
      have hf := Finset.mem_filter.mp he
      obtain ⟨x, hx, hxS | hxX⟩ := hf.2
      · induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := mem_edgeFinset.mp hf.1
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact (hzero x (hS ▸ hxS) b hab).1
          · unfold edgePenF; simp only [Sym2.lift_mk]; rw [penF_symm]
            exact (hzero x (hS ▸ hxS) a hab.symm).1
      · have hx_ns : x ∉ S := (Finset.mem_filter.mp hxX).2.1
        have hlt : G'.degree x < G.degree x := (Finset.mem_filter.mp hxX).2.2.2
        have hne : (G.neighborFinset x ∩ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have h : G'.degree x = G.degree x - (G.neighborFinset x ∩ S).card :=
            deleteVerts_degree_of_not_mem G S hx_ns
          rw [hemp, Finset.card_empty] at h; omega
        obtain ⟨s, hs⟩ := hne
        have hsx : G.Adj s x := ((G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1).symm
        have hsS : s ∈ ({u, v} : Finset V) := hS ▸ (Finset.mem_inter.mp hs).2
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := mem_edgeFinset.mp hf.1
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact (hzero s hsS x hsx).2 b hab
          · unfold edgePenF; simp only [Sym2.lift_mk]; rw [penF_symm]
            exact (hzero s hsS x hsx).2 a hab.symm
    unfold totalPenalty
    have hsub_aff : E_aff ⊆ G.edgeFinset := Finset.filter_subset _ _
    have hrem_sub : G.edgeFinset \ E_aff ⊆ G'.edgeFinset := by
      intro e he
      have hsd := Finset.mem_sdiff.mp he
      rw [mem_deleteVerts_edgeFinset]
      exact ⟨hsd.1, fun x hx hxS => hsd.2 (Finset.mem_filter.mpr ⟨hsd.1, x, hx, Or.inl hxS⟩)⟩
    have hrem_eq : (∑ e ∈ G.edgeFinset \ E_aff, edgePenF G e) =
        ∑ e ∈ G.edgeFinset \ E_aff, edgePenF G' e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have hsd := Finset.mem_sdiff.mp he
      have heG' : e ∈ G'.edgeFinset := hrem_sub he
      have hnot : ∀ x ∈ e, x ∉ S ∧ x ∉ X_drop := fun x hx =>
        ⟨fun h => hsd.2 (Finset.mem_filter.mpr ⟨hsd.1, x, hx, Or.inl h⟩),
         fun h => hsd.2 (Finset.mem_filter.mpr ⟨hsd.1, x, hx, Or.inr h⟩)⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hab' : G'.Adj a b := mem_edgeFinset.mp heG'
        have ha := hnot a (Sym2.mem_mk_left a b)
        have hb := hnot b (Sym2.mem_mk_right a b)
        have ha_eq : G'.degree a = G.degree a := by
          have h1 : G'.degree a ≤ G.degree a := deleteVerts_degree_le G S a
          have h2 := degree_pos_of_adj G' hab'
          by_contra hne; exact ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1, h2, by omega⟩)
        have hb_eq : G'.degree b = G.degree b := by
          have h1 : G'.degree b ≤ G.degree b := deleteVerts_degree_le G S b
          have h2 := degree_pos_of_adj G' hab'.symm
          by_contra hne; exact hb.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1, h2, by omega⟩)
        unfold edgePenF; simp [ha_eq, hb_eq]
    have hG'_ge : (∑ e ∈ G.edgeFinset \ E_aff, edgePenF G' e) ≤ ∑ e ∈ G'.edgeFinset, edgePenF G' e := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hrem_sub fun e he _ => ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G'.Adj a b := mem_edgeFinset.mp he
        exact penF_nonneg (degree_pos_of_adj G' hab) ((deleteVerts_degree_le G S a).trans (hdeg a))
          (degree_pos_of_adj G' hab.symm) ((deleteVerts_degree_le G S b).trans (hdeg b))
    have hsplit : (∑ e ∈ G.edgeFinset, edgePenF G e) =
        (∑ e ∈ G.edgeFinset \ E_aff, edgePenF G e) + (∑ e ∈ E_aff, edgePenF G e) :=
      (Finset.sum_sdiff hsub_aff).symm
    rw [hsplit, Finset.sum_eq_zero hzero_aff, add_zero, hrem_eq]
    linarith
  have heq := deltaModHarmonic_sub_card_eq G hM
  simp only [Finset.card_singleton, Nat.cast_one] at heq
  have hnn : (0 : ℚ) ≤ ((Finset.univ.filter (fun v : V =>
      v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) / 2 :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  linarith

/-- Phase 3 Subcase A: degree-3 vertex `u` with two adjacent neighbors `x, y` and third neighbor `z`. -/
lemma step_phase3_tri (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge3 : ∀ v : V, 0 < G.degree v → 3 ≤ G.degree v)
    {u x y z : V} (hu3 : G.degree u = 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hNu' : G.neighborFinset u = {x, y, z}) (hAxy : G.Adj x y) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (by rw [hNu']; simp)
  have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (by rw [hNu']; simp)
  have huz : G.Adj u z := (G.mem_neighborFinset u z).mp (by rw [hNu']; simp)
  by_cases hz_ext : ∃ zp : V, G.Adj z zp ∧ zp ≠ u ∧ zp ≠ x ∧ zp ≠ y
  · obtain ⟨zp, hzzp, hzu, hzx, hzy⟩ := hz_ext
    have hM := isEdgeMatching_pair G hAxy hzzp hxz hzx.symm hyz hzy.symm
    have hu_ns : u ∉ matchingVerts ({s(x, y), s(z, zp)} : Finset (Sym2 V)) := by
      rw [matchingVerts_pair]; simp [hux.ne, huy.ne, huz.ne, hzu.symm]
    refine ⟨{s(x, y), s(z, zp)}, hM, by simp, phase3_of_isolated G hdeg hge3 hM
      (by rw [card_pair_matching hxz hzx.symm]; omega) hu_ns (by omega) ?_⟩
    rw [deleteVerts_degree_of_not_mem _ _ hu_ns, hNu', matchingVerts_pair]
    have hsub : ({x, y, z} : Finset V) ∩ {x, y, z, zp} = {x, y, z} :=
      Finset.inter_eq_left.mpr (by simp)
    rw [hsub, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz, hu3]
  · push Not at hz_ext
    have hNz_sub : G.neighborFinset z ⊆ {u, x, y} := by
      intro t ht
      have hzt := (G.mem_neighborFinset z t).mp ht
      by_contra hnt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
      exact hnt.2.2 (hz_ext t hzt hnt.1 hnt.2.1)
    have hNz_eq : G.neighborFinset z = {u, x, y} := Finset.eq_of_subset_of_card_le hNz_sub (by
      have h3z := hge3 z (degree_pos_of_adj G huz.symm)
      rw [card_neighborFinset_eq_degree]
      have hc : ({u, x, y} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
      omega)
    have hAzx : G.Adj z x := (G.mem_neighborFinset z x).mp (by rw [hNz_eq]; simp)
    have hAzy : G.Adj z y := (G.mem_neighborFinset z y).mp (by rw [hNz_eq]; simp)
    by_cases hx_ext : ∃ xp : V, G.Adj x xp ∧ xp ≠ u ∧ xp ≠ y ∧ xp ≠ z
    · obtain ⟨xp, hxxp, hxu, hxy', hxz'⟩ := hx_ext
      have hM := isEdgeMatching_pair G hAzy hxxp hxz.symm hxz'.symm hxy.symm hxy'.symm
      have hu_ns : u ∉ matchingVerts ({s(z, y), s(x, xp)} : Finset (Sym2 V)) := by
        rw [matchingVerts_pair]; simp [hux.ne, huy.ne, huz.ne, hxu.symm]
      refine ⟨{s(z, y), s(x, xp)}, hM, by simp, phase3_of_isolated G hdeg hge3 hM
        (by rw [card_pair_matching hxz.symm hxz'.symm]; omega) hu_ns (by omega) ?_⟩
      rw [deleteVerts_degree_of_not_mem _ _ hu_ns, hNu', matchingVerts_pair]
      have hsub : ({x, y, z} : Finset V) ∩ {z, y, x, xp} = {x, y, z} :=
        Finset.inter_eq_left.mpr (by simp [Finset.insert_subset_iff])
      rw [hsub, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz, hu3]
    · by_cases hy_ext : ∃ yp : V, G.Adj y yp ∧ yp ≠ u ∧ yp ≠ x ∧ yp ≠ z
      · obtain ⟨yp, hyyp, hyu, hyx', hyz'⟩ := hy_ext
        have hM := isEdgeMatching_pair G hAzx hyyp hyz.symm hyz'.symm hxy hyx'.symm
        have hu_ns : u ∉ matchingVerts ({s(z, x), s(y, yp)} : Finset (Sym2 V)) := by
          rw [matchingVerts_pair]; simp [hux.ne, huy.ne, huz.ne, hyu.symm]
        refine ⟨{s(z, x), s(y, yp)}, hM, by simp, phase3_of_isolated G hdeg hge3 hM
          (by rw [card_pair_matching hyz.symm hyz'.symm]; omega) hu_ns (by omega) ?_⟩
        rw [deleteVerts_degree_of_not_mem _ _ hu_ns, hNu', matchingVerts_pair]
        have hsub : ({x, y, z} : Finset V) ∩ {z, x, y, yp} = {x, y, z} :=
          Finset.inter_eq_left.mpr (by simp [Finset.insert_subset_iff])
        rw [hsub, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz, hu3]
      · push Not at hx_ext hy_ext
        have hNx_sub : G.neighborFinset x ⊆ {u, y, z} := by
          intro t ht; have hxt := (G.mem_neighborFinset x t).mp ht
          by_contra hnt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
          exact hnt.2.2 (hx_ext t hxt hnt.1 hnt.2.1)
        have hNy_sub : G.neighborFinset y ⊆ {u, x, z} := by
          intro t ht; have hyt := (G.mem_neighborFinset y t).mp ht
          by_contra hnt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
          exact hnt.2.2 (hy_ext t hyt hnt.1 hnt.2.1)
        have hd3 : ∀ t ∈ ({u, x, y, z} : Finset V), G.degree t = 3 ∧ G.neighborFinset t ⊆ {u, x, y, z} := by
          intro t ht
          have hle3 : ∀ A : Finset V, A.card ≤ 3 → G.neighborFinset t ⊆ A → G.degree t = 3 := by
            intro A hA hsub
            have hpos : 0 < G.degree t := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl | rfl
              · omega
              · exact degree_pos_of_adj G hux.symm
              · exact degree_pos_of_adj G huy.symm
              · exact degree_pos_of_adj G huz.symm
            have h3t := hge3 t hpos
            have hlt3 : G.degree t ≤ 3 := by
              rw [← card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans hA
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact ⟨hu3, by rw [hNu']; simp⟩
          · exact ⟨hle3 {u, y, z} (by have := Finset.card_insert_le u {y, z}; have := Finset.card_insert_le y {z}; simp at *; omega) hNx_sub,
              hNx_sub.trans (by simp)⟩
          · exact ⟨hle3 {u, x, z} (by have := Finset.card_insert_le u {x, z}; have := Finset.card_insert_le x {z}; simp at *; omega) hNy_sub,
              hNy_sub.trans (by simp)⟩
          · exact ⟨hle3 {u, x, y} (by have := Finset.card_insert_le u {x, y}; have := Finset.card_insert_le x {y}; simp at *; omega) hNz_sub,
              hNz_sub.trans (by simp)⟩
        refine ⟨{s(u, x)}, isEdgeMatching_singleton G hux, by simp, ?_⟩
        rw [Finset.card_singleton, Nat.cast_one]
        refine deltaModHarmonic_ge_one_of_zero_pen_local G hdeg hux fun s hs t hst => ?_
        have hs4 : s ∈ ({u, x, y, z} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
          rcases hs with rfl | rfl <;> simp
        have ht4 : t ∈ ({u, x, y, z} : Finset V) := (hd3 s hs4).2 ((G.mem_neighborFinset s t).mpr hst)
        refine ⟨by rw [(hd3 s hs4).1, (hd3 t ht4).1]; norm_num [penF, modW], fun r htr => ?_⟩
        have hr4 : r ∈ ({u, x, y, z} : Finset V) := (hd3 t ht4).2 ((G.mem_neighborFinset t r).mpr htr)
        rw [(hd3 t ht4).1, (hd3 r hr4).1]; norm_num [penF, modW]

/-- Phase 3 Subcase B: degree-3 vertex `u` whose three neighbors `a, b, c` form an independent set. -/
lemma step_phase3_indep (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge3 : ∀ v : V, 0 < G.degree v → 3 ≤ G.degree v)
    {u a b c : V} (hu3 : G.degree u = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hNu : G.neighborFinset u = {a, b, c})
    (hAab : ¬ G.Adj a b) (hAac : ¬ G.Adj a c) (hAbc : ¬ G.Adj b c) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (by rw [hNu]; simp)
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp (by rw [hNu]; simp)
  have huc : G.Adj u c := (G.mem_neighborFinset u c).mp (by rw [hNu]; simp)
  set A := (G.neighborFinset a).erase u
  set B := (G.neighborFinset b).erase u
  set C := (G.neighborFinset c).erase u
  have hA2 : 2 ≤ A.card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a u).mpr hua.symm),
        card_neighborFinset_eq_degree]
    have := hge3 a (degree_pos_of_adj G hua.symm); omega
  have hB2 : 2 ≤ B.card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset b u).mpr hub.symm),
        card_neighborFinset_eq_degree]
    have := hge3 b (degree_pos_of_adj G hub.symm); omega
  have hC2 : 2 ≤ C.card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset c u).mpr huc.symm),
        card_neighborFinset_eq_degree]
    have := hge3 c (degree_pos_of_adj G huc.symm); omega
  rcases exists_triple_distinct_or_eq_pair hA2 hB2 hC2 with
    ⟨ap, hap, bp, hbp, cp, hcp, habp, hacp, hbcp⟩ | ⟨x, y, hxy, hAeq, hBeq, hCeq⟩
  · have haap : G.Adj a ap := (G.mem_neighborFinset a ap).mp (Finset.mem_erase.mp hap).2
    have hbbp : G.Adj b bp := (G.mem_neighborFinset b bp).mp (Finset.mem_erase.mp hbp).2
    have hccp : G.Adj c cp := (G.mem_neighborFinset c cp).mp (Finset.mem_erase.mp hcp).2
    have hap_ne : ap ≠ u ∧ ap ≠ a ∧ ap ≠ b ∧ ap ≠ c :=
      ⟨(Finset.mem_erase.mp hap).1, haap.ne.symm, fun h => hAab (h ▸ haap), fun h => hAac (h ▸ haap)⟩
    have hbp_ne : bp ≠ u ∧ bp ≠ a ∧ bp ≠ b ∧ bp ≠ c :=
      ⟨(Finset.mem_erase.mp hbp).1, fun h => hAab (h ▸ hbbp).symm, hbbp.ne.symm, fun h => hAbc (h ▸ hbbp)⟩
    have hcp_ne : cp ≠ u ∧ cp ≠ a ∧ cp ≠ b ∧ cp ≠ c :=
      ⟨(Finset.mem_erase.mp hcp).1, fun h => hAac (h ▸ hccp).symm, fun h => hAbc (h ▸ hccp).symm, hccp.ne.symm⟩
    have hM := isEdgeMatching_triple G haap hbbp hccp
      ⟨hab, hbp_ne.2.1.symm, hap_ne.2.2.1, habp⟩
      ⟨hac, hcp_ne.2.1.symm, hap_ne.2.2.2, hacp⟩
      ⟨hbc, hcp_ne.2.2.1.symm, hbp_ne.2.2.2, hbcp⟩
    have hu_ns : u ∉ matchingVerts ({s(a, ap), s(b, bp), s(c, cp)} : Finset (Sym2 V)) := by
      rw [matchingVerts_triple]
      simp [hua.ne, hub.ne, huc.ne, hap_ne.1.symm, hbp_ne.1.symm, hcp_ne.1.symm]
    refine ⟨{s(a, ap), s(b, bp), s(c, cp)}, hM, by simp, phase3_of_isolated G hdeg hge3 hM
      (by rw [card_triple_matching ⟨hab, hbp_ne.2.1.symm⟩ ⟨hac, hcp_ne.2.1.symm⟩ ⟨hbc, hcp_ne.2.2.1.symm⟩])
      hu_ns (by omega) ?_⟩
    rw [deleteVerts_degree_of_not_mem _ _ hu_ns, hNu, matchingVerts_triple]
    have hsub : ({a, b, c} : Finset V) ∩ {a, ap, b, bp, c, cp} = {a, b, c} :=
      Finset.inter_eq_left.mpr (by simp [Finset.insert_subset_iff])
    rw [hsub, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc, hu3]
  · have hxA : x ∈ A := by rw [hAeq]; simp
    have hyA : y ∈ A := by rw [hAeq]; simp
    have hxB : x ∈ B := by rw [hBeq]; simp
    have hyB : y ∈ B := by rw [hBeq]; simp
    have hxC : x ∈ C := by rw [hCeq]; simp
    have hyC : y ∈ C := by rw [hCeq]; simp
    have hax : G.Adj a x := (G.mem_neighborFinset a x).mp (Finset.mem_erase.mp hxA).2
    have hay : G.Adj a y := (G.mem_neighborFinset a y).mp (Finset.mem_erase.mp hyA).2
    have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp (Finset.mem_erase.mp hxB).2
    have hby : G.Adj b y := (G.mem_neighborFinset b y).mp (Finset.mem_erase.mp hyB).2
    have hcx : G.Adj c x := (G.mem_neighborFinset c x).mp (Finset.mem_erase.mp hxC).2
    have hcy : G.Adj c y := (G.mem_neighborFinset c y).mp (Finset.mem_erase.mp hyC).2
    have hx_ne : x ≠ u ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c :=
      ⟨(Finset.mem_erase.mp hxA).1, hax.ne.symm, hbx.ne.symm, hcx.ne.symm⟩
    have hy_ne : y ≠ u ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c :=
      ⟨(Finset.mem_erase.mp hyA).1, hay.ne.symm, hby.ne.symm, hcy.ne.symm⟩
    have hNc : G.neighborFinset c = {u, x, y} := by
      rw [← Finset.insert_erase ((G.mem_neighborFinset c u).mpr huc.symm)]; exact congrArg (insert u) hCeq
    have hc3 : G.degree c = 3 := by
      rw [← card_neighborFinset_eq_degree, hNc,
          Finset.card_insert_of_notMem (by simp [hx_ne.1.symm, hy_ne.1.symm]), Finset.card_pair hxy]
    by_cases hAxy : G.Adj x y
    · have hM := isEdgeMatching_pair G hua hAxy hx_ne.1.symm hy_ne.1.symm hx_ne.2.1.symm hy_ne.2.1.symm
      have hc_ns : c ∉ matchingVerts ({s(u, a), s(x, y)} : Finset (Sym2 V)) := by
        rw [matchingVerts_pair]; simp [huc.ne.symm, hac.symm, hx_ne.2.2.2.symm, hy_ne.2.2.2.symm]
      refine ⟨{s(u, a), s(x, y)}, hM, by simp, phase3_of_isolated G hdeg hge3 hM
        (by rw [card_pair_matching hx_ne.1.symm hy_ne.1.symm]; omega) hc_ns (by omega) ?_⟩
      rw [deleteVerts_degree_of_not_mem _ _ hc_ns, hNc, matchingVerts_pair]
      have hsub : ({u, x, y} : Finset V) ∩ {u, a, x, y} = {u, x, y} :=
        Finset.inter_eq_left.mpr (by simp)
      rw [hsub, Finset.card_insert_of_notMem (by simp [hx_ne.1.symm, hy_ne.1.symm]),
          Finset.card_pair hxy, hc3]
    · have hx_nu : ¬ G.Adj x u := fun h => by
        have := (G.mem_neighborFinset u x).mpr h.symm
        rw [hNu] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp_all
      have hy_nu : ¬ G.Adj y u := fun h => by
        have := (G.mem_neighborFinset u y).mpr h.symm
        rw [hNu] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp_all
      by_cases hx4 : ∃ xp : V, G.Adj x xp ∧ xp ≠ a ∧ xp ≠ b ∧ xp ≠ c
      · obtain ⟨xp, hxxp, hxpa, hxpb, hxpc⟩ := hx4
        have hxpu : xp ≠ u := fun h => hx_nu (h ▸ hxxp)
        have hxpy : xp ≠ y := fun h => hAxy (h ▸ hxxp)
        have hM := isEdgeMatching_triple G hua hxxp hby.symm
          ⟨hx_ne.1.symm, hxpu.symm, hx_ne.2.1.symm, hxpa.symm⟩
          ⟨hy_ne.1.symm, hub.ne, hy_ne.2.1.symm, hab⟩
          ⟨hxy, hx_ne.2.2.1, hxpy, hxpb⟩
        have hc_ns : c ∉ matchingVerts ({s(u, a), s(x, xp), s(y, b)} : Finset (Sym2 V)) := by
          rw [matchingVerts_triple]
          simp [huc.ne.symm, hac.symm, hx_ne.2.2.2.symm, hxpc.symm, hy_ne.2.2.2.symm, hbc.symm]
        refine ⟨{s(u, a), s(x, xp), s(y, b)}, hM, by simp, phase3_of_isolated G hdeg hge3 hM
          (by rw [card_triple_matching ⟨hx_ne.1.symm, hxpu.symm⟩ ⟨hy_ne.1.symm, hub.ne⟩ ⟨hxy, hx_ne.2.2.1⟩])
          hc_ns (by omega) ?_⟩
        rw [deleteVerts_degree_of_not_mem _ _ hc_ns, hNc, matchingVerts_triple]
        have hsub : ({u, x, y} : Finset V) ∩ {u, a, x, xp, y, b} = {u, x, y} :=
          Finset.inter_eq_left.mpr (by simp [Finset.insert_subset_iff])
        rw [hsub, Finset.card_insert_of_notMem (by simp [hx_ne.1.symm, hy_ne.1.symm]),
            Finset.card_pair hxy, hc3]
      · by_cases hy4 : ∃ yp : V, G.Adj y yp ∧ yp ≠ a ∧ yp ≠ b ∧ yp ≠ c
        · obtain ⟨yp, hyyp, hypa, hypb, hypc⟩ := hy4
          have hypu : yp ≠ u := fun h => hy_nu (h ▸ hyyp)
          have hypx : yp ≠ x := fun h => hAxy (h ▸ hyyp).symm
          have hM := isEdgeMatching_triple G hua hyyp hbx.symm
            ⟨hy_ne.1.symm, hypu.symm, hy_ne.2.1.symm, hypa.symm⟩
            ⟨hx_ne.1.symm, hub.ne, hx_ne.2.1.symm, hab⟩
            ⟨hxy.symm, hy_ne.2.2.1, hypx, hypb⟩
          have hc_ns : c ∉ matchingVerts ({s(u, a), s(y, yp), s(x, b)} : Finset (Sym2 V)) := by
            rw [matchingVerts_triple]
            simp [huc.ne.symm, hac.symm, hy_ne.2.2.2.symm, hypc.symm, hx_ne.2.2.2.symm, hbc.symm]
          refine ⟨{s(u, a), s(y, yp), s(x, b)}, hM, by simp, phase3_of_isolated G hdeg hge3 hM
            (by rw [card_triple_matching ⟨hy_ne.1.symm, hypu.symm⟩ ⟨hx_ne.1.symm, hub.ne⟩ ⟨hxy.symm, hy_ne.2.2.1⟩])
            hc_ns (by omega) ?_⟩
          rw [deleteVerts_degree_of_not_mem _ _ hc_ns, hNc, matchingVerts_triple]
          have hsub : ({u, x, y} : Finset V) ∩ {u, a, y, yp, x, b} = {u, x, y} :=
            Finset.inter_eq_left.mpr (by simp [Finset.insert_subset_iff])
          rw [hsub, Finset.card_insert_of_notMem (by simp [hx_ne.1.symm, hy_ne.1.symm]),
              Finset.card_pair hxy, hc3]
        · push Not at hx4 hy4
          have hNx : G.neighborFinset x ⊆ {a, b, c} := by
            intro t ht; have hxt := (G.mem_neighborFinset x t).mp ht
            by_contra hnt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
            exact hnt.2.2 (hx4 t hxt hnt.1 hnt.2.1)
          have hNy : G.neighborFinset y ⊆ {a, b, c} := by
            intro t ht; have hyt := (G.mem_neighborFinset y t).mp ht
            by_contra hnt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
            exact hnt.2.2 (hy4 t hyt hnt.1 hnt.2.1)
          have hNa : G.neighborFinset a = {u, x, y} := by
            rw [← Finset.insert_erase ((G.mem_neighborFinset a u).mpr hua.symm)]; exact congrArg (insert u) hAeq
          have hNb : G.neighborFinset b = {u, x, y} := by
            rw [← Finset.insert_erase ((G.mem_neighborFinset b u).mpr hub.symm)]; exact congrArg (insert u) hBeq
          have hd3 : ∀ t ∈ ({u, x, y, a, b, c} : Finset V),
              G.degree t = 3 ∧ G.neighborFinset t ⊆ {u, x, y, a, b, c} := by
            intro t ht
            have hcard3 : ∀ s : Finset V, s.card ≤ 3 → G.neighborFinset t ⊆ s → 0 < G.degree t → G.degree t = 3 := by
              intro s hs hsub hpos
              have h3t := hge3 t hpos
              have hlt3 : G.degree t ≤ 3 := by rw [← card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans hs
              omega
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨hu3, by rw [hNu]; simp [Finset.insert_subset_iff]⟩
            · exact ⟨hcard3 {a, b, c} (by have := Finset.card_insert_le a {b, c}; have := Finset.card_insert_le b {c}; simp at *; omega) hNx (degree_pos_of_adj G hax.symm),
                hNx.trans (by simp [Finset.insert_subset_iff])⟩
            · exact ⟨hcard3 {a, b, c} (by have := Finset.card_insert_le a {b, c}; have := Finset.card_insert_le b {c}; simp at *; omega) hNy (degree_pos_of_adj G hay.symm),
                hNy.trans (by simp [Finset.insert_subset_iff])⟩
            · exact ⟨by rw [← card_neighborFinset_eq_degree, hNa, Finset.card_insert_of_notMem (by simp [hx_ne.1.symm, hy_ne.1.symm]), Finset.card_pair hxy],
                by rw [hNa]; simp⟩
            · exact ⟨by rw [← card_neighborFinset_eq_degree, hNb, Finset.card_insert_of_notMem (by simp [hx_ne.1.symm, hy_ne.1.symm]), Finset.card_pair hxy],
                by rw [hNb]; simp⟩
            · exact ⟨hc3, by rw [hNc]; simp⟩
          refine ⟨{s(u, a)}, isEdgeMatching_singleton G hua, by simp, ?_⟩
          rw [Finset.card_singleton, Nat.cast_one]
          refine deltaModHarmonic_ge_one_of_zero_pen_local G hdeg hua fun s hs t hst => ?_
          have hs6 : s ∈ ({u, x, y, a, b, c} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
            rcases hs with rfl | rfl <;> simp
          have ht6 : t ∈ ({u, x, y, a, b, c} : Finset V) := (hd3 s hs6).2 ((G.mem_neighborFinset s t).mpr hst)
          refine ⟨by rw [(hd3 s hs6).1, (hd3 t ht6).1]; norm_num [penF, modW], fun r htr => ?_⟩
          have hr6 : r ∈ ({u, x, y, a, b, c} : Finset V) := (hd3 t ht6).2 ((G.mem_neighborFinset t r).mpr htr)
          rw [(hd3 t ht6).1, (hd3 r hr6).1]; norm_num [penF, modW]

/-- Complete Phase 3: Every nonempty graph whose active vertices all have degree in `{3, 4}`
admits a nonempty matching `M₀` with `ΔH_f(M₀) ≥ |M₀|`. -/
lemma step_phase3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) (hE : G.edgeFinset.Nonempty)
    (hge3 : ∀ v : V, 0 < G.degree v → 3 ≤ G.degree v) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  by_cases h3 : ∃ u : V, G.degree u = 3
  · obtain ⟨u, hu3⟩ := h3
    have hcard : (G.neighborFinset u).card = 3 := by rw [card_neighborFinset_eq_degree, hu3]
    obtain ⟨a, b, c, hab, hac, hbc, hNu⟩ := exists_triple_of_card_three hcard
    by_cases hAab : G.Adj a b
    · exact step_phase3_tri G hdeg hge3 hu3 hab hac hbc hNu hAab
    · by_cases hAac : G.Adj a c
      · exact step_phase3_tri G hdeg hge3 hu3 hac hab hbc.symm (by rw [hNu]; ext t; simp; tauto) hAac
      · by_cases hAbc : G.Adj b c
        · exact step_phase3_tri G hdeg hge3 hu3 hbc hab.symm hac.symm (by rw [hNu]; ext t; simp; tauto) hAbc
        · exact step_phase3_indep G hdeg hge3 hu3 hab hac hbc hNu hAab hAac hAbc
  · push Not at h3
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := mem_edgeFinset.mp he
      have hd4 : ∀ w : V, 0 < G.degree w → G.degree w = 4 := fun w hw => by
        have := hge3 w hw; have := hdeg w; have := h3 w; omega
      refine ⟨{s(u, v)}, isEdgeMatching_singleton G huv, by simp, ?_⟩
      rw [Finset.card_singleton, Nat.cast_one]
      refine deltaModHarmonic_ge_one_of_zero_pen_local G hdeg huv fun s _ t hst => ?_
      refine ⟨by rw [hd4 s (degree_pos_of_adj G hst), hd4 t (degree_pos_of_adj G hst.symm)]; norm_num [penF, modW],
        fun r htr => by rw [hd4 t (degree_pos_of_adj G htr), hd4 r (degree_pos_of_adj G htr.symm)]; norm_num [penF, modW]⟩

end Phase3

/-! ### Phase 2: Graphs with All Active Degrees in `{2, 3, 4}` and a Degree-2 Vertex -/

section Phase2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of degree-2 neighbors of `u` in `G`. -/
def deg2Count (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  ((G.neighborFinset u).filter (fun v => G.degree v = 2)).card

/-- Exact deleted-edge and degree-drop decomposition when deleting `S = {u, w}` where `w` has
degree `2` (`N(w) = {u, z}`) and `¬ G.Adj u z` (shared by Phase 2 and Phase 1). -/
lemma deleteVerts_deg2_edge_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w z : V} (huw : G.Adj u w) (hNw : G.neighborFinset w = {u, z})
    (huz_ne : u ≠ z) (hnot_uz : ¬ G.Adj u z) :
    let S := matchingVerts ({s(u, w)} : Finset (Sym2 V))
    let G' := deleteVerts G S
    (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgePenF G e) =
        penF (G.degree w) (G.degree z) + ∑ v ∈ G.neighborFinset u, penF (G.degree u) (G.degree v) ∧
    (∀ v ∈ (G.neighborFinset u).erase w, v ∉ S ∧ G'.degree v = G.degree v - 1) ∧
    (z ∉ S ∧ G'.degree z = G.degree z - 1) ∧
    (∀ x : V, x ∉ S → x ∉ (G.neighborFinset u).erase w → x ≠ z → G'.degree x = G.degree x) ∧
    Finset.univ.filter (fun x => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x) ⊆
      insert z ((G.neighborFinset u).erase w) := by
  intro S G'
  have hS : S = {u, w} := matchingVerts_singleton u w
  have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (by rw [hNw]; simp)
  have hdel_eq : G.edgeFinset \ G'.edgeFinset =
      insert s(w, z) ((G.neighborFinset u).image (fun v => s(u, v))) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      dsimp only [G']
      rw [Finset.mem_sdiff, mem_deleteVerts_edgeFinset]
      simp only [not_and, not_forall, not_not,
        Finset.mem_insert, Finset.mem_image, mem_neighborFinset, mem_edgeFinset]
      constructor
      · rintro ⟨hab, hhit⟩
        obtain ⟨x, hx, hxS⟩ := hhit hab
        rw [hS] at hxS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · rcases hxS with hxu | hxw
          · rw [hxu] at hab ⊢; right; exact ⟨b, hab, rfl⟩
          · rw [hxw] at hab ⊢
            have hbNw : b ∈ G.neighborFinset w := (G.mem_neighborFinset w b).mpr hab
            rw [hNw] at hbNw; simp only [Finset.mem_insert, Finset.mem_singleton] at hbNw
            rcases hbNw with hbu | hbz
            · rw [hbu] at hab ⊢; right; exact ⟨w, hab.symm, Sym2.eq_swap⟩
            · rw [hbz]; left; rfl
        · rcases hxS with hxu | hxw
          · rw [hxu] at hab ⊢; right; exact ⟨a, hab.symm, Sym2.eq_swap⟩
          · rw [hxw] at hab ⊢
            have haNw : a ∈ G.neighborFinset w := (G.mem_neighborFinset w a).mpr hab.symm
            rw [hNw] at haNw; simp only [Finset.mem_insert, Finset.mem_singleton] at haNw
            rcases haNw with hau | haz
            · rw [hau] at hab ⊢; right; exact ⟨w, hab, rfl⟩
            · rw [haz]; left; exact Sym2.eq_swap
      · rintro (heq | ⟨v, huv, heq⟩)
        · rw [heq]; refine ⟨hwz, fun _ => ⟨w, Sym2.mem_mk_left w z, by rw [hS]; simp⟩⟩
        · rw [← heq]; refine ⟨huv, fun _ => ⟨u, Sym2.mem_mk_left u v, by rw [hS]; simp⟩⟩
  have hnot_mem : s(w, z) ∉ (G.neighborFinset u).image (fun v => s(u, v)) := by
    simp only [Finset.mem_image, mem_neighborFinset, not_exists, not_and]
    intro v _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huw.ne h1
    · exact huz_ne h1
  have hinj : Set.InjOn (fun v : V => s(u, v)) (G.neighborFinset u : Set V) := by
    intro v₁ _ v₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  have hsum : (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgePenF G e) =
      penF (G.degree w) (G.degree z) + ∑ v ∈ G.neighborFinset u, penF (G.degree u) (G.degree v) := by
    rw [hdel_eq, Finset.sum_insert hnot_mem, Finset.sum_image hinj]
    rfl
  have hv_deg : ∀ v ∈ (G.neighborFinset u).erase w, v ∉ S ∧ G'.degree v = G.degree v - 1 := by
    intro v hv
    have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_erase.mp hv).2
    have hvS : v ∉ S := by rw [hS]; simp [huv.ne.symm, hvw]
    refine ⟨hvS, ?_⟩
    rw [deleteVerts_degree_of_not_mem G S hvS]
    have hinter : G.neighborFinset v ∩ S = {u} := by
      ext t; rw [hS]
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvt, htu | htw⟩
        · exact htu
        · exfalso
          rw [htw] at hvt
          have hvNw : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvt.symm
          rw [hNw] at hvNw; simp only [Finset.mem_insert, Finset.mem_singleton] at hvNw
          rcases hvNw with rfl | rfl
          · exact huv.ne rfl
          · exact hnot_uz huv
      · rintro rfl; exact ⟨huv.symm, Or.inl rfl⟩
    rw [hinter, Finset.card_singleton]
  have hzS : z ∉ S := by rw [hS]; simp [huz_ne.symm, hwz.ne.symm]
  have hz_deg : G'.degree z = G.degree z - 1 := by
    rw [deleteVerts_degree_of_not_mem G S hzS]
    have hinter : G.neighborFinset z ∩ S = {w} := by
      ext t; rw [hS]
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzt, htu | htw⟩
        · rw [htu] at hzt; exact absurd hzt.symm hnot_uz
        · exact htw
      · rintro rfl; exact ⟨hwz.symm, Or.inr rfl⟩
    rw [hinter, Finset.card_singleton]
  have hother : ∀ x : V, x ∉ S → x ∉ (G.neighborFinset u).erase w → x ≠ z → G'.degree x = G.degree x := by
    intro x hxS hxNu hxz
    rw [deleteVerts_degree_of_not_mem G S hxS]
    have hinter : G.neighborFinset x ∩ S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      have hxt : G.Adj x t := (G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht).1
      have htS := (Finset.mem_inter.mp ht).2
      rw [hS] at htS; simp only [Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with htu | htw
      · rw [htu] at hxt
        exact hxNu (Finset.mem_erase.mpr ⟨fun h => hxS (by rw [hS, h]; simp), (G.mem_neighborFinset u x).mpr hxt.symm⟩)
      · rw [htw] at hxt
        have hxNw : x ∈ G.neighborFinset w := (G.mem_neighborFinset w x).mpr hxt.symm
        rw [hNw] at hxNw; simp only [Finset.mem_insert, Finset.mem_singleton] at hxNw
        rcases hxNw with rfl | rfl
        · exact hxS (by rw [hS]; simp)
        · exact hxz rfl
    rw [hinter, Finset.card_empty, Nat.sub_zero]
  refine ⟨hsum, hv_deg, ⟨hzS, hz_deg⟩, hother, ?_⟩
  intro x hx
  have hf := Finset.mem_filter.mp hx
  by_contra hnot
  simp only [Finset.mem_insert, not_or] at hnot
  have heq := hother x hf.2.1 hnot.2 hnot.1
  omega

/-- Integer-scaled `840 * noleafRhoBound` for a no-leaf vertex dropping `d → d'` with degree-2 caps `k3, k4`. -/
def noleafRhoBound840 (d d' k3 k4 : ℕ) : ℤ :=
  match d, d' with
  | 3, 2 => 21 * ((min 2 k3 : ℕ) : ℤ)
  | 3, 1 => 21
  | 4, 3 => 14 * ((min 3 k4 : ℕ) : ℤ) + 5 * ((3 - min 3 k4 : ℕ) : ℤ)
  | 4, 2 => 70
  | 4, 1 => 35
  | _, _ => 0

def noleafRhoBound (d d' k3 k4 : ℕ) : ℚ := (noleafRhoBound840 d d' k3 k4 : ℚ) / 840

/-- Every vertex's `rhoCharge` is nonnegative in any subquartic graph (even with leaves). -/
lemma rhoCharge_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (S : Finset V) (E_ex : Finset (Sym2 V)) (x : V) :
    0 ≤ rhoCharge G S E_ex x := by
  unfold rhoCharge
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact le_rfl
  · have hle : (deleteVerts G S).degree x ≤ G.degree x := deleteVerts_degree_le G S x
    have hx4 : G.degree x ≤ 4 := hdeg x
    have hdec : ∀ a a' : Fin 5, a'.1 ≤ a.1 → penF840 a'.1 1 ≤ penF840 a.1 1 := by decide
    have hi := hdec ⟨G.degree x, by omega⟩ ⟨(deleteVerts G S).degree x, by omega⟩ hle
    have hp1 : ∀ d : ℕ, d ≤ 4 → penF d 1 = (penF840 d 1 : ℚ) / 840 := fun d hd => by
      interval_cases d <;> norm_num [penF, modW, penF840, modW840]
    rw [hp1 _ hx4, hp1 _ (by omega)]
    have hq : (penF840 ((deleteVerts G S).degree x) 1 : ℚ) ≤ (penF840 (G.degree x) 1 : ℚ) := by exact_mod_cast hi
    linarith
  · exact edgeRho_nonneg _ _ _

lemma rhoCharge_noleaf_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    {k3 k4 : ℕ}
    (hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ k3)
    (hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ k4)
    (S : Finset V) (E_ex : Finset (Sym2 V)) {x : V}
    (hpos : 0 < (deleteVerts G S).degree x) (hlt : (deleteVerts G S).degree x < G.degree x) :
    rhoCharge G S E_ex x ≤ noleafRhoBound (G.degree x) ((deleteVerts G S).degree x) k3 k4 := by
  set G' := deleteVerts G S
  change rhoCharge G S E_ex x ≤ noleafRhoBound (G.degree x) (G'.degree x) k3 k4
  have hpos' : 0 < G'.degree x := hpos
  have hlt' : G'.degree x < G.degree x := hlt
  have hne : G'.degree x ≠ G.degree x := by omega
  have hle_all : rhoCharge G S E_ex x ≤
      ∑ y ∈ G'.neighborFinset x, edgeRho (G.degree x) (G'.degree x) (G.degree y) := by
    unfold rhoCharge
    calc (∑ y ∈ (G'.neighborFinset x).filter (fun y => s(x, y) ∉ E_ex),
            if G'.degree x = G.degree x then 0
            else if G.degree y = 1 then penF (G.degree x) 1 - penF (G'.degree x) 1
            else edgeRho (G.degree x) (G'.degree x) (G.degree y))
        = ∑ y ∈ (G'.neighborFinset x).filter (fun y => s(x, y) ∉ E_ex),
            edgeRho (G.degree x) (G'.degree x) (G.degree y) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hxy : G.Adj x y := (G'.mem_neighborFinset x y).mp (Finset.mem_filter.mp hy).1 |>.1
          have hy2 := hge2 y (degree_pos_of_adj G hxy.symm)
          have hy1 : G.degree y ≠ 1 := by omega
          simp [hne, hy1]
      _ ≤ ∑ y ∈ G'.neighborFinset x, edgeRho (G.degree x) (G'.degree x) (G.degree y) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => edgeRho_nonneg _ _ _
  refine hle_all.trans ?_
  have hx2 : 2 ≤ G.degree x := hge2 x (by omega)
  have hx4 : G.degree x ≤ 4 := hdeg x
  have hcard' : (G'.neighborFinset x).card = G'.degree x := card_neighborFinset_eq_degree G' x
  have hm_le_deg2 : ((G'.neighborFinset x).filter (fun y => G.degree y = 2)).card ≤ deg2Count G x := by
    unfold deg2Count
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_filter, mem_neighborFinset] at hy ⊢
    exact ⟨hy.1.1, hy.2⟩
  have hm_le_d' : ((G'.neighborFinset x).filter (fun y => G.degree y = 2)).card ≤ G'.degree x := by
    rw [← hcard']; exact Finset.card_filter_le _ _
  unfold noleafRhoBound noleafRhoBound840
  have hd_cases : (G.degree x = 2 ∧ G'.degree x = 1) ∨
      (G.degree x = 3 ∧ G'.degree x = 2) ∨ (G.degree x = 3 ∧ G'.degree x = 1) ∨
      (G.degree x = 4 ∧ G'.degree x = 3) ∨ (G.degree x = 4 ∧ G'.degree x = 2) ∨
      (G.degree x = 4 ∧ G'.degree x = 1) := by omega
  rcases hd_cases with ⟨hd, hd'⟩ | ⟨hd, hd'⟩ | ⟨hd, hd'⟩ | ⟨hd, hd'⟩ | ⟨hd, hd'⟩ | ⟨hd, hd'⟩
  · simp [hd, hd', edgeRho, edgeRho840]
  · simp only [hd, hd', edgeRho, edgeRho840, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
    have hsplit : (∑ y ∈ G'.neighborFinset x, ((if G.degree y = 2 then (21 : ℤ) else 0 : ℤ) : ℚ) / 840) =
        (((G'.neighborFinset x).filter (fun y => G.degree y = 2)).card : ℚ) * (21 / 840) := by
      have hterm : ∀ y ∈ G'.neighborFinset x,
          ((if G.degree y = 2 then (21 : ℤ) else 0 : ℤ) : ℚ) / 840 =
          if G.degree y = 2 then (21 : ℚ) / 840 else 0 := fun y _ => by split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
          add_zero, nsmul_eq_mul]
    rw [hsplit]
    have hm : ((G'.neighborFinset x).filter (fun y => G.degree y = 2)).card ≤ min 2 k3 :=
      le_min (hd' ▸ hm_le_d') (hm_le_deg2.trans (hk3 x hd))
    have hmq : (((G'.neighborFinset x).filter (fun y => G.degree y = 2)).card : ℚ) ≤ ((min 2 k3 : ℕ) : ℚ) := by
      exact_mod_cast hm
    push_cast; push_cast at hmq; linarith
  · simp only [hd, hd', edgeRho, edgeRho840, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte]
    rw [Finset.sum_const, nsmul_eq_mul, hcard', hd']; norm_num
  · simp only [hd, hd', edgeRho, edgeRho840, show (3 : ℕ) ≠ 4 by decide, ↓reduceIte]
    set m := ((G'.neighborFinset x).filter (fun y => G.degree y = 2)).card
    have hpart : m + ((G'.neighborFinset x).filter (fun y => ¬ G.degree y = 2)).card = 3 := by
      rw [← Finset.card_union_of_disjoint, ← hd', ← hcard']
      · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro y h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsplit : (∑ y ∈ G'.neighborFinset x, ((if G.degree y = 2 then (14 : ℤ) else 5 : ℤ) : ℚ) / 840) =
        (m : ℚ) * (14 / 840) + ((3 - m : ℕ) : ℚ) * (5 / 840) := by
      have hterm : ∀ y ∈ G'.neighborFinset x,
          ((if G.degree y = 2 then (14 : ℤ) else 5 : ℤ) : ℚ) / 840 =
          if G.degree y = 2 then (14 : ℚ) / 840 else (5 : ℚ) / 840 := fun y _ => by split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
      have hsub : ((G'.neighborFinset x).filter (fun y => ¬ G.degree y = 2)).card = 3 - m := by omega
      rw [hsub]
    rw [hsplit]
    have hm : m ≤ min 3 k4 := le_min (hd' ▸ hm_le_d') (hm_le_deg2.trans (hk4 x hd))
    have hm3 : m ≤ 3 := by omega
    have hmin3 : min 3 k4 ≤ 3 := min_le_left 3 k4
    have hmq : (m : ℚ) ≤ ((min 3 k4 : ℕ) : ℚ) := by exact_mod_cast hm
    have hsub1 : ((3 - m : ℕ) : ℚ) = 3 - (m : ℚ) := by rw [Nat.cast_sub hm3]; norm_num
    have hsub2 : ((3 - min 3 k4 : ℕ) : ℚ) = 3 - ((min 3 k4 : ℕ) : ℚ) := by rw [Nat.cast_sub hmin3]; norm_num
    rw [hsub1, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hsub2]
    push_cast at hmq
    norm_num
    linarith
  · simp only [hd, hd', edgeRho, edgeRho840, show (2 : ℕ) ≠ 4 by decide, ↓reduceIte]
    rw [Finset.sum_const, nsmul_eq_mul, hcard', hd']; norm_num
  · simp only [hd, hd', edgeRho, edgeRho840, show (1 : ℕ) ≠ 4 by decide, ↓reduceIte]
    rw [Finset.sum_const, nsmul_eq_mul, hcard', hd']; norm_num

/-- Unified no-leaf Master Budget wrapper parameterized by degree-2 caps `(k3, k4)` and budget `B840`. -/
lemma deltaModHarmonic_ge_of_noleaf_budget (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    {k3 k4 : ℕ}
    (hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ k3)
    (hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ k4)
    (B840 : ℕ → ℤ)
    (hB_nn : ∀ d : Fin 5, 2 ≤ d.1 → 0 ≤ B840 d.1)
    (hB_in : ∀ a b : Fin 5, 2 ≤ a.1 → 2 ≤ b.1 → penF840 a.1 b.1 ≤ B840 a.1 + B840 b.1)
    (hB_drop : ∀ ds dt tp : Fin 5, 2 ≤ ds.1 → 2 ≤ dt.1 → 1 ≤ tp.1 → tp.1 < dt.1 →
      ((dt.1 - tp.1 : ℕ) : ℤ) * penF840 ds.1 dt.1 + noleafRhoBound840 dt.1 tp.1 k3 k4 ≤
        ((dt.1 - tp.1 : ℕ) : ℤ) * B840 ds.1)
    {M₀ : Finset (Sym2 V)} (hM₀ : IsEdgeMatching G M₀)
    (I₀ : Finset V)
    (hI₀ : ∀ x ∈ I₀, x ∉ matchingVerts M₀ ∧ 0 < G.degree x ∧
      (deleteVerts G (matchingVerts M₀)).degree x = 0)
    (E₀ : Finset (Sym2 V))
    (hE₀ : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ matchingVerts M₀))
    (hbudget :
      (∑ e ∈ E₀, edgePenF G e) +
      (∑ x ∈ I₀, ∑ s ∈ G.neighborFinset x ∩ matchingVerts M₀, penF (G.degree s) (G.degree x)) +
      (∑ s ∈ matchingVerts M₀,
        (((G.neighborFinset s).filter (fun t => t ∉ I₀ ∧ s(s, t) ∉ E₀)).card : ℚ) *
          ((B840 (G.degree s) : ℚ) / 840)) ≤
      (I₀.card : ℚ) / 2) :
    (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  set S := matchingVerts M₀
  set B : ℕ → ℚ := fun d => (B840 d : ℚ) / 840
  refine deltaModHarmonic_ge_of_budget G hdeg hM₀ I₀ hI₀ E₀ hE₀ B ?_ ?_ ?_ ?_ hbudget
  · intro s hs
    have hs2 : 2 ≤ G.degree s := hge2 s (degree_pos_of_mem_matchingVerts G hM₀ hs)
    have hs4 : G.degree s ≤ 4 := hdeg s
    have hi := hB_nn ⟨G.degree s, by omega⟩ hs2
    have hq : (0 : ℚ) ≤ (B840 (G.degree s) : ℚ) := by exact_mod_cast hi
    change 0 ≤ (B840 (G.degree s) : ℚ) / 840; linarith
  · intro u _ v _ huv _
    have hu2 : 2 ≤ G.degree u := hge2 u (degree_pos_of_adj G huv)
    have hv2 : 2 ≤ G.degree v := hge2 v (degree_pos_of_adj G huv.symm)
    have hu4 := hdeg u; have hv4 := hdeg v
    rw [penF_eq_div840 (by omega) hu4 (by omega) hv4]
    have hi := hB_in ⟨G.degree u, by omega⟩ ⟨G.degree v, by omega⟩ hu2 hv2
    have hq : (penF840 (G.degree u) (G.degree v) : ℚ) ≤
        (B840 (G.degree u) : ℚ) + (B840 (G.degree v) : ℚ) := by exact_mod_cast hi
    change (penF840 (G.degree u) (G.degree v) : ℚ) / 840 ≤
      (B840 (G.degree u) : ℚ) / 840 + (B840 (G.degree v) : ℚ) / 840
    linarith
  · intro x _ hxpos _ _
    have hx2 : 2 ≤ G.degree x := hge2 x hxpos
    have hx4 : G.degree x ≤ 4 := hdeg x
    calc (∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x))
        ≤ ∑ _s ∈ G.neighborFinset x ∩ S, (1 / 24 : ℚ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsx : G.Adj s x := ((G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1).symm
          have hs2 : 2 ≤ G.degree s := hge2 s (degree_pos_of_adj G hsx)
          have hs4 := hdeg s
          rw [penF_eq_div840 (by omega) hs4 (by omega) hx4]
          have h35 : ∀ a b : Fin 5, 2 ≤ a.1 → 2 ≤ b.1 → penF840 a.1 b.1 ≤ 35 := by decide
          have hi := h35 ⟨G.degree s, by omega⟩ ⟨G.degree x, by omega⟩ hs2 hx2
          have hq : (penF840 (G.degree s) (G.degree x) : ℚ) ≤ 35 := by exact_mod_cast hi
          linarith
      _ = ((G.neighborFinset x ∩ S).card : ℚ) * (1 / 24 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (1 / 24 : ℚ) := by
          have hc : (G.neighborFinset x ∩ S).card ≤ 4 := by
            have := Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset x) (s₂ := S))
            rw [card_neighborFinset_eq_degree] at this; omega
          have hcq : ((G.neighborFinset x ∩ S).card : ℚ) ≤ 4 := by exact_mod_cast hc
          linarith
      _ ≤ 1 / 2 := by norm_num
  · intro x hxS hpos hlt
    have hpos' : 0 < (deleteVerts G S).degree x := hpos
    have hlt' : (deleteVerts G S).degree x < G.degree x := hlt
    have hrho := rhoCharge_noleaf_le G hdeg hge2 hk3 hk4 S ∅ hpos' hlt'
    set c := G.degree x - (deleteVerts G S).degree x
    have hc_eq : (G.neighborFinset x ∩ S).card = c := by
      have h := deleteVerts_degree_of_not_mem G S hxS
      have hle : (G.neighborFinset x ∩ S).card ≤ G.degree x := by
        rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.inter_subset_left
      omega
    have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast (show 0 < c by omega)
    have hterm : ∀ s ∈ G.neighborFinset x ∩ S,
        penF (G.degree s) (G.degree x) + noleafRhoBound (G.degree x) ((deleteVerts G S).degree x) k3 k4 / (c : ℚ) ≤
          B (G.degree s) := by
      intro s hs
      have hsx : G.Adj s x := ((G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1).symm
      have hs2 : 2 ≤ G.degree s := hge2 s (degree_pos_of_adj G hsx)
      have hs4 := hdeg s
      have hx2 : 2 ≤ G.degree x := hge2 x (by omega)
      have hx4 := hdeg x
      rw [penF_eq_div840 (by omega) hs4 (by omega) hx4]
      unfold noleafRhoBound
      have hi := hB_drop ⟨G.degree s, by omega⟩ ⟨G.degree x, by omega⟩
        ⟨(deleteVerts G S).degree x, by omega⟩ hs2 hx2 hpos' hlt'
      have hq : (c : ℚ) * (penF840 (G.degree s) (G.degree x) : ℚ) +
          (noleafRhoBound840 (G.degree x) ((deleteVerts G S).degree x) k3 k4 : ℚ) ≤
          (c : ℚ) * (B840 (G.degree s) : ℚ) := by exact_mod_cast hi
      have hmul : (c : ℚ) * ((penF840 (G.degree s) (G.degree x) : ℚ) / 840 +
          ((noleafRhoBound840 (G.degree x) ((deleteVerts G S).degree x) k3 k4 : ℚ) / 840) / (c : ℚ)) ≤
          (c : ℚ) * ((B840 (G.degree s) : ℚ) / 840) := by
        have hcne : (c : ℚ) ≠ 0 := ne_of_gt hc_pos
        field_simp [hcne]
        linarith
      exact le_of_mul_le_mul_left hmul hc_pos
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc_eq] at hsum
    have hcne : (c : ℚ) ≠ 0 := ne_of_gt hc_pos
    have hmul_div : (c : ℚ) * (noleafRhoBound (G.degree x) ((deleteVerts G S).degree x) k3 k4 / (c : ℚ)) =
        noleafRhoBound (G.degree x) ((deleteVerts G S).degree x) k3 k4 := mul_div_cancel₀ _ hcne
    linarith

/-- Step 2.1: Degree-2 vertex `v` in a triangle `x - v - y` (no leaves in `G`). -/
lemma step_phase2_1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    {v x y : V} (hv2 : G.degree v = 2) (hxy : x ≠ y)
    (hNv : G.neighborFinset v = {x, y}) (hAxy : G.Adj x y) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (by rw [hNv]; simp)
  have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (by rw [hNv]; simp)
  set S := matchingVerts ({s(x, y)} : Finset (Sym2 V))
  set G' := deleteVerts G S
  have hS : S = {x, y} := matchingVerts_singleton x y
  refine ⟨{s(x, y)}, isEdgeMatching_singleton G hAxy, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  have hphi := deltaModHarmonic_ge_of_phi G hdeg S
  -- Internal edge set is {s(x, y)}.
  have hEin : G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) = {s(x, y)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hab, hall⟩
        have ha : a ∈ ({x, y} : Finset V) := hS ▸ hall a (Sym2.mem_mk_left a b)
        have hb : b ∈ ({x, y} : Finset V) := hS ▸ hall b (Sym2.mem_mk_right a b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab.ne
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab.ne
      · intro heq; rw [heq]; refine ⟨hAxy, fun t ht => ?_⟩
        rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp
  have hv_ns : v ∉ S := by rw [hS]; simp [hvx.ne, hvy.ne]
  have hv_mem : v ∈ Finset.univ.filter (fun t : V => t ∉ S) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ns⟩
  have hv0 : G'.degree v = 0 := by
    rw [deleteVerts_degree_of_not_mem G S hv_ns, hNv, hS, Finset.inter_self, Finset.card_pair hxy, hv2]
  have hv_surp : phiSurplus G S v = modW (G.degree x) 2 + modW (G.degree y) 2 := by
    rw [phiSurplus_of_deg_zero G S hv0, hNv, hS, Finset.inter_self, Finset.sum_pair hxy, hv2]
  -- Every w ∈ (univ.filter (· ∉ S)).erase v has phiSurplus G S w ≥ (29/420) * (N(w) ∩ S).card!
  set W := (Finset.univ.filter (fun t : V => t ∉ S)).erase v
  have hW_ge : (∑ w ∈ W, (29 / 420 : ℚ) * ((G.neighborFinset w ∩ S).card : ℚ)) ≤
      ∑ w ∈ W, phiSurplus G S w := by
    refine Finset.sum_le_sum fun w hw => ?_
    have hw_ns : w ∉ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
    by_cases h0 : G'.degree w = 0
    · rw [phiSurplus_of_deg_zero G S h0]
      calc (29 / 420 : ℚ) * ((G.neighborFinset w ∩ S).card : ℚ)
          = ∑ _s ∈ G.neighborFinset w ∩ S, (29 / 420 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ s ∈ G.neighborFinset w ∩ S, modW (G.degree s) (G.degree w) := by
            refine Finset.sum_le_sum fun s hs => ?_
            have hsw : G.Adj s w := ((G.mem_neighborFinset w s).mp (Finset.mem_inter.mp hs).1).symm
            have h1 := modW_ge_four (degree_pos_of_adj G hsw) (hdeg s)
              (degree_pos_of_adj G hsw.symm) (hdeg w)
            have hw1 := degree_pos_of_adj G hsw.symm; have hw4 := hdeg w
            have h3 : (29 / 420 : ℚ) ≤ modW 4 (G.degree w) := by
              interval_cases (G.degree w) <;> norm_num [modW]
            linarith
    · by_cases heq : G'.degree w = G.degree w
      · have hc0 : (G.neighborFinset w ∩ S).card = 0 := by
          have hd : G'.degree w = G.degree w - (G.neighborFinset w ∩ S).card :=
            deleteVerts_degree_of_not_mem G S hw_ns
          have hle : (G.neighborFinset w ∩ S).card ≤ G.degree w := by
            rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.inter_subset_left
          omega
        rw [phiSurplus_of_deg_eq G S hw_ns heq, hc0]; norm_num
      · have hpos : 0 < G'.degree w := Nat.pos_of_ne_zero h0
        have hlt : G'.degree w < G.degree w := by
          have : G'.degree w ≤ G.degree w := deleteVerts_degree_le G S w; omega
        have hL0 : leafSurv G S w = 0 := by
          unfold leafSurv; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t ht
          have hwt : G.Adj w t := ((G'.mem_neighborFinset w t).mp ht).1
          have ht2 := hge2 t (degree_pos_of_adj G hwt.symm)
          omega
        have h1 := phiDropBound_le_phiSurplus G hdeg S hw_ns hpos hlt
        rw [hL0] at h1
        have h2 := phiDropBound_ge_29_420 (hdeg w) hpos hlt
        have hcut : G.degree w - G'.degree w = (G.neighborFinset w ∩ S).card := by
          have hd : G'.degree w = G.degree w - (G.neighborFinset w ∩ S).card :=
            deleteVerts_degree_of_not_mem G S hw_ns
          have hle : (G.neighborFinset w ∩ S).card ≤ G.degree w := by
            rw [← card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.inter_subset_left
          omega
        rw [hcut] at h2
        linarith
  have hcut_sum : (∑ w ∈ W, ((G.neighborFinset w ∩ S).card : ℚ)) =
      ((G.degree x - 2 : ℕ) : ℚ) + ((G.degree y - 2 : ℕ) : ℚ) := by
    have h1 : (∑ w ∈ W, ((G.neighborFinset w ∩ S).card : ℚ)) =
        ∑ w ∈ W, ∑ _s ∈ G.neighborFinset w ∩ S, (1 : ℚ) := by
      refine Finset.sum_congr rfl fun w _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, sum_cut_swap G S W (fun _ _ => (1 : ℚ)), hS, Finset.sum_pair hxy]
    have hx_inter : G.neighborFinset x ∩ W = ((G.neighborFinset x).erase y).erase v := by
      ext t; simp only [Finset.mem_inter, W, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, hS, Finset.mem_insert, Finset.mem_singleton, not_or, mem_neighborFinset]
      constructor
      · rintro ⟨hxt, htv, _, hty⟩; exact ⟨htv, hty, hxt⟩
      · rintro ⟨htv, hty, hxt⟩; exact ⟨hxt, htv, hxt.ne.symm, hty⟩
    have hy_inter : G.neighborFinset y ∩ W = ((G.neighborFinset y).erase x).erase v := by
      ext t; simp only [Finset.mem_inter, W, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, hS, Finset.mem_insert, Finset.mem_singleton, not_or, mem_neighborFinset]
      constructor
      · rintro ⟨hyt, htv, htx, _⟩; exact ⟨htv, htx, hyt⟩
      · rintro ⟨htv, htx, hyt⟩; exact ⟨hyt, htv, htx, hyt.ne.symm⟩
    rw [hx_inter, hy_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, mul_one,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvy.ne, (G.mem_neighborFinset x v).mpr hvx.symm⟩),
        Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hAxy),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvx.ne, (G.mem_neighborFinset y v).mpr hvy.symm⟩),
        Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr hAxy.symm),
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
    rfl
  rw [hEin, Finset.sum_singleton] at hphi
  have hsplit_phi : (∑ w ∈ Finset.univ.filter (fun t : V => t ∉ S), phiSurplus G S w) =
      phiSurplus G S v + ∑ w ∈ W, phiSurplus G S w := (Finset.add_sum_erase _ _ hv_mem).symm
  rw [hsplit_phi, hv_surp] at hphi
  rw [← Finset.mul_sum, hcut_sum] at hW_ge
  have hx2 : 2 ≤ G.degree x := hge2 x (degree_pos_of_adj G hAxy)
  have hy2 : 2 ≤ G.degree y := hge2 y (degree_pos_of_adj G hAxy.symm)
  have hx4 := hdeg x; have hy4 := hdeg y
  have hfinal : (1 : ℚ) ≤ modW (G.degree x) (G.degree y) +
      (modW (G.degree x) 2 + modW (G.degree y) 2) +
      (29 / 420 : ℚ) * (((G.degree x - 2 : ℕ) : ℚ) + ((G.degree y - 2 : ℕ) : ℚ)) := by
    rw [modW_eq_div840 (by omega) hx4 (by omega) hy4,
        modW_eq_div840 (by omega) hx4 (by omega) (by omega),
        modW_eq_div840 (by omega) hy4 (by omega) (by omega)]
    have hdec : ∀ a b : Fin 5, 2 ≤ a.1 → 2 ≤ b.1 →
        840 ≤ modW840 a.1 b.1 + modW840 a.1 2 + modW840 b.1 2 +
          58 * (((a.1 - 2 : ℕ) : ℤ) + ((b.1 - 2 : ℕ) : ℤ)) := by decide
    have hi := hdec ⟨G.degree x, by omega⟩ ⟨G.degree y, by omega⟩ hx2 hy2
    have hq : (840 : ℚ) ≤ (modW840 (G.degree x) (G.degree y) : ℚ) + (modW840 (G.degree x) 2 : ℚ) +
        (modW840 (G.degree y) 2 : ℚ) +
        58 * (((G.degree x - 2 : ℕ) : ℚ) + ((G.degree y - 2 : ℕ) : ℚ)) := by exact_mod_cast hi
    linarith
  change (1 : ℚ) ≤ modHarmonic G - modHarmonic G'
  change modW (G.degree x) (G.degree y) + (modW (G.degree x) 2 + modW (G.degree y) 2 + ∑ w ∈ W, phiSurplus G S w) ≤
    modHarmonic G - modHarmonic G' at hphi
  linarith

/-- Step 2.2: Twin degree-2 vertices `w₁ ≠ w₂` sharing `{u, z}` (no leaves, no deg-2 triangle). -/
lemma step_phase2_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (hnotri : ∀ v x y : V, G.degree v = 2 → G.neighborFinset v = {x, y} → ¬ G.Adj x y)
    {w₁ w₂ u z : V} (hw12 : w₁ ≠ w₂) (hw1 : G.degree w₁ = 2) (hw2 : G.degree w₂ = 2)
    (huz : u ≠ z) (hNw1 : G.neighborFinset w₁ = {u, z}) (hNw2 : G.neighborFinset w₂ = {u, z}) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have huw1 : G.Adj u w₁ := ((G.mem_neighborFinset w₁ u).mp (by rw [hNw1]; simp)).symm
  have hzw1 : G.Adj z w₁ := ((G.mem_neighborFinset w₁ z).mp (by rw [hNw1]; simp)).symm
  have huw2 : G.Adj u w₂ := ((G.mem_neighborFinset w₂ u).mp (by rw [hNw2]; simp)).symm
  have hzw2 : G.Adj z w₂ := ((G.mem_neighborFinset w₂ z).mp (by rw [hNw2]; simp)).symm
  have hnot_uz : ¬ G.Adj u z := hnotri w₁ u z hw1 hNw1
  let B_any : ℕ → ℤ := fun d => if d = 2 then 77 else 47
  have hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 3 := fun v hv => by
    unfold deg2Count; exact (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hv])
  have hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ 4 := fun v hv => by
    unfold deg2Count; exact (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hv])
  have hB_nn : ∀ d : Fin 5, 2 ≤ d.1 → 0 ≤ B_any d.1 := by decide
  have hB_in : ∀ a b : Fin 5, 2 ≤ a.1 → 2 ≤ b.1 → penF840 a.1 b.1 ≤ B_any a.1 + B_any b.1 := by decide
  have hB_drop : ∀ ds dt tp : Fin 5, 2 ≤ ds.1 → 2 ≤ dt.1 → 1 ≤ tp.1 → tp.1 < dt.1 →
      ((dt.1 - tp.1 : ℕ) : ℤ) * penF840 ds.1 dt.1 + noleafRhoBound840 dt.1 tp.1 3 4 ≤
        ((dt.1 - tp.1 : ℕ) : ℤ) * B_any ds.1 := by decide
  -- Helper for C₄-pendant: deg a ≥ 3, deg b = 2, N(w₁) = N(w₂) = {a, b}.
  have pendant : ∀ {a b : V}, a ≠ b → G.neighborFinset w₁ = {a, b} → G.neighborFinset w₂ = {a, b} →
      3 ≤ G.degree a → G.degree b = 2 →
      ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
        (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
    intro a b hab hN1 hN2 ha3 hb2
    have haw1 : G.Adj a w₁ := ((G.mem_neighborFinset w₁ a).mp (by rw [hN1]; simp)).symm
    have hbw1 : G.Adj b w₁ := ((G.mem_neighborFinset w₁ b).mp (by rw [hN1]; simp)).symm
    have haw2 : G.Adj a w₂ := ((G.mem_neighborFinset w₂ a).mp (by rw [hN2]; simp)).symm
    have hbw2 : G.Adj b w₂ := ((G.mem_neighborFinset w₂ b).mp (by rw [hN2]; simp)).symm
    have hnot_ab : ¬ G.Adj a b := hnotri w₁ a b hw1 hN1
    have hNb : G.neighborFinset b = {w₁, w₂} := Finset.eq_of_subset_of_card_le
      (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with h | h <;> rw [h]
          · exact (G.mem_neighborFinset b w₁).mpr hbw1
          · exact (G.mem_neighborFinset b w₂).mpr hbw2)
      (by rw [card_neighborFinset_eq_degree, hb2, Finset.card_pair hw12]) |>.symm
    have hNa_ext : ((G.neighborFinset a).erase w₁ |>.erase w₂).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, (G.mem_neighborFinset a w₂).mpr haw2⟩),
          Finset.card_erase_of_mem ((G.mem_neighborFinset a w₁).mpr haw1), card_neighborFinset_eq_degree]
      omega)
    obtain ⟨ap, hap⟩ := hNa_ext
    have hap_w2 : ap ≠ w₂ := (Finset.mem_erase.mp hap).1
    have hap_w1 : ap ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hap).2).1
    have haap : G.Adj a ap := (G.mem_neighborFinset a ap).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hap).2).2
    have hap_b : ap ≠ b := fun h => hnot_ab (h ▸ haap)
    have hM := isEdgeMatching_pair G haap hbw2 hab haw2.ne hap_b hap_w2
    refine ⟨{s(a, ap), s(b, w₂)}, hM, by simp, ?_⟩
    set S := matchingVerts ({s(a, ap), s(b, w₂)} : Finset (Sym2 V))
    have hS : S = {a, ap, b, w₂} := matchingVerts_pair a ap b w₂
    have hw1_ns : w₁ ∉ S := by rw [hS]; simp [haw1.ne.symm, hap_w1.symm, hbw1.ne.symm, hw12]
    have hw1_0 : (deleteVerts G S).degree w₁ = 0 := by
      rw [deleteVerts_degree_of_not_mem G S hw1_ns, hN1, hS]
      have hsub : ({a, b} : Finset V) ∩ {a, ap, b, w₂} = {a, b} := Finset.inter_eq_left.mpr (by simp)
      rw [hsub, Finset.card_pair hab, hw1]
    set E₀ : Finset (Sym2 V) := {s(a, ap), s(b, w₂), s(a, w₂)}
    have hE₀_sub : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) := by
      intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun t ht => by
          rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp⟩
    refine deltaModHarmonic_ge_of_noleaf_budget G hdeg hge2 hk3 hk4 B_any hB_nn hB_in hB_drop
      hM {w₁} (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨hw1_ns, by omega, hw1_0⟩)
      E₀ hE₀_sub ?_
    -- Compute sums over E₀, {w₁}, and S = {a, ap, b, w₂}!
    have he12 : s(a, ap) ≠ s(b, w₂) := by simp [hab, haw2.ne]
    have he13 : s(a, ap) ≠ s(a, w₂) := by simp [hap_w2, haw2.ne]
    have he23 : s(b, w₂) ≠ s(a, w₂) := by simp [hab.symm, hbw2.ne]
    have hE₀_sum : (∑ e ∈ E₀, edgePenF G e) =
        penF (G.degree a) (G.degree ap) + penF 2 2 + penF (G.degree a) 2 := by
      simp only [E₀, Finset.sum_insert (by simp [he12, he13] : s(a, ap) ∉ ({s(b, w₂), s(a, w₂)} : Finset (Sym2 V))),
        Finset.sum_pair he23]
      unfold edgePenF; simp [hb2, hw2]; ring
    have hI₀_sum : (∑ x ∈ ({w₁} : Finset V), ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) =
        penF (G.degree a) 2 + penF 2 2 := by
      rw [Finset.sum_singleton, hN1, hS]
      have hsub : ({a, b} : Finset V) ∩ {a, ap, b, w₂} = {a, b} := Finset.inter_eq_left.mpr (by simp)
      rw [hsub, Finset.sum_pair hab, hb2, hw1]
    have hS_sum : (∑ s ∈ S,
        (((G.neighborFinset s).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(s, t) ∉ E₀)).card : ℚ) *
          ((B_any (G.degree s) : ℚ) / 840)) ≤
        ((G.degree a - 3 : ℕ) : ℚ) * ((B_any (G.degree a) : ℚ) / 840) +
        ((G.degree ap - 1 : ℕ) : ℚ) * ((B_any (G.degree ap) : ℚ) / 840) := by
      rw [hS, Finset.sum_insert (by simp [haap.ne, hab, haw2.ne]),
          Finset.sum_insert (by simp [hap_b, hap_w2]), Finset.sum_pair hbw2.ne]
      have hc_a : ((G.neighborFinset a).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(a, t) ∉ E₀)).card ≤ G.degree a - 3 := by
        have hsub : (G.neighborFinset a).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(a, t) ∉ E₀) ⊆
            (((G.neighborFinset a).erase w₁).erase w₂).erase ap := by
          intro t ht; have hf := Finset.mem_filter.mp ht
          refine Finset.mem_erase.mpr ⟨fun h => hf.2.2 (by rw [h]; simp [E₀]),
            Finset.mem_erase.mpr ⟨fun h => hf.2.2 (by rw [h]; simp [E₀]),
            Finset.mem_erase.mpr ⟨fun h => hf.2.1 (by simp [h]), hf.1⟩⟩⟩
        have h3 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hap_w2, Finset.mem_erase.mpr ⟨hap_w1, (G.mem_neighborFinset a ap).mpr haap⟩⟩),
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, (G.mem_neighborFinset a w₂).mpr haw2⟩),
            Finset.card_erase_of_mem ((G.mem_neighborFinset a w₁).mpr haw1), card_neighborFinset_eq_degree] at h3
        omega
      have hc_ap : ((G.neighborFinset ap).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(ap, t) ∉ E₀)).card ≤ G.degree ap - 1 := by
        have hsub : (G.neighborFinset ap).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(ap, t) ∉ E₀) ⊆
            (G.neighborFinset ap).erase a := by
          intro t ht; have hf := Finset.mem_filter.mp ht
          exact Finset.mem_erase.mpr ⟨fun h => hf.2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), hf.1⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset ap a).mpr haap.symm), card_neighborFinset_eq_degree] at h1
        exact h1
      have hc_b : ((G.neighborFinset b).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(b, t) ∉ E₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
        rw [hNb] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · simp
        · intro h; exact h.2 (by simp [E₀])
      have hc_w2 : ((G.neighborFinset w₂).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(w₂, t) ∉ E₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
        rw [hN2] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · intro h; exact h.2 (by rw [Sym2.eq_swap]; simp [E₀])
        · intro h; exact h.2 (by rw [Sym2.eq_swap]; simp [E₀])
      rw [hc_b, hc_w2]; simp only [Nat.cast_zero, zero_mul, add_zero]
      have hba : (0 : ℚ) ≤ (B_any (G.degree a) : ℚ) / 840 := by
        have ha4 := hdeg a
        have := hB_nn ⟨G.degree a, by omega⟩ (show 2 ≤ G.degree a by omega)
        have hq : (0 : ℚ) ≤ (B_any (G.degree a) : ℚ) := by exact_mod_cast this
        linarith
      have hbap : (0 : ℚ) ≤ (B_any (G.degree ap) : ℚ) / 840 := by
        have hap2 := hge2 ap (degree_pos_of_adj G haap.symm)
        have hap4 := hdeg ap
        have := hB_nn ⟨G.degree ap, by omega⟩ hap2
        have hq : (0 : ℚ) ≤ (B_any (G.degree ap) : ℚ) := by exact_mod_cast this
        linarith
      have hcaq : (((G.neighborFinset a).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(a, t) ∉ E₀)).card : ℚ) ≤
          ((G.degree a - 3 : ℕ) : ℚ) := Nat.cast_le.mpr hc_a
      have hcapq : (((G.neighborFinset ap).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(ap, t) ∉ E₀)).card : ℚ) ≤
          ((G.degree ap - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hc_ap
      have h1 := mul_le_mul_of_nonneg_right hcaq hba
      have h2 := mul_le_mul_of_nonneg_right hcapq hbap
      linarith
    rw [hE₀_sum, hI₀_sum, Finset.card_singleton, Nat.cast_one]
    have hap2 := hge2 ap (degree_pos_of_adj G haap.symm)
    have ha4 := hdeg a; have hap4 := hdeg ap
    rw [penF_eq_div840 (by omega) ha4 (by omega) hap4,
        penF_eq_div840 (by omega) ha4 (by omega) (by omega),
        penF_eq_div840 (by omega) (by omega) (by omega) (by omega)]
    have hdec : ∀ da dap : Fin 5, 3 ≤ da.1 → 2 ≤ dap.1 →
        penF840 da.1 dap.1 + penF840 2 2 + penF840 da.1 2 + (penF840 da.1 2 + penF840 2 2) +
          ((da.1 - 3 : ℕ) : ℤ) * B_any da.1 + ((dap.1 - 1 : ℕ) : ℤ) * B_any dap.1 ≤ 420 := by decide
    have hi := hdec ⟨G.degree a, by omega⟩ ⟨G.degree ap, by omega⟩ ha3 hap2
    have hq : (penF840 (G.degree a) (G.degree ap) : ℚ) + (penF840 2 2 : ℚ) + (penF840 (G.degree a) 2 : ℚ) +
        ((penF840 (G.degree a) 2 : ℚ) + (penF840 2 2 : ℚ)) +
        ((G.degree a - 3 : ℕ) : ℚ) * (B_any (G.degree a) : ℚ) +
        ((G.degree ap - 1 : ℕ) : ℚ) * (B_any (G.degree ap) : ℚ) ≤ 420 := by exact_mod_cast hi
    linarith
  have hu2 : 2 ≤ G.degree u := hge2 u (degree_pos_of_adj G huw1)
  have hz2 : 2 ≤ G.degree z := hge2 z (degree_pos_of_adj G hzw1)
  by_cases hu_eq2 : G.degree u = 2
  · by_cases hz_eq2 : G.degree z = 2
    · -- Isolated C₄ component {u, z, w₁, w₂}!
      have hNu : G.neighborFinset u = {w₁, w₂} := Finset.eq_of_subset_of_card_le
        (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with h | h <;> rw [h]
            · exact (G.mem_neighborFinset u w₁).mpr huw1
            · exact (G.mem_neighborFinset u w₂).mpr huw2)
        (by rw [card_neighborFinset_eq_degree, hu_eq2, Finset.card_pair hw12]) |>.symm
      have hNz : G.neighborFinset z = {w₁, w₂} := Finset.eq_of_subset_of_card_le
        (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with h | h <;> rw [h]
            · exact (G.mem_neighborFinset z w₁).mpr hzw1
            · exact (G.mem_neighborFinset z w₂).mpr hzw2)
        (by rw [card_neighborFinset_eq_degree, hz_eq2, Finset.card_pair hw12]) |>.symm
      have hd2 : ∀ t ∈ ({u, z, w₁, w₂} : Finset V), G.degree t = 2 ∧ G.neighborFinset t ⊆ {u, z, w₁, w₂} := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact ⟨hu_eq2, by rw [hNu]; simp [Finset.insert_subset_iff]⟩
        · exact ⟨hz_eq2, by rw [hNz]; simp [Finset.insert_subset_iff]⟩
        · exact ⟨hw1, by rw [hNw1]; simp⟩
        · exact ⟨hw2, by rw [hNw2]; simp⟩
      refine ⟨{s(u, w₁)}, isEdgeMatching_singleton G huw1, by simp, ?_⟩
      rw [Finset.card_singleton, Nat.cast_one]
      refine deltaModHarmonic_ge_one_of_zero_pen_local G hdeg huw1 fun s hs t hst => ?_
      have hs4 : s ∈ ({u, z, w₁, w₂} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with rfl | rfl <;> simp
      have ht4 : t ∈ ({u, z, w₁, w₂} : Finset V) := (hd2 s hs4).2 ((G.mem_neighborFinset s t).mpr hst)
      refine ⟨by rw [(hd2 s hs4).1, (hd2 t ht4).1]; norm_num [penF, modW], fun r htr => ?_⟩
      have hr4 : r ∈ ({u, z, w₁, w₂} : Finset V) := (hd2 t ht4).2 ((G.mem_neighborFinset t r).mpr htr)
      rw [(hd2 t ht4).1, (hd2 r hr4).1]; norm_num [penF, modW]
    · exact pendant huz.symm (by rw [hNw1]; exact Finset.pair_comm u z)
        (by rw [hNw2]; exact Finset.pair_comm u z) (by omega) hu_eq2
  · by_cases hz_eq2 : G.degree z = 2
    · exact pendant huz hNw1 hNw2 (by omega) hz_eq2
    · -- Both deg u ≥ 3 and deg z ≥ 3!
      have hu3 : 3 ≤ G.degree u := by omega
      have hz3 : 3 ≤ G.degree z := by omega
      set Au := ((G.neighborFinset u).erase w₁).erase w₂
      set Az := ((G.neighborFinset z).erase w₁).erase w₂
      have hAu_ne : Au.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, (G.mem_neighborFinset u w₂).mpr huw2⟩),
            Finset.card_erase_of_mem ((G.mem_neighborFinset u w₁).mpr huw1), card_neighborFinset_eq_degree]
        omega)
      have hAz_ne : Az.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, (G.mem_neighborFinset z w₂).mpr hzw2⟩),
            Finset.card_erase_of_mem ((G.mem_neighborFinset z w₁).mpr hzw1), card_neighborFinset_eq_degree]
        omega)
      rcases exists_distinct_pair_or_eq_singleton hAu_ne hAz_ne with
        ⟨up, hup, zp, hzp, hupzp⟩ | ⟨q, hAu_q, hAz_q⟩
      · -- Subcase 2.2c: M₀ = {s(u, up), s(z, zp)} isolates BOTH w₁ and w₂!
        have hup_w2 : up ≠ w₂ := (Finset.mem_erase.mp hup).1
        have hup_w1 : up ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hup).2).1
        have huup : G.Adj u up := (G.mem_neighborFinset u up).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hup).2).2
        have hzp_w2 : zp ≠ w₂ := (Finset.mem_erase.mp hzp).1
        have hzp_w1 : zp ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hzp).2).1
        have hzzp : G.Adj z zp := (G.mem_neighborFinset z zp).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hzp).2).2
        have hup_z : up ≠ z := fun h => hnot_uz (h ▸ huup)
        have hzp_u : zp ≠ u := fun h => hnot_uz (h ▸ hzzp).symm
        have hM := isEdgeMatching_pair G huup hzzp huz hzp_u.symm hup_z hupzp
        refine ⟨{s(u, up), s(z, zp)}, hM, by simp, ?_⟩
        set S := matchingVerts ({s(u, up), s(z, zp)} : Finset (Sym2 V))
        have hS : S = {u, up, z, zp} := matchingVerts_pair u up z zp
        have hw1_ns : w₁ ∉ S := by rw [hS]; simp [huw1.ne.symm, hup_w1.symm, hzw1.ne.symm, hzp_w1.symm]
        have hw2_ns : w₂ ∉ S := by rw [hS]; simp [huw2.ne.symm, hup_w2.symm, hzw2.ne.symm, hzp_w2.symm]
        have hw1_0 : (deleteVerts G S).degree w₁ = 0 := by
          rw [deleteVerts_degree_of_not_mem G S hw1_ns, hNw1, hS]
          have hsub : ({u, z} : Finset V) ∩ {u, up, z, zp} = {u, z} := Finset.inter_eq_left.mpr (by simp)
          rw [hsub, Finset.card_pair huz, hw1]
        have hw2_0 : (deleteVerts G S).degree w₂ = 0 := by
          rw [deleteVerts_degree_of_not_mem G S hw2_ns, hNw2, hS]
          have hsub : ({u, z} : Finset V) ∩ {u, up, z, zp} = {u, z} := Finset.inter_eq_left.mpr (by simp)
          rw [hsub, Finset.card_pair huz, hw2]
        set E₀ : Finset (Sym2 V) := {s(u, up), s(z, zp)}
        have hE₀_sub : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) := by
          intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun t ht => by
              rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp⟩
        refine deltaModHarmonic_ge_of_noleaf_budget G hdeg hge2 hk3 hk4 B_any hB_nn hB_in hB_drop
          hM {w₁, w₂} (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ⟨hw1_ns, by omega, hw1_0⟩
            · exact ⟨hw2_ns, by omega, hw2_0⟩) E₀ hE₀_sub ?_
        have he12 : s(u, up) ≠ s(z, zp) := by simp [huz, hzp_u.symm]
        have hE₀_sum : (∑ e ∈ E₀, edgePenF G e) = penF (G.degree u) (G.degree up) + penF (G.degree z) (G.degree zp) := by
          simp only [E₀, Finset.sum_pair he12]; rfl
        have hI₀_sum : (∑ x ∈ ({w₁, w₂} : Finset V), ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) =
            (penF (G.degree u) 2 + penF (G.degree z) 2) + (penF (G.degree u) 2 + penF (G.degree z) 2) := by
          rw [Finset.sum_pair hw12, hNw1, hNw2, hS]
          have hsub : ({u, z} : Finset V) ∩ {u, up, z, zp} = {u, z} := Finset.inter_eq_left.mpr (by simp)
          rw [hsub, hw1, hw2, Finset.sum_pair huz]
        have hS_sum : (∑ s ∈ S,
            (((G.neighborFinset s).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(s, t) ∉ E₀)).card : ℚ) *
              ((B_any (G.degree s) : ℚ) / 840)) ≤
            ((G.degree u - 3 : ℕ) : ℚ) * ((B_any (G.degree u) : ℚ) / 840) +
            ((G.degree up - 1 : ℕ) : ℚ) * ((B_any (G.degree up) : ℚ) / 840) +
            ((G.degree z - 3 : ℕ) : ℚ) * ((B_any (G.degree z) : ℚ) / 840) +
            ((G.degree zp - 1 : ℕ) : ℚ) * ((B_any (G.degree zp) : ℚ) / 840) := by
          rw [hS, Finset.sum_insert (by simp [huup.ne, huz, hzp_u.symm]),
              Finset.sum_insert (by simp [hup_z, hupzp]), Finset.sum_pair hzzp.ne]
          have hcu : ((G.neighborFinset u).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(u, t) ∉ E₀)).card ≤ G.degree u - 3 := by
            have hsub : (G.neighborFinset u).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(u, t) ∉ E₀) ⊆ Au.erase up := by
              intro t ht; have hf := Finset.mem_filter.mp ht
              exact Finset.mem_erase.mpr ⟨fun h => hf.2.2 (by rw [h]; simp [E₀]),
                Finset.mem_erase.mpr ⟨fun h => hf.2.1 (by simp [h]),
                Finset.mem_erase.mpr ⟨fun h => hf.2.1 (by simp [h]), hf.1⟩⟩⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hup,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, (G.mem_neighborFinset u w₂).mpr huw2⟩),
                Finset.card_erase_of_mem ((G.mem_neighborFinset u w₁).mpr huw1), card_neighborFinset_eq_degree] at h1
            omega
          have hcz : ((G.neighborFinset z).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z, t) ∉ E₀)).card ≤ G.degree z - 3 := by
            have hsub : (G.neighborFinset z).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z, t) ∉ E₀) ⊆ Az.erase zp := by
              intro t ht; have hf := Finset.mem_filter.mp ht
              exact Finset.mem_erase.mpr ⟨fun h => hf.2.2 (by rw [h]; simp [E₀]),
                Finset.mem_erase.mpr ⟨fun h => hf.2.1 (by simp [h]),
                Finset.mem_erase.mpr ⟨fun h => hf.2.1 (by simp [h]), hf.1⟩⟩⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hzp,
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, (G.mem_neighborFinset z w₂).mpr hzw2⟩),
                Finset.card_erase_of_mem ((G.mem_neighborFinset z w₁).mpr hzw1), card_neighborFinset_eq_degree] at h1
            omega
          have hcup : ((G.neighborFinset up).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(up, t) ∉ E₀)).card ≤ G.degree up - 1 := by
            have h1 := Finset.card_le_card (show (G.neighborFinset up).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(up, t) ∉ E₀) ⊆ (G.neighborFinset up).erase u from
              fun t ht => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
            rw [Finset.card_erase_of_mem ((G.mem_neighborFinset up u).mpr huup.symm), card_neighborFinset_eq_degree] at h1
            exact h1
          have hczp : ((G.neighborFinset zp).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(zp, t) ∉ E₀)).card ≤ G.degree zp - 1 := by
            have h1 := Finset.card_le_card (show (G.neighborFinset zp).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(zp, t) ∉ E₀) ⊆ (G.neighborFinset zp).erase z from
              fun t ht => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
            rw [Finset.card_erase_of_mem ((G.mem_neighborFinset zp z).mpr hzzp.symm), card_neighborFinset_eq_degree] at h1
            exact h1
          have hBpos : ∀ v : V, 0 < G.degree v → (0 : ℚ) ≤ (B_any (G.degree v) : ℚ) / 840 := fun v hv => by
            have := hB_nn ⟨G.degree v, by have := hdeg v; omega⟩ (hge2 v hv)
            have hq : (0 : ℚ) ≤ (B_any (G.degree v) : ℚ) := by exact_mod_cast this
            linarith
          have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcu) (hBpos u (by omega))
          have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcup) (hBpos up (degree_pos_of_adj G huup.symm))
          have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcz) (hBpos z (by omega))
          have h4 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hczp) (hBpos zp (degree_pos_of_adj G hzzp.symm))
          linarith
        rw [hE₀_sum, hI₀_sum, Finset.card_pair hw12]
        have hup2 := hge2 up (degree_pos_of_adj G huup.symm)
        have hzp2 := hge2 zp (degree_pos_of_adj G hzzp.symm)
        have hu4 := hdeg u; have hz4 := hdeg z; have hup4 := hdeg up; have hzp4 := hdeg zp
        rw [penF_eq_div840 (by omega) hu4 (by omega) hup4,
            penF_eq_div840 (by omega) hz4 (by omega) hzp4,
            penF_eq_div840 (by omega) hu4 (by omega) (by omega),
            penF_eq_div840 (by omega) hz4 (by omega) (by omega)]
        have hdec : ∀ da dap : Fin 5, 3 ≤ da.1 → 2 ≤ dap.1 →
            penF840 da.1 dap.1 + 2 * penF840 da.1 2 +
              ((da.1 - 3 : ℕ) : ℤ) * B_any da.1 + ((dap.1 - 1 : ℕ) : ℤ) * B_any dap.1 ≤ 420 := by decide
        have hi1 := hdec ⟨G.degree u, by omega⟩ ⟨G.degree up, by omega⟩ hu3 hup2
        have hi2 := hdec ⟨G.degree z, by omega⟩ ⟨G.degree zp, by omega⟩ hz3 hzp2
        have hq1 : (penF840 (G.degree u) (G.degree up) : ℚ) + 2 * (penF840 (G.degree u) 2 : ℚ) +
            ((G.degree u - 3 : ℕ) : ℚ) * (B_any (G.degree u) : ℚ) +
            ((G.degree up - 1 : ℕ) : ℚ) * (B_any (G.degree up) : ℚ) ≤ 420 := by exact_mod_cast hi1
        have hq2 : (penF840 (G.degree z) (G.degree zp) : ℚ) + 2 * (penF840 (G.degree z) 2 : ℚ) +
            ((G.degree z - 3 : ℕ) : ℚ) * (B_any (G.degree z) : ℚ) +
            ((G.degree zp - 1 : ℕ) : ℚ) * (B_any (G.degree zp) : ℚ) ≤ 420 := by exact_mod_cast hi2
        push_cast; linarith
      · -- Subcase 2.2d: Au = Az = {q}, so deg u = deg z = 3! M₀ = {s(u, w₁), s(z, q)} isolates w₂!
        have hqAu : q ∈ Au := by rw [hAu_q]; simp
        have hqAz : q ∈ Az := by rw [hAz_q]; simp
        have hqw2 : q ≠ w₂ := (Finset.mem_erase.mp hqAu).1
        have hqw1 : q ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hqAu).2).1
        have huq : G.Adj u q := (G.mem_neighborFinset u q).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hqAu).2).2
        have hzq : G.Adj z q := (G.mem_neighborFinset z q).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hqAz).2).2
        have hNu : G.neighborFinset u = {w₁, w₂, q} := by
          have h1 : insert w₂ Au = (G.neighborFinset u).erase w₁ :=
            Finset.insert_erase (Finset.mem_erase.mpr ⟨hw12.symm, (G.mem_neighborFinset u w₂).mpr huw2⟩)
          have h2 : insert w₁ ((G.neighborFinset u).erase w₁) = G.neighborFinset u :=
            Finset.insert_erase ((G.mem_neighborFinset u w₁).mpr huw1)
          rw [← h2, ← h1, hAu_q]
        have hNz : G.neighborFinset z = {w₁, w₂, q} := by
          have h1 : insert w₂ Az = (G.neighborFinset z).erase w₁ :=
            Finset.insert_erase (Finset.mem_erase.mpr ⟨hw12.symm, (G.mem_neighborFinset z w₂).mpr hzw2⟩)
          have h2 : insert w₁ ((G.neighborFinset z).erase w₁) = G.neighborFinset z :=
            Finset.insert_erase ((G.mem_neighborFinset z w₁).mpr hzw1)
          rw [← h2, ← h1, hAz_q]
        have hu_eq3 : G.degree u = 3 := by
          rw [← card_neighborFinset_eq_degree, hNu, Finset.card_insert_of_notMem (by simp [hw12, hqw1.symm]),
              Finset.card_pair hqw2.symm]
        have hz_eq3 : G.degree z = 3 := by
          rw [← card_neighborFinset_eq_degree, hNz, Finset.card_insert_of_notMem (by simp [hw12, hqw1.symm]),
              Finset.card_pair hqw2.symm]
        have hM := isEdgeMatching_pair G huw1 hzq huz huq.ne hzw1.ne.symm hqw1.symm
        refine ⟨{s(u, w₁), s(z, q)}, hM, by simp, ?_⟩
        set S := matchingVerts ({s(u, w₁), s(z, q)} : Finset (Sym2 V))
        have hS : S = {u, w₁, z, q} := matchingVerts_pair u w₁ z q
        have hw2_ns : w₂ ∉ S := by rw [hS]; simp [huw2.ne.symm, hw12.symm, hzw2.ne.symm, hqw2.symm]
        have hw2_0 : (deleteVerts G S).degree w₂ = 0 := by
          rw [deleteVerts_degree_of_not_mem G S hw2_ns, hNw2, hS]
          have hsub : ({u, z} : Finset V) ∩ {u, w₁, z, q} = {u, z} := Finset.inter_eq_left.mpr (by simp)
          rw [hsub, Finset.card_pair huz, hw2]
        set E₀ : Finset (Sym2 V) := {s(u, w₁), s(z, q), s(z, w₁), s(u, q)}
        have hE₀_sub : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) := by
          intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;>
            exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun t ht => by
              rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp⟩
        refine deltaModHarmonic_ge_of_noleaf_budget G hdeg hge2 hk3 hk4 B_any hB_nn hB_in hB_drop
          hM {w₂} (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨hw2_ns, by omega, hw2_0⟩)
          E₀ hE₀_sub ?_
        have hE₀_sum : (∑ e ∈ E₀, edgePenF G e) =
            penF 3 2 + penF 3 (G.degree q) + penF 3 2 + penF 3 (G.degree q) := by
          have hn1 : s(u, w₁) ∉ ({s(z, q), s(z, w₁), s(u, q)} : Finset (Sym2 V)) := by
            simp [huz, huq.ne, hqw1.symm, huw1.ne]
          have hn2 : s(z, q) ∉ ({s(z, w₁), s(u, q)} : Finset (Sym2 V)) := by
            simp [hqw1, huz.symm, hzw1.ne, huq.ne.symm]
          have hn3 : s(z, w₁) ≠ s(u, q) := by simp [huz.symm, hzq.ne]
          simp only [E₀, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_pair hn3]
          unfold edgePenF; simp [hu_eq3, hz_eq3, hw1]; ring
        have hI₀_sum : (∑ x ∈ ({w₂} : Finset V), ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) =
            penF 3 2 + penF 3 2 := by
          rw [Finset.sum_singleton, hNw2, hS]
          have hsub : ({u, z} : Finset V) ∩ {u, w₁, z, q} = {u, z} := Finset.inter_eq_left.mpr (by simp)
          rw [hsub, Finset.sum_pair huz, hu_eq3, hz_eq3, hw2]
        have hS_sum : (∑ s ∈ S,
            (((G.neighborFinset s).filter (fun t => t ∉ ({w₂} : Finset V) ∧ s(s, t) ∉ E₀)).card : ℚ) *
              ((B_any (G.degree s) : ℚ) / 840)) ≤
            ((G.degree q - 2 : ℕ) : ℚ) * ((B_any (G.degree q) : ℚ) / 840) := by
          rw [hS, Finset.sum_insert (by simp [huw1.ne, huz, huq.ne]),
              Finset.sum_insert (by simp [hzw1.ne.symm, hqw1.symm]), Finset.sum_pair hzq.ne]
          have h0u : ((G.neighborFinset u).filter (fun t => t ∉ ({w₂} : Finset V) ∧ s(u, t) ∉ E₀)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
            rw [hNu] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · intro h; exact h.2 (by simp [E₀])
            · simp
            · intro h; exact h.2 (by simp [E₀])
          have h0w1 : ((G.neighborFinset w₁).filter (fun t => t ∉ ({w₂} : Finset V) ∧ s(w₁, t) ∉ E₀)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
            rw [hNw1] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · intro h; exact h.2 (by rw [Sym2.eq_swap]; simp [E₀])
            · intro h; exact h.2 (by rw [Sym2.eq_swap]; simp [E₀])
          have h0z : ((G.neighborFinset z).filter (fun t => t ∉ ({w₂} : Finset V) ∧ s(z, t) ∉ E₀)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
            rw [hNz] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · intro h; exact h.2 (by simp [E₀])
            · simp
            · intro h; exact h.2 (by simp [E₀])
          have hcq : ((G.neighborFinset q).filter (fun t => t ∉ ({w₂} : Finset V) ∧ s(q, t) ∉ E₀)).card ≤ G.degree q - 2 := by
            have h1 := Finset.card_le_card (show (G.neighborFinset q).filter (fun t => t ∉ ({w₂} : Finset V) ∧ s(q, t) ∉ E₀) ⊆
                ((G.neighborFinset q).erase u).erase z from fun t ht =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]),
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]),
                  (Finset.mem_filter.mp ht).1⟩⟩)
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huz.symm, (G.mem_neighborFinset q z).mpr hzq.symm⟩),
                Finset.card_erase_of_mem ((G.mem_neighborFinset q u).mpr huq.symm), card_neighborFinset_eq_degree] at h1
            omega
          rw [h0u, h0w1, h0z]; simp only [Nat.cast_zero, zero_mul, zero_add]
          have hq2 := hge2 q (degree_pos_of_adj G huq.symm)
          have hBq : (0 : ℚ) ≤ (B_any (G.degree q) : ℚ) / 840 := by
            have := hB_nn ⟨G.degree q, by have := hdeg q; omega⟩ hq2
            have hqq : (0 : ℚ) ≤ (B_any (G.degree q) : ℚ) := by exact_mod_cast this
            linarith
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcq) hBq
        rw [hE₀_sum, hI₀_sum, Finset.card_singleton, Nat.cast_one]
        have hq2 := hge2 q (degree_pos_of_adj G huq.symm); have hq4 := hdeg q
        rw [penF_eq_div840 (by omega) (by omega) (by omega) (by omega),
            penF_eq_div840 (by omega) (by omega) (by omega) hq4]
        have hdec : ∀ dq : Fin 5, 2 ≤ dq.1 →
            4 * penF840 3 2 + 2 * penF840 3 dq.1 + ((dq.1 - 2 : ℕ) : ℤ) * B_any dq.1 ≤ 420 := by decide
        have hi := hdec ⟨G.degree q, by omega⟩ hq2
        have hqq : 4 * (penF840 3 2 : ℚ) + 2 * (penF840 3 (G.degree q) : ℚ) +
            ((G.degree q - 2 : ℕ) : ℚ) * (B_any (G.degree q) : ℚ) ≤ 420 := by exact_mod_cast hi
        linarith

/-- Step 2.4: Degree-4 vertex `u` with all four neighbors of degree `2` (no leaves, no deg-2 tri, no twins). -/
lemma step_phase2_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (hnotri : ∀ v x y : V, G.degree v = 2 → G.neighborFinset v = {x, y} → ¬ G.Adj x y)
    (hnotwin : ∀ w₁ w₂ : V, w₁ ≠ w₂ → G.degree w₁ = 2 → G.degree w₂ = 2 →
      G.neighborFinset w₁ ≠ G.neighborFinset w₂)
    {u : V} (hu4 : G.degree u = 4) (hk2 : deg2Count G u = 4) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hall2 : ∀ w ∈ G.neighborFinset u, G.degree w = 2 := by
    have hsub := Finset.filter_subset (fun v => G.degree v = 2) (G.neighborFinset u)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hu4]; exact hk2.ge)
    intro w hw; rw [← heq] at hw; exact (Finset.mem_filter.mp hw).2
  have hcard : (G.neighborFinset u).card = 4 := by rw [card_neighborFinset_eq_degree, hu4]
  obtain ⟨w₁, w₂, w₃, w₄, h12, h13, h14, h23, h24, h34, hNu⟩ := exists_quad_of_card_four hcard
  have hw_other : ∀ w ∈ G.neighborFinset u, ∃ z : V, u ≠ z ∧ G.neighborFinset w = {u, z} ∧ ¬ G.Adj u z := by
    intro w hw
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hw2 := hall2 w hw
    have hc : ((G.neighborFinset w).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr huw.symm), card_neighborFinset_eq_degree, hw2]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hzmem : z ∈ (G.neighborFinset w).erase u := by rw [hz]; simp
    have hzu : z ≠ u := (Finset.mem_erase.mp hzmem).1
    have hNw : G.neighborFinset w = {u, z} := by
      rw [← Finset.insert_erase ((G.mem_neighborFinset w u).mpr huw.symm), hz]
    exact ⟨z, hzu.symm, hNw, hnotri w u z hw2 hNw⟩
  obtain ⟨z₁, huz1, hNw1, hnot1⟩ := hw_other w₁ (by rw [hNu]; simp)
  obtain ⟨z₂, huz2, hNw2, hnot2⟩ := hw_other w₂ (by rw [hNu]; simp)
  obtain ⟨z₃, huz3, hNw3, hnot3⟩ := hw_other w₃ (by rw [hNu]; simp)
  obtain ⟨z₄, huz4, hNw4, hnot4⟩ := hw_other w₄ (by rw [hNu]; simp)
  have hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 3 := fun v hv => by
    unfold deg2Count; exact (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hv])
  have hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ 4 := fun v hv => by
    unfold deg2Count; exact (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hv])
  -- Single-edge lower bound for deleting {u, wa} when the other three are wb, wc, wd.
  have edge_bound : ∀ {wa wb wc wd za zb zc zd : V},
      G.neighborFinset u = {wa, wb, wc, wd} →
      wa ≠ wb → wa ≠ wc → wa ≠ wd → wb ≠ wc → wb ≠ wd → wc ≠ wd →
      u ≠ za → G.neighborFinset wa = {u, za} → ¬ G.Adj u za →
      u ≠ zb → G.neighborFinset wb = {u, zb} → ¬ G.Adj u zb →
      u ≠ zc → G.neighborFinset wc = {u, zc} → ¬ G.Adj u zc →
      u ≠ zd → G.neighborFinset wd = {u, zd} → ¬ G.Adj u zd →
      (penF 1 (G.degree zb) - penF 2 (G.degree zb)) +
        (penF 1 (G.degree zc) - penF 2 (G.degree zc)) +
        (penF 1 (G.degree zd) - penF 2 (G.degree zd)) -
        4 * penF 4 2 - penF 2 (G.degree za) -
        (if G.degree za = 2 then (0 : ℚ) else 1 / 20) ≤
      modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, wa)})) - 1 := by
    intro wa wb wc wd za zb zc zd hNu' hab hac had hbc hbd hcd huza hNwa hnota huzb hNwb hnotb huzc hNwc hnotc huzd hNwd hnotd
    have huwa : G.Adj u wa := (G.mem_neighborFinset u wa).mp (by rw [hNu']; simp)
    have huwb : G.Adj u wb := (G.mem_neighborFinset u wb).mp (by rw [hNu']; simp)
    have huwc : G.Adj u wc := (G.mem_neighborFinset u wc).mp (by rw [hNu']; simp)
    have huwd : G.Adj u wd := (G.mem_neighborFinset u wd).mp (by rw [hNu']; simp)
    have hwa2 : G.degree wa = 2 := hall2 wa ((G.mem_neighborFinset u wa).mpr huwa)
    have hwb2 : G.degree wb = 2 := hall2 wb ((G.mem_neighborFinset u wb).mpr huwb)
    have hwc2 : G.degree wc = 2 := hall2 wc ((G.mem_neighborFinset u wc).mpr huwc)
    have hwd2 : G.degree wd = 2 := hall2 wd ((G.mem_neighborFinset u wd).mpr huwd)
    set S := matchingVerts ({s(u, wa)} : Finset (Sym2 V))
    set G' := deleteVerts G S
    have hM := isEdgeMatching_singleton G huwa
    have hS : S = {u, wa} := matchingVerts_singleton u wa
    have hdec := deleteVerts_deg2_edge_decomp G huwa hNwa huza hnota
    -- Each of (wb, zb), (wc, zc), (wd, zd) is a surviving edge with z fixed and w dropping 2 → 1!
    have hsurv_edge : ∀ {wx zx : V}, G.Adj u wx → wx ≠ wa → G.degree wx = 2 →
        u ≠ zx → G.neighborFinset wx = {u, zx} → ¬ G.Adj u zx →
        s(wx, zx) ∈ G'.edgeFinset ∧
          edgePenF G s(wx, zx) - edgePenF G' s(wx, zx) = penF 2 (G.degree zx) - penF 1 (G.degree zx) := by
      intro wx zx huwx hne hwx2 huzx hNwx hnotx
      have hwxzx : G.Adj wx zx := (G.mem_neighborFinset wx zx).mp (by rw [hNwx]; simp)
      have hzx_ne_za : zx ≠ za := fun h => hnotwin wx wa hne hwx2 hwa2 (by rw [hNwx, hNwa, h])
      have hwx_ns : wx ∉ S := by rw [hS]; simp [huwx.ne.symm, hne]
      have hzx_ns : zx ∉ S := by
        rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huzx.symm, fun h => hnotx (h ▸ huwa)⟩
      have hzx_notNu : zx ∉ (G.neighborFinset u).erase wa := fun h => hnotx ((G.mem_neighborFinset u zx).mp (Finset.mem_erase.mp h).2)
      have hwx_deg : G'.degree wx = 1 := by
        have h1 : G'.degree wx = G.degree wx - 1 :=
          (hdec.2.1 wx (Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset u wx).mpr huwx⟩)).2
        omega
      have hzx_deg : G'.degree zx = G.degree zx := hdec.2.2.2.1 zx hzx_ns hzx_notNu hzx_ne_za
      refine ⟨(mem_deleteVerts_edgeFinset G S _).mpr ⟨mem_edgeFinset.mpr hwxzx, fun t ht => by
        rcases Sym2.mem_iff.mp ht with rfl | rfl <;> assumption⟩, ?_⟩
      unfold edgePenF; simp [hwx2, hwx_deg, hzx_deg]
    have hsb := hsurv_edge huwb hab.symm hwb2 huzb hNwb hnotb
    have hsc := hsurv_edge huwc hac.symm hwc2 huzc hNwc hnotc
    have hsd := hsurv_edge huwd had.symm hwd2 huzd hNwd hnotd
    have hne_bc : s(wb, zb) ≠ s(wc, zc) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc h1
      · exact hnotc (h1 ▸ huwb)
    have hne_bd : s(wb, zb) ≠ s(wd, zd) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbd h1
      · exact hnotd (h1 ▸ huwb)
    have hne_cd : s(wc, zc) ≠ s(wd, zd) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hcd h1
      · exact hnotd (h1 ▸ huwc)
    set E_ex : Finset (Sym2 V) := {s(wb, zb), s(wc, zc), s(wd, zd)}
    have hE_ex_sub : E_ex ⊆ G'.edgeFinset := by
      intro e he; simp only [E_ex, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> first | exact hsb.1 | exact hsc.1 | exact hsd.1
    have hpen := totalPenalty_sub_le_of_edgeRho G hdeg S E_ex hE_ex_sub
    have heq := deltaModHarmonic_sub_card_eq G hM
    simp only [Finset.card_singleton, Nat.cast_one] at heq
    have hnn : (0 : ℚ) ≤ ((Finset.univ.filter (fun v : V =>
        v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) / 2 :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hdel_eq : (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgePenF G e) = penF 2 (G.degree za) + 4 * penF 4 2 := by
      rw [hdec.1, hwa2, hu4]
      have h1 : (∑ v ∈ G.neighborFinset u, penF 4 (G.degree v)) = ∑ _v ∈ G.neighborFinset u, penF 4 2 :=
        Finset.sum_congr rfl fun v hv => by rw [hall2 v hv]
      rw [h1, Finset.sum_const, nsmul_eq_mul, hcard]; ring
    have hEx_eq : (∑ e ∈ E_ex, (edgePenF G e - edgePenF G' e)) =
        (penF 2 (G.degree zb) - penF 1 (G.degree zb)) +
        (penF 2 (G.degree zc) - penF 1 (G.degree zc)) +
        (penF 2 (G.degree zd) - penF 1 (G.degree zd)) := by
      simp only [E_ex, Finset.sum_insert (by simp [hne_bc, hne_bd] : s(wb, zb) ∉ ({s(wc, zc), s(wd, zd)} : Finset (Sym2 V))),
        Finset.sum_pair hne_cd, hsb.2, hsc.2, hsd.2]
      ring
    have hrho_le : (∑ x ∈ Finset.univ.filter (fun x => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
        rhoCharge G S E_ex x) ≤ if G.degree za = 2 then (0 : ℚ) else 1 / 20 := by
      calc (∑ x ∈ Finset.univ.filter (fun x => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
              rhoCharge G S E_ex x)
          ≤ ∑ x ∈ insert za ((G.neighborFinset u).erase wa), rhoCharge G S E_ex x :=
            Finset.sum_le_sum_of_subset_of_nonneg hdec.2.2.2.2 fun x _ _ => rhoCharge_nonneg G hdeg S E_ex x
        _ = rhoCharge G S E_ex za + ∑ x ∈ (G.neighborFinset u).erase wa, rhoCharge G S E_ex x :=
            Finset.sum_insert fun h => hnota ((G.mem_neighborFinset u za).mp (Finset.mem_erase.mp h).2)
        _ ≤ (if G.degree za = 2 then (0 : ℚ) else 1 / 20) + 0 := by
            have hrem0 : (∑ x ∈ (G.neighborFinset u).erase wa, rhoCharge G S E_ex x) ≤ 0 := by
              refine Finset.sum_nonpos fun x hx => ?_
              have hx2 : G.degree x = 2 := hall2 x (Finset.mem_erase.mp hx).2
              have hxd' : (deleteVerts G S).degree x = G.degree x - 1 := (hdec.2.1 x hx).2
              have hxd : (deleteVerts G S).degree x = 1 := by omega
              have hle := rhoCharge_noleaf_le G hdeg hge2 hk3 hk4 S E_ex (x := x) (by omega) (by omega)
              simpa [hx2, hxd, noleafRhoBound, noleafRhoBound840] using hle
            have hza2 : 2 ≤ G.degree za := hge2 za (degree_pos_of_adj G ((G.mem_neighborFinset wa za).mp (by rw [hNwa]; simp)).symm)
            have hzad : (deleteVerts G S).degree za = G.degree za - 1 := hdec.2.2.1.2
            have hza4 := hdeg za
            have hle_za := rhoCharge_noleaf_le G hdeg hge2 hk3 hk4 S E_ex (x := za) (by omega) (by omega)
            have hza_b : noleafRhoBound (G.degree za) ((deleteVerts G S).degree za) 3 4 ≤ if G.degree za = 2 then (0 : ℚ) else 1 / 20 := by
              have hcas : (G.degree za = 2 ∧ (deleteVerts G S).degree za = 1) ∨ (G.degree za = 3 ∧ (deleteVerts G S).degree za = 2) ∨
                  (G.degree za = 4 ∧ (deleteVerts G S).degree za = 3) := by omega
              rcases hcas with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                norm_num [h1, h2, noleafRhoBound, noleafRhoBound840]
            linarith
        _ = if G.degree za = 2 then (0 : ℚ) else 1 / 20 := add_zero _
    linarith
  have b1 := edge_bound hNu h12 h13 h14 h23 h24 h34 huz1 hNw1 hnot1 huz2 hNw2 hnot2 huz3 hNw3 hnot3 huz4 hNw4 hnot4
  have b2 := edge_bound (by rw [hNu]; ext t; simp; tauto) h12.symm h23 h24 h13 h14 h34 huz2 hNw2 hnot2 huz1 hNw1 hnot1 huz3 hNw3 hnot3 huz4 hNw4 hnot4
  have b3 := edge_bound (by rw [hNu]; ext t; simp; tauto) h13.symm h23.symm h34 h12 h14 h24 huz3 hNw3 hnot3 huz1 hNw1 hnot1 huz2 hNw2 hnot2 huz4 hNw4 hnot4
  have b4 := edge_bound (by rw [hNu]; ext t; simp; tauto) h14.symm h24.symm h34.symm h12 h13 h23 huz4 hNw4 hnot4 huz1 hNw1 hnot1 huz2 hNw2 hnot2 huz3 hNw3 hnot3
  -- Sum of 4 lower bounds is ≥ 0!
  have hterm_nn : ∀ {z : V}, 2 ≤ G.degree z → G.degree z ≤ 4 →
      (0 : ℚ) ≤ 3 * (penF 1 (G.degree z) - penF 2 (G.degree z)) - penF 2 (G.degree z) -
        (if G.degree z = 2 then (0 : ℚ) else 1 / 20) - 4 * penF 4 2 := by
    intro z hz2 hz4; interval_cases (G.degree z) <;> norm_num [penF, modW]
  have hz1_nn := hterm_nn (hge2 z₁ (degree_pos_of_adj G ((G.mem_neighborFinset w₁ z₁).mp (by rw [hNw1]; simp)).symm)) (hdeg z₁)
  have hz2_nn := hterm_nn (hge2 z₂ (degree_pos_of_adj G ((G.mem_neighborFinset w₂ z₂).mp (by rw [hNw2]; simp)).symm)) (hdeg z₂)
  have hz3_nn := hterm_nn (hge2 z₃ (degree_pos_of_adj G ((G.mem_neighborFinset w₃ z₃).mp (by rw [hNw3]; simp)).symm)) (hdeg z₃)
  have hz4_nn := hterm_nn (hge2 z₄ (degree_pos_of_adj G ((G.mem_neighborFinset w₄ z₄).mp (by rw [hNw4]; simp)).symm)) (hdeg z₄)
  have hsum_nn : (0 : ℚ) ≤
      (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₁)})) - 1) +
      (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₂)})) - 1) +
      (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₃)})) - 1) +
      (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₄)})) - 1) := by linarith
  by_cases h1 : (1 : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₁)}))
  · exact ⟨{s(u, w₁)}, isEdgeMatching_singleton G ((G.mem_neighborFinset u w₁).mp (by rw [hNu]; simp)), by simp, by simpa⟩
  · by_cases h2 : (1 : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₂)}))
    · exact ⟨{s(u, w₂)}, isEdgeMatching_singleton G ((G.mem_neighborFinset u w₂).mp (by rw [hNu]; simp)), by simp, by simpa⟩
    · by_cases h3 : (1 : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₃)}))
      · exact ⟨{s(u, w₃)}, isEdgeMatching_singleton G ((G.mem_neighborFinset u w₃).mp (by rw [hNu]; simp)), by simp, by simpa⟩
      · exact ⟨{s(u, w₄)}, isEdgeMatching_singleton G ((G.mem_neighborFinset u w₄).mp (by rw [hNu]; simp)), by simp, by rw [Finset.card_singleton, Nat.cast_one]; linarith⟩

/-- Helper for Step 2.5: single-edge lower bound when deleting `{u, wa}` with `N(u) = {wa, wb, wc, y}`. -/
lemma step_phase2_5_edge_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (hnotwin : ∀ w₁ w₂ : V, w₁ ≠ w₂ → G.degree w₁ = 2 → G.degree w₂ = 2 →
      G.neighborFinset w₁ ≠ G.neighborFinset w₂)
    {u y wa wb wc za zb zc : V} (hu4 : G.degree u = 4) (huy : G.Adj u y) (hy3 : 3 ≤ G.degree y)
    (hNu' : G.neighborFinset u = {wa, wb, wc, y})
    (hab : wa ≠ wb) (hac : wa ≠ wc) (hbc : wb ≠ wc) (hay : wa ≠ y) (hby : wb ≠ y) (hcy : wc ≠ y)
    (hwa2 : G.degree wa = 2) (hwb2 : G.degree wb = 2) (hwc2 : G.degree wc = 2)
    (huza : u ≠ za) (hNwa : G.neighborFinset wa = {u, za}) (hnota : ¬ G.Adj u za)
    (huzb : u ≠ zb) (hNwb : G.neighborFinset wb = {u, zb}) (hnotb : ¬ G.Adj u zb)
    (huzc : u ≠ zc) (hNwc : G.neighborFinset wc = {u, zc}) (hnotc : ¬ G.Adj u zc) :
    (penF 1 (G.degree zb) - penF 2 (G.degree zb)) +
      (penF 1 (G.degree zc) - penF 2 (G.degree zc)) +
      (if G.degree za = 2 then (49 / 840 : ℚ) else -penF 2 (G.degree za) - 1 / 20) -
      (3 * penF 4 2 + penF 4 (G.degree y) + 1 / 20) ≤
    modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, wa)})) - 1 := by
  have hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 3 := fun v hv => by
    unfold deg2Count; exact (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hv])
  have hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ 4 := fun v hv => by
    unfold deg2Count; exact (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hv])
  have huwa : G.Adj u wa := (G.mem_neighborFinset u wa).mp (by rw [hNu']; simp)
  have huwb : G.Adj u wb := (G.mem_neighborFinset u wb).mp (by rw [hNu']; simp)
  have huwc : G.Adj u wc := (G.mem_neighborFinset u wc).mp (by rw [hNu']; simp)
  set S := matchingVerts ({s(u, wa)} : Finset (Sym2 V))
  set G' := deleteVerts G S
  have hM := isEdgeMatching_singleton G huwa
  have hS : S = {u, wa} := matchingVerts_singleton u wa
  have hdec := deleteVerts_deg2_edge_decomp G huwa hNwa huza hnota
  have hsurv_edge : ∀ {wx zx : V}, G.Adj u wx → wx ≠ wa → G.degree wx = 2 →
      u ≠ zx → G.neighborFinset wx = {u, zx} → ¬ G.Adj u zx →
      s(wx, zx) ∈ G'.edgeFinset ∧
        edgePenF G s(wx, zx) - edgePenF G' s(wx, zx) = penF 2 (G.degree zx) - penF 1 (G.degree zx) := by
    intro wx zx huwx hne hwx2 huzx hNwx hnotx
    have hwxzx : G.Adj wx zx := (G.mem_neighborFinset wx zx).mp (by rw [hNwx]; simp)
    have hzx_ne_za : zx ≠ za := fun h => hnotwin wx wa hne hwx2 hwa2 (by rw [hNwx, hNwa, h])
    have hwx_ns : wx ∉ S := by rw [hS]; simp [huwx.ne.symm, hne]
    have hzx_ns : zx ∉ S := by
      rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨huzx.symm, fun h => hnotx (h ▸ huwa)⟩
    have hzx_notNu : zx ∉ (G.neighborFinset u).erase wa := fun h => hnotx ((G.mem_neighborFinset u zx).mp (Finset.mem_erase.mp h).2)
    have hwx_deg : G'.degree wx = 1 := by
      have h1 : G'.degree wx = G.degree wx - 1 :=
        (hdec.2.1 wx (Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset u wx).mpr huwx⟩)).2
      omega
    have hzx_deg : G'.degree zx = G.degree zx := hdec.2.2.2.1 zx hzx_ns hzx_notNu hzx_ne_za
    refine ⟨(mem_deleteVerts_edgeFinset G S _).mpr ⟨mem_edgeFinset.mpr hwxzx, fun t ht => by
      rcases Sym2.mem_iff.mp ht with rfl | rfl <;> assumption⟩, ?_⟩
    unfold edgePenF; simp [hwx2, hwx_deg, hzx_deg]
  have hsb := hsurv_edge huwb hab.symm hwb2 huzb hNwb hnotb
  have hsc := hsurv_edge huwc hac.symm hwc2 huzc hNwc hnotc
  have hne_bc : s(wb, zb) ≠ s(wc, zc) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hbc h1
    · exact hnotc (h1 ▸ huwb)
  have hdel_eq : (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgePenF G e) =
      penF 2 (G.degree za) + 3 * penF 4 2 + penF 4 (G.degree y) := by
    rw [hdec.1, hwa2, hu4, hNu',
        Finset.sum_insert (by simp [hab, hac, hay]),
        Finset.sum_insert (by simp [hbc, hby]),
        Finset.sum_pair hcy, hwa2, hwb2, hwc2]
    ring
  have heq := deltaModHarmonic_sub_card_eq G hM
  simp only [Finset.card_singleton, Nat.cast_one] at heq
  have hnn : (0 : ℚ) ≤ ((Finset.univ.filter (fun v : V =>
      v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) / 2 :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hrho_bound : ∀ E_ex : Finset (Sym2 V),
      (∑ x ∈ Finset.univ.filter (fun x => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
        rhoCharge G S E_ex x) ≤ (if G.degree za = 2 then (0 : ℚ) else 1 / 20) + 1 / 20 := by
    intro E_ex
    calc (∑ x ∈ Finset.univ.filter (fun x => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
            rhoCharge G S E_ex x)
        ≤ ∑ x ∈ insert za ((G.neighborFinset u).erase wa), rhoCharge G S E_ex x :=
          Finset.sum_le_sum_of_subset_of_nonneg hdec.2.2.2.2 fun x _ _ => rhoCharge_nonneg G hdeg S E_ex x
      _ = rhoCharge G S E_ex za +
          (rhoCharge G S E_ex wb + (rhoCharge G S E_ex wc + rhoCharge G S E_ex y)) := by
          rw [Finset.sum_insert (fun h => hnota ((G.mem_neighborFinset u za).mp (Finset.mem_erase.mp h).2))]
          have her : (G.neighborFinset u).erase wa = {wb, wc, y} := by
            rw [hNu']; ext t; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
              · exact absurd rfl hne
              · left; rfl
              · right; left; rfl
              · right; right; rfl
            · rintro (rfl | rfl | rfl)
              · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
              · exact ⟨hac.symm, Or.inr (Or.inr (Or.inl rfl))⟩
              · exact ⟨hay.symm, Or.inr (Or.inr (Or.inr rfl))⟩
          rw [her, Finset.sum_insert (by simp [hbc, hby]), Finset.sum_pair hcy]
      _ ≤ (if G.degree za = 2 then (0 : ℚ) else 1 / 20) + (0 + (0 + 1 / 20)) := by
          have hwb_d' : (deleteVerts G S).degree wb = G.degree wb - 1 :=
            (hdec.2.1 wb (Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset u wb).mpr huwb⟩)).2
          have hwb_d : (deleteVerts G S).degree wb = 1 := by omega
          have hwc_d' : (deleteVerts G S).degree wc = G.degree wc - 1 :=
            (hdec.2.1 wc (Finset.mem_erase.mpr ⟨hac.symm, (G.mem_neighborFinset u wc).mpr huwc⟩)).2
          have hwc_d : (deleteVerts G S).degree wc = 1 := by omega
          have hy_d : (deleteVerts G S).degree y = G.degree y - 1 :=
            (hdec.2.1 y (Finset.mem_erase.mpr ⟨hay.symm, (G.mem_neighborFinset u y).mpr huy⟩)).2
          have hza_d : (deleteVerts G S).degree za = G.degree za - 1 := hdec.2.2.1.2
          have hza2 : 2 ≤ G.degree za := hge2 za (degree_pos_of_adj G ((G.mem_neighborFinset wa za).mp (by rw [hNwa]; simp)).symm)
          have hle_wb := rhoCharge_noleaf_le G hdeg hge2 hk3 hk4 S E_ex (x := wb) (by omega) (by omega)
          have hle_wc := rhoCharge_noleaf_le G hdeg hge2 hk3 hk4 S E_ex (x := wc) (by omega) (by omega)
          have hle_y := rhoCharge_noleaf_le G hdeg hge2 hk3 hk4 S E_ex (x := y) (by omega) (by omega)
          have hle_za := rhoCharge_noleaf_le G hdeg hge2 hk3 hk4 S E_ex (x := za) (by omega) (by omega)
          have h1 : noleafRhoBound (G.degree wb) ((deleteVerts G S).degree wb) 3 4 = 0 := by simp [hwb2, hwb_d, noleafRhoBound, noleafRhoBound840]
          have h2 : noleafRhoBound (G.degree wc) ((deleteVerts G S).degree wc) 3 4 = 0 := by simp [hwc2, hwc_d, noleafRhoBound, noleafRhoBound840]
          have h3 : noleafRhoBound (G.degree y) ((deleteVerts G S).degree y) 3 4 ≤ 1 / 20 := by
            have hy4 := hdeg y
            have hcas : (G.degree y = 3 ∧ (deleteVerts G S).degree y = 2) ∨ (G.degree y = 4 ∧ (deleteVerts G S).degree y = 3) := by omega
            rcases hcas with ⟨a, b⟩ | ⟨a, b⟩ <;> norm_num [a, b, noleafRhoBound, noleafRhoBound840]
          have h4 : noleafRhoBound (G.degree za) ((deleteVerts G S).degree za) 3 4 ≤ if G.degree za = 2 then (0 : ℚ) else 1 / 20 := by
            have hza4 := hdeg za
            have hcas : (G.degree za = 2 ∧ (deleteVerts G S).degree za = 1) ∨ (G.degree za = 3 ∧ (deleteVerts G S).degree za = 2) ∨
                (G.degree za = 4 ∧ (deleteVerts G S).degree za = 3) := by omega
            rcases hcas with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> norm_num [a, b, noleafRhoBound, noleafRhoBound840]
          linarith
      _ = (if G.degree za = 2 then (0 : ℚ) else 1 / 20) + 1 / 20 := by ring
  by_cases hza2 : G.degree za = 2
  · have hwaza : G.Adj wa za := (G.mem_neighborFinset wa za).mp (by rw [hNwa]; simp)
    have hcq : ((G.neighborFinset za).erase wa).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset za wa).mpr hwaza.symm), card_neighborFinset_eq_degree, hza2]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcq
    have hqmem : q ∈ (G.neighborFinset za).erase wa := by rw [hq_eq]; simp
    have hq_wa : q ≠ wa := (Finset.mem_erase.mp hqmem).1
    have hzaq : G.Adj za q := (G.mem_neighborFinset za q).mp (Finset.mem_erase.mp hqmem).2
    have hq_u : q ≠ u := fun h => hnota (h ▸ hzaq).symm
    have hq_ns : q ∉ S := by rw [hS]; simp [hq_u, hq_wa]
    have hq_wb : q ≠ wb := fun h => by
      have h1 : za ∈ G.neighborFinset wb := (G.mem_neighborFinset wb za).mpr (h ▸ hzaq.symm)
      rw [hNwb] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact huza rfl
      · exact hnotwin wa wb hab hwa2 hwb2 (by rw [hNwa, hNwb])
    have hq_wc : q ≠ wc := fun h => by
      have h1 : za ∈ G.neighborFinset wc := (G.mem_neighborFinset wc za).mpr (h ▸ hzaq.symm)
      rw [hNwc] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact huza rfl
      · exact hnotwin wa wc hac hwa2 hwc2 (by rw [hNwa, hNwc])
    have hsq_mem : s(za, q) ∈ G'.edgeFinset := (mem_deleteVerts_edgeFinset G S _).mpr
      ⟨mem_edgeFinset.mpr hzaq, fun t ht => by rcases Sym2.mem_iff.mp ht with rfl | rfl; exact hdec.2.2.1.1; exact hq_ns⟩
    have hne_qb : s(za, q) ≠ s(wb, zb) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hnota (h1 ▸ huwb)
      · exact hq_wb h2
    have hne_qc : s(za, q) ≠ s(wc, zc) := by
      intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hnota (h1 ▸ huwc)
      · exact hq_wc h2
    have hsq_drop : edgePenF G s(za, q) - edgePenF G' s(za, q) ≤ -(49 / 840 : ℚ) := by
      have hza_d' : G'.degree za = G.degree za - 1 := hdec.2.2.1.2
      have hza_d : G'.degree za = 1 := by omega
      unfold edgePenF; simp only [Sym2.lift_mk, hza2, hza_d]
      by_cases hqy : q = y
      · have hqd : G'.degree q = G.degree q - 1 := by
          rw [hqy]; exact (hdec.2.1 y (Finset.mem_erase.mpr ⟨hay.symm, (G.mem_neighborFinset u y).mpr huy⟩)).2
        have hq3 : 3 ≤ G.degree q := hqy ▸ hy3
        have hq4 := hdeg q
        rw [hqd]
        interval_cases (G.degree q) <;> norm_num [penF, modW]
      · have hq_notNu : q ∉ (G.neighborFinset u).erase wa := by
          intro h; have h1 := (Finset.mem_erase.mp h).2
          rw [hNu'] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl | rfl
          · exact hq_wa rfl
          · exact hq_wb rfl
          · exact hq_wc rfl
          · exact hqy rfl
        have hqd : G'.degree q = G.degree q := hdec.2.2.2.1 q hq_ns hq_notNu hzaq.ne.symm
        have hq2 := hge2 q (degree_pos_of_adj G hzaq.symm)
        have hq4 := hdeg q
        rw [hqd]
        interval_cases (G.degree q) <;> norm_num [penF, modW]
    set E_ex : Finset (Sym2 V) := {s(za, q), s(wb, zb), s(wc, zc)}
    have hE_ex_sub : E_ex ⊆ G'.edgeFinset := by
      intro e he; simp only [E_ex, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> first | exact hsq_mem | exact hsb.1 | exact hsc.1
    have hpen := totalPenalty_sub_le_of_edgeRho G hdeg S E_ex hE_ex_sub
    have hEx_le : (∑ e ∈ E_ex, (edgePenF G e - edgePenF G' e)) ≤
        -(49 / 840 : ℚ) + (penF 2 (G.degree zb) - penF 1 (G.degree zb)) +
          (penF 2 (G.degree zc) - penF 1 (G.degree zc)) := by
      simp only [E_ex, Finset.sum_insert (by simp [hne_qb, hne_qc] : s(za, q) ∉ ({s(wb, zb), s(wc, zc)} : Finset (Sym2 V))),
        Finset.sum_pair hne_bc, hsb.2, hsc.2]
      linarith
    have hrho := hrho_bound E_ex
    have hp22 : penF 2 2 = 0 := by norm_num [penF, modW]
    simp only [hza2, ↓reduceIte, hp22, zero_add] at hdel_eq hrho ⊢
    linarith
  · set E_ex : Finset (Sym2 V) := {s(wb, zb), s(wc, zc)}
    have hE_ex_sub : E_ex ⊆ G'.edgeFinset := by
      intro e he; simp only [E_ex, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> first | exact hsb.1 | exact hsc.1
    have hpen := totalPenalty_sub_le_of_edgeRho G hdeg S E_ex hE_ex_sub
    have hEx_eq : (∑ e ∈ E_ex, (edgePenF G e - edgePenF G' e)) =
        (penF 2 (G.degree zb) - penF 1 (G.degree zb)) + (penF 2 (G.degree zc) - penF 1 (G.degree zc)) := by
      simp only [E_ex, Finset.sum_pair hne_bc, hsb.2, hsc.2]
    have hrho := hrho_bound E_ex
    simp only [hza2, ↓reduceIte] at hrho ⊢
    linarith

/-- Step 2.5: Degree-4 vertex `u` with exactly three degree-2 neighbors (no leaves, no deg-2 tri, no twins). -/
lemma step_phase2_5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (hnotri : ∀ v x y : V, G.degree v = 2 → G.neighborFinset v = {x, y} → ¬ G.Adj x y)
    (hnotwin : ∀ w₁ w₂ : V, w₁ ≠ w₂ → G.degree w₁ = 2 → G.degree w₂ = 2 →
      G.neighborFinset w₁ ≠ G.neighborFinset w₂)
    {u : V} (hu4 : G.degree u = 4) (hk2 : deg2Count G u = 3) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  set W₂ := (G.neighborFinset u).filter (fun v => G.degree v = 2)
  have hk2' : W₂.card = 3 := hk2
  obtain ⟨w₁, w₂, w₃, h12, h13, h23, hW2⟩ := exists_triple_of_card_three hk2'
  have hrem_card : ((G.neighborFinset u) \ W₂).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => G.degree v = 2) (G.neighborFinset u))
    change (G.neighborFinset u \ W₂).card + W₂.card = (G.neighborFinset u).card at h
    rw [card_neighborFinset_eq_degree, hu4, hk2'] at h; omega
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hy_mem : y ∈ G.neighborFinset u \ W₂ := by rw [hy_eq]; simp
  have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (Finset.mem_sdiff.mp hy_mem).1
  have hy_ne2 : G.degree y ≠ 2 := fun h => (Finset.mem_sdiff.mp hy_mem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy_mem).1, h⟩)
  have hy3 : 3 ≤ G.degree y := by have := hge2 y (degree_pos_of_adj G huy.symm); omega
  have hNu : G.neighborFinset u = {w₁, w₂, w₃, y} := by
    have hu_eq : G.neighborFinset u = W₂ ∪ (G.neighborFinset u \ W₂) :=
      (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    rw [hu_eq, hy_eq, hW2]; ext t; simp
  have hy_ne : w₁ ≠ y ∧ w₂ ≠ y ∧ w₃ ≠ y := by
    have h1 : w₁ ∈ W₂ := by rw [hW2]; simp
    have h2 : w₂ ∈ W₂ := by rw [hW2]; simp
    have h3 : w₃ ∈ W₂ := by rw [hW2]; simp
    have hny : y ∉ W₂ := (Finset.mem_sdiff.mp hy_mem).2
    exact ⟨fun h => hny (h ▸ h1), fun h => hny (h ▸ h2), fun h => hny (h ▸ h3)⟩
  have hw_other : ∀ w ∈ W₂, G.degree w = 2 ∧ ∃ z : V, u ≠ z ∧ G.neighborFinset w = {u, z} ∧ ¬ G.Adj u z := by
    intro w hw
    have hw2 : G.degree w = 2 := (Finset.mem_filter.mp hw).2
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_filter.mp hw).1
    have hc : ((G.neighborFinset w).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr huw.symm), card_neighborFinset_eq_degree, hw2]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hzmem : z ∈ (G.neighborFinset w).erase u := by rw [hz]; simp
    have hNw : G.neighborFinset w = {u, z} := by
      rw [← Finset.insert_erase ((G.mem_neighborFinset w u).mpr huw.symm), hz]
    exact ⟨hw2, z, (Finset.mem_erase.mp hzmem).1.symm, hNw, hnotri w u z hw2 hNw⟩
  obtain ⟨hw1, z₁, huz1, hNw1, hnot1⟩ := hw_other w₁ (by rw [hW2]; simp)
  obtain ⟨hw2, z₂, huz2, hNw2, hnot2⟩ := hw_other w₂ (by rw [hW2]; simp)
  obtain ⟨hw3, z₃, huz3, hNw3, hnot3⟩ := hw_other w₃ (by rw [hW2]; simp)
  have hNu2 : G.neighborFinset u = {w₂, w₁, w₃, y} := by rw [hNu, Finset.insert_comm w₁ w₂]
  have hNu3 : G.neighborFinset u = {w₃, w₁, w₂, y} := by
    rw [hNu, Finset.insert_comm w₂ w₃, Finset.insert_comm w₁ w₃]
  have b1 := step_phase2_5_edge_bound G hdeg hge2 hnotwin hu4 huy hy3 hNu h12 h13 h23 hy_ne.1 hy_ne.2.1 hy_ne.2.2 hw1 hw2 hw3 huz1 hNw1 hnot1 huz2 hNw2 hnot2 huz3 hNw3 hnot3
  have b2 := step_phase2_5_edge_bound G hdeg hge2 hnotwin hu4 huy hy3 hNu2 h12.symm h23 h13 hy_ne.2.1 hy_ne.1 hy_ne.2.2 hw2 hw1 hw3 huz2 hNw2 hnot2 huz1 hNw1 hnot1 huz3 hNw3 hnot3
  have b3 := step_phase2_5_edge_bound G hdeg hge2 hnotwin hu4 huy hy3 hNu3 h13.symm h23.symm h12 hy_ne.2.2 hy_ne.1 hy_ne.2.1 hw3 hw1 hw2 huz3 hNw3 hnot3 huz1 hNw1 hnot1 huz2 hNw2 hnot2
  have hz_ge : ∀ {z : V}, 2 ≤ G.degree z → G.degree z ≤ 4 →
      (175 / 840 : ℚ) ≤ 2 * (penF 1 (G.degree z) - penF 2 (G.degree z)) +
        (if G.degree z = 2 then (49 / 840 : ℚ) else -penF 2 (G.degree z) - 1 / 20) := by
    intro z hz2 hz4; interval_cases (G.degree z) <;> norm_num [penF, modW]
  have hz1 := hz_ge (hge2 z₁ (degree_pos_of_adj G ((G.mem_neighborFinset w₁ z₁).mp (by rw [hNw1]; simp)).symm)) (hdeg z₁)
  have hz2 := hz_ge (hge2 z₂ (degree_pos_of_adj G ((G.mem_neighborFinset w₂ z₂).mp (by rw [hNw2]; simp)).symm)) (hdeg z₂)
  have hz3 := hz_ge (hge2 z₃ (degree_pos_of_adj G ((G.mem_neighborFinset w₃ z₃).mp (by rw [hNw3]; simp)).symm)) (hdeg z₃)
  have hy_bound : 3 * (3 * penF 4 2 + penF 4 (G.degree y) + 1 / 20) ≤ 3 * (175 / 840 : ℚ) := by
    have hy4 := hdeg y; interval_cases (G.degree y) <;> norm_num [penF, modW]
  have hsum_nn : (0 : ℚ) ≤
      (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₁)})) - 1) +
      (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₂)})) - 1) +
      (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₃)})) - 1) := by linarith
  by_cases h1 : (1 : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₁)}))
  · exact ⟨{s(u, w₁)}, isEdgeMatching_singleton G ((G.mem_neighborFinset u w₁).mp (by rw [hNu]; simp)), by simp, by simpa⟩
  · by_cases h2 : (1 : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, w₂)}))
    · exact ⟨{s(u, w₂)}, isEdgeMatching_singleton G ((G.mem_neighborFinset u w₂).mp (by rw [hNu]; simp)), by simp, by simpa⟩
    · exact ⟨{s(u, w₃)}, isEdgeMatching_singleton G ((G.mem_neighborFinset u w₃).mp (by rw [hNu]; simp)), by simp, by rw [Finset.card_singleton, Nat.cast_one]; linarith⟩

/-- Step 2.6: Degree-3 vertex `u` with all three neighbors of degree `2` (no leaves, no deg-2 tri,
no twins, and every degree-4 vertex has `deg2Count ≤ 2`). -/
lemma step_phase2_6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (hnotri : ∀ v x y : V, G.degree v = 2 → G.neighborFinset v = {x, y} → ¬ G.Adj x y)
    (hnotwin : ∀ w₁ w₂ : V, w₁ ≠ w₂ → G.degree w₁ = 2 → G.degree w₂ = 2 →
      G.neighborFinset w₁ ≠ G.neighborFinset w₂)
    (hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ 2)
    {u : V} (hu3 : G.degree u = 3) (hk2 : deg2Count G u = 3) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hall2 : ∀ w ∈ G.neighborFinset u, G.degree w = 2 := by
    have hsub := Finset.filter_subset (fun v => G.degree v = 2) (G.neighborFinset u)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hu3]; exact hk2.ge)
    intro w hw; rw [← heq] at hw; exact (Finset.mem_filter.mp hw).2
  have hcard : (G.neighborFinset u).card = 3 := by rw [card_neighborFinset_eq_degree, hu3]
  obtain ⟨w₁, w₂, w₃, h12, h13, h23, hNu⟩ := exists_triple_of_card_three hcard
  have hw_other : ∀ w ∈ G.neighborFinset u, ∃ z : V, u ≠ z ∧ G.neighborFinset w = {u, z} ∧ ¬ G.Adj u z := by
    intro w hw
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hw2 := hall2 w hw
    have hc : ((G.neighborFinset w).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr huw.symm), card_neighborFinset_eq_degree, hw2]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hzmem : z ∈ (G.neighborFinset w).erase u := by rw [hz]; simp
    have hNw : G.neighborFinset w = {u, z} := by
      rw [← Finset.insert_erase ((G.mem_neighborFinset w u).mpr huw.symm), hz]
    exact ⟨z, (Finset.mem_erase.mp hzmem).1.symm, hNw, hnotri w u z hw2 hNw⟩
  obtain ⟨z₁, huz1, hNw1, hnot1⟩ := hw_other w₁ (by rw [hNu]; simp)
  obtain ⟨z₂, huz2, hNw2, hnot2⟩ := hw_other w₂ (by rw [hNu]; simp)
  obtain ⟨z₃, huz3, hNw3, hnot3⟩ := hw_other w₃ (by rw [hNu]; simp)
  have huw1 : G.Adj u w₁ := (G.mem_neighborFinset u w₁).mp (by rw [hNu]; simp)
  have huw2 : G.Adj u w₂ := (G.mem_neighborFinset u w₂).mp (by rw [hNu]; simp)
  have huw3 : G.Adj u w₃ := (G.mem_neighborFinset u w₃).mp (by rw [hNu]; simp)
  have hw1 : G.degree w₁ = 2 := hall2 w₁ (by rw [hNu]; simp)
  have hw2 : G.degree w₂ = 2 := hall2 w₂ (by rw [hNu]; simp)
  have hw3 : G.degree w₃ = 2 := hall2 w₃ (by rw [hNu]; simp)
  have hM := isEdgeMatching_singleton G huw1
  refine ⟨{s(u, w₁)}, hM, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  set S := matchingVerts ({s(u, w₁)} : Finset (Sym2 V))
  set G' := deleteVerts G S
  have hS : S = {u, w₁} := matchingVerts_singleton u w₁
  have hdec := deleteVerts_deg2_edge_decomp G huw1 hNw1 huz1 hnot1
  have hsurv_edge : ∀ {wx zx : V}, G.Adj u wx → wx ≠ w₁ → G.degree wx = 2 →
      u ≠ zx → G.neighborFinset wx = {u, zx} → ¬ G.Adj u zx →
      s(wx, zx) ∈ G'.edgeFinset ∧
        edgePenF G s(wx, zx) - edgePenF G' s(wx, zx) ≤ -(1 / 12 : ℚ) := by
    intro wx zx huwx hne hwx2 huzx hNwx hnotx
    have hwxzx : G.Adj wx zx := (G.mem_neighborFinset wx zx).mp (by rw [hNwx]; simp)
    have hzx_ne_z1 : zx ≠ z₁ := fun h => hnotwin wx w₁ hne hwx2 hw1 (by rw [hNwx, hNw1, h])
    have hwx_ns : wx ∉ S := by rw [hS]; simp [huwx.ne.symm, hne]
    have hzx_ns : zx ∉ S := by
      rw [hS]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨huzx.symm, fun h => hnotx (h ▸ huw1)⟩
    have hzx_notNu : zx ∉ (G.neighborFinset u).erase w₁ := fun h => hnotx ((G.mem_neighborFinset u zx).mp (Finset.mem_erase.mp h).2)
    have hwx_deg : G'.degree wx = 1 := by
      have h1 : G'.degree wx = G.degree wx - 1 :=
        (hdec.2.1 wx (Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset u wx).mpr huwx⟩)).2
      omega
    have hzx_deg : G'.degree zx = G.degree zx := hdec.2.2.2.1 zx hzx_ns hzx_notNu hzx_ne_z1
    refine ⟨(mem_deleteVerts_edgeFinset G S _).mpr ⟨mem_edgeFinset.mpr hwxzx, fun t ht => by
      rcases Sym2.mem_iff.mp ht with rfl | rfl <;> assumption⟩, ?_⟩
    unfold edgePenF; simp only [Sym2.lift_mk, hwx2, hwx_deg, hzx_deg]
    have hzx2 := hge2 zx (degree_pos_of_adj G hwxzx.symm); have hzx4 := hdeg zx
    interval_cases (G.degree zx) <;> norm_num [penF, modW]
  have hs2 := hsurv_edge huw2 h12.symm hw2 huz2 hNw2 hnot2
  have hs3 := hsurv_edge huw3 h13.symm hw3 huz3 hNw3 hnot3
  have hne23 : s(w₂, z₂) ≠ s(w₃, z₃) := by
    intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h23 h1
    · exact hnot3 (h1 ▸ huw2)
  set E_ex : Finset (Sym2 V) := {s(w₂, z₂), s(w₃, z₃)}
  have hE_ex_sub : E_ex ⊆ G'.edgeFinset := by
    intro e he; simp only [E_ex, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> first | exact hs2.1 | exact hs3.1
  have hpen := totalPenalty_sub_le_of_edgeRho G hdeg S E_ex hE_ex_sub
  have heq := deltaModHarmonic_sub_card_eq G hM
  simp only [Finset.card_singleton, Nat.cast_one] at heq
  have hnn : (0 : ℚ) ≤ ((Finset.univ.filter (fun v : V =>
      v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) / 2 :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have hdel_eq : (∑ e ∈ G.edgeFinset \ G'.edgeFinset, edgePenF G e) = penF 2 (G.degree z₁) + 3 * penF 3 2 := by
    rw [hdec.1, hw1, hu3]
    have h1 : (∑ v ∈ G.neighborFinset u, penF 3 (G.degree v)) = ∑ _v ∈ G.neighborFinset u, penF 3 2 :=
      Finset.sum_congr rfl fun v hv => by rw [hall2 v hv]
    rw [h1, Finset.sum_const, nsmul_eq_mul, hcard]; ring
  have hEx_le : (∑ e ∈ E_ex, (edgePenF G e - edgePenF G' e)) ≤ -(1 / 6 : ℚ) := by
    simp only [E_ex, Finset.sum_pair hne23]; linarith [hs2.2, hs3.2]
  have hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 3 := fun v hv => by
    unfold deg2Count; exact (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hv])
  have hrho_le : (∑ x ∈ Finset.univ.filter (fun x => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
      rhoCharge G S E_ex x) ≤ noleafRhoBound (G.degree z₁) (G.degree z₁ - 1) 3 2 := by
    calc (∑ x ∈ Finset.univ.filter (fun x => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
            rhoCharge G S E_ex x)
        ≤ ∑ x ∈ insert z₁ ((G.neighborFinset u).erase w₁), rhoCharge G S E_ex x :=
          Finset.sum_le_sum_of_subset_of_nonneg hdec.2.2.2.2 fun x _ _ => rhoCharge_nonneg G hdeg S E_ex x
      _ = rhoCharge G S E_ex z₁ + ∑ x ∈ (G.neighborFinset u).erase w₁, rhoCharge G S E_ex x :=
          Finset.sum_insert fun h => hnot1 ((G.mem_neighborFinset u z₁).mp (Finset.mem_erase.mp h).2)
      _ ≤ noleafRhoBound (G.degree z₁) (G.degree z₁ - 1) 3 2 + 0 := by
          have hz1_2 := hge2 z₁ (degree_pos_of_adj G ((G.mem_neighborFinset w₁ z₁).mp (by rw [hNw1]; simp)).symm)
          have hz1_d : (deleteVerts G S).degree z₁ = G.degree z₁ - 1 := hdec.2.2.1.2
          have hle1 := rhoCharge_noleaf_le G hdeg hge2 hk3 hk4 S E_ex (x := z₁) (by omega) (by omega)
          rw [hz1_d] at hle1
          have hrem0 : (∑ x ∈ (G.neighborFinset u).erase w₁, rhoCharge G S E_ex x) ≤ 0 := by
            refine Finset.sum_nonpos fun x hx => ?_
            have hx2 := hall2 x (Finset.mem_erase.mp hx).2
            have hxd' : (deleteVerts G S).degree x = G.degree x - 1 := (hdec.2.1 x hx).2
            have hxd : (deleteVerts G S).degree x = 1 := by omega
            have hle := rhoCharge_noleaf_le G hdeg hge2 hk3 hk4 S E_ex (x := x) (by omega) (by omega)
            simpa [hx2, hxd, noleafRhoBound, noleafRhoBound840] using hle
          linarith
      _ = noleafRhoBound (G.degree z₁) (G.degree z₁ - 1) 3 2 := add_zero _
  have hz1_2 := hge2 z₁ (degree_pos_of_adj G ((G.mem_neighborFinset w₁ z₁).mp (by rw [hNw1]; simp)).symm)
  have hz1_4 := hdeg z₁
  have hnum : penF 2 (G.degree z₁) + 3 * penF 3 2 + noleafRhoBound (G.degree z₁) (G.degree z₁ - 1) 3 2 ≤ 1 / 6 := by
    interval_cases (G.degree z₁) <;> norm_num [penF, modW, noleafRhoBound, noleafRhoBound840]
  linarith

/-- Budget table for Step 2.7 (`840 * B27`). -/
def B27 (d : ℕ) : ℤ := if d = 2 then 70 else if d = 3 then 42 else 47

/-- Helper for Step 2.7 Subcase C1: `N(z_a) = {w_a, y}` (`deg z_a = 2`), `M₀ = {s(y, z_a), s(u, w_b)}` isolates `w_a`. -/
lemma step_phase2_7_subcaseC1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 2)
    (hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ 2)
    {u y wa wb za : V} (hu3 : G.degree u = 3) (huy : G.Adj u y) (hy3 : 3 ≤ G.degree y)
    (hab : wa ≠ wb) (hay : wa ≠ y) (hby : wb ≠ y)
    (hNu' : G.neighborFinset u = {wa, wb, y}) (hwa2 : G.degree wa = 2) (hwb2 : G.degree wb = 2)
    (hNwa : G.neighborFinset wa = {u, za}) (hza_u : za ≠ u) (hza_wb : za ≠ wb)
    (hNza : G.neighborFinset za = {wa, y}) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hB_nn : ∀ d : Fin 5, 2 ≤ d.1 → 0 ≤ B27 d.1 := by decide
  have hB_in : ∀ a b : Fin 5, 2 ≤ a.1 → 2 ≤ b.1 → penF840 a.1 b.1 ≤ B27 a.1 + B27 b.1 := by decide
  have hB_drop : ∀ ds dt tp : Fin 5, 2 ≤ ds.1 → 2 ≤ dt.1 → 1 ≤ tp.1 → tp.1 < dt.1 →
      ((dt.1 - tp.1 : ℕ) : ℤ) * penF840 ds.1 dt.1 + noleafRhoBound840 dt.1 tp.1 2 2 ≤
        ((dt.1 - tp.1 : ℕ) : ℤ) * B27 ds.1 := by decide
  have hBpos : ∀ v : V, 0 < G.degree v → (0 : ℚ) ≤ (B27 (G.degree v) : ℚ) / 840 := fun v hv => by
    have := hB_nn ⟨G.degree v, by have := hdeg v; omega⟩ (hge2 v hv)
    have hq : (0 : ℚ) ≤ (B27 (G.degree v) : ℚ) := by exact_mod_cast this
    linarith
  have huwa : G.Adj u wa := (G.mem_neighborFinset u wa).mp (by rw [hNu']; simp)
  have huwb : G.Adj u wb := (G.mem_neighborFinset u wb).mp (by rw [hNu']; simp)
  have hwaza : G.Adj wa za := (G.mem_neighborFinset wa za).mp (by rw [hNwa]; simp)
  have hyza : G.Adj y za := ((G.mem_neighborFinset za y).mp (by rw [hNza]; simp)).symm
  have hza2 : G.degree za = 2 := by
    rw [← card_neighborFinset_eq_degree, hNza, Finset.card_pair hay]
  have hM := isEdgeMatching_pair G hyza huwb huy.ne.symm hby.symm hza_u hza_wb
  refine ⟨{s(y, za), s(u, wb)}, hM, by simp, ?_⟩
  set S := matchingVerts ({s(y, za), s(u, wb)} : Finset (Sym2 V))
  have hS : S = {y, za, u, wb} := matchingVerts_pair y za u wb
  have hwa_ns : wa ∉ S := by rw [hS]; simp [hay, hwaza.ne, huwa.ne.symm, hab]
  have hwa_0 : (deleteVerts G S).degree wa = 0 := by
    rw [deleteVerts_degree_of_not_mem G S hwa_ns, hNwa, hS]
    have hsub : ({u, za} : Finset V) ∩ {y, za, u, wb} = {u, za} :=
      Finset.inter_eq_left.mpr (by simp [Finset.insert_subset_iff])
    rw [hsub, Finset.card_pair hza_u.symm, hwa2]
  set E₀ : Finset (Sym2 V) := {s(y, za), s(u, wb), s(u, y)}
  have hE₀_sub : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) := by
    intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun t ht => by
        rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp⟩
  refine deltaModHarmonic_ge_of_noleaf_budget G hdeg hge2 hk3 hk4 B27 hB_nn hB_in hB_drop
    hM {wa} (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨hwa_ns, by omega, hwa_0⟩)
    E₀ hE₀_sub ?_
  have hn1 : s(y, za) ∉ ({s(u, wb), s(u, y)} : Finset (Sym2 V)) := by
    simp [huy.ne.symm, hby.symm, hza_u]
  have hn2 : s(u, wb) ≠ s(u, y) := by simp [hby, huy.ne]
  have hE₀_sum : (∑ e ∈ E₀, edgePenF G e) = penF (G.degree y) 2 + penF 3 2 + penF 3 (G.degree y) := by
    simp only [E₀, Finset.sum_insert hn1, Finset.sum_pair hn2]
    unfold edgePenF; simp [hu3, hwb2, hza2]; ring
  have hI₀_sum : (∑ x ∈ ({wa} : Finset V), ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) =
      penF 3 2 + penF 2 2 := by
    rw [Finset.sum_singleton, hNwa, hS]
    have hsub : ({u, za} : Finset V) ∩ {y, za, u, wb} = {u, za} :=
      Finset.inter_eq_left.mpr (by simp [Finset.insert_subset_iff])
    rw [hsub, Finset.sum_pair hza_u.symm, hu3, hza2, hwa2]
  have hS_sum : (∑ s ∈ S,
      (((G.neighborFinset s).filter (fun t => t ∉ ({wa} : Finset V) ∧ s(s, t) ∉ E₀)).card : ℚ) *
        ((B27 (G.degree s) : ℚ) / 840)) ≤
      ((G.degree y - 2 : ℕ) : ℚ) * ((B27 (G.degree y) : ℚ) / 840) +
      (1 : ℚ) * ((B27 2 : ℚ) / 840) := by
    rw [hS, Finset.sum_insert (by simp [hyza.ne, huy.ne.symm, hby.symm]),
        Finset.sum_insert (by simp [hza_u, hza_wb]), Finset.sum_pair huwb.ne]
    have hcy : ((G.neighborFinset y).filter (fun t => t ∉ ({wa} : Finset V) ∧ s(y, t) ∉ E₀)).card ≤ G.degree y - 2 := by
      have h1 := Finset.card_le_card (show (G.neighborFinset y).filter (fun t => t ∉ ({wa} : Finset V) ∧ s(y, t) ∉ E₀) ⊆
          ((G.neighborFinset y).erase za).erase u from fun t ht =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]),
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h]; simp [E₀]),
            (Finset.mem_filter.mp ht).1⟩⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hza_u.symm, (G.mem_neighborFinset y u).mpr huy.symm⟩),
          Finset.card_erase_of_mem ((G.mem_neighborFinset y za).mpr hyza), card_neighborFinset_eq_degree] at h1
      omega
    have hcza : ((G.neighborFinset za).filter (fun t => t ∉ ({wa} : Finset V) ∧ s(za, t) ∉ E₀)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
      rw [hNza] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · simp
      · intro h; exact h.2 (by rw [Sym2.eq_swap]; simp [E₀])
    have hcu : ((G.neighborFinset u).filter (fun t => t ∉ ({wa} : Finset V) ∧ s(u, t) ∉ E₀)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
      rw [hNu'] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · simp
      · intro h; exact h.2 (by simp [E₀])
      · intro h; exact h.2 (by simp [E₀])
    have hcwb : ((G.neighborFinset wb).filter (fun t => t ∉ ({wa} : Finset V) ∧ s(wb, t) ∉ E₀)).card ≤ 1 := by
      have h1 := Finset.card_le_card (show (G.neighborFinset wb).filter (fun t => t ∉ ({wa} : Finset V) ∧ s(wb, t) ∉ E₀) ⊆
          (G.neighborFinset wb).erase u from fun t ht =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset wb u).mpr huwb.symm), card_neighborFinset_eq_degree, hwb2] at h1
      exact h1
    rw [hcza, hcu, hwb2]; simp only [Nat.cast_zero, zero_mul, zero_add]
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcy) (hBpos y (by omega))
    have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcwb) (hwb2 ▸ hBpos wb (by omega))
    push_cast at h2
    linarith
  rw [hE₀_sum, hI₀_sum, Finset.card_singleton, Nat.cast_one]
  have hy4 := hdeg y
  rw [penF_eq_div840 (by omega) hy4 (by omega) (by omega),
      penF_eq_div840 (by omega) (by omega) (by omega) hy4,
      penF_eq_div840 (by omega) (by omega) (by omega) (by omega)]
  have hdec : ∀ dy : Fin 5, 3 ≤ dy.1 →
      penF840 dy.1 2 + 2 * penF840 3 2 + penF840 3 dy.1 + penF840 2 2 +
        ((dy.1 - 2 : ℕ) : ℤ) * B27 dy.1 + B27 2 ≤ 420 := by decide
  have hq : (penF840 (G.degree y) 2 : ℚ) + 2 * (penF840 3 2 : ℚ) + (penF840 3 (G.degree y) : ℚ) +
      (penF840 2 2 : ℚ) + ((G.degree y - 2 : ℕ) : ℚ) * (B27 (G.degree y) : ℚ) + (B27 2 : ℚ) ≤ 420 := by
    exact_mod_cast hdec ⟨G.degree y, by omega⟩ hy3
  have hp22 : penF 2 2 = (penF840 2 2 : ℚ) / 840 := penF_eq_div840 (by omega) (by omega) (by omega) (by omega)
  linarith

/-- Helper for Step 2.7 Subcase C2: `((N(z₁).erase w₁).erase y) = {x}`, `M₀ = {s(u, y), s(z₁, x)}` isolates `w₁`. -/
lemma step_phase2_7_subcaseC2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 2)
    (hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ 2)
    {u y w₁ w₂ z₁ x : V} (hu3 : G.degree u = 3) (huy : G.Adj u y) (hy3 : 3 ≤ G.degree y)
    (hNu : G.neighborFinset u = {w₁, w₂, y}) (hw1 : G.degree w₁ = 2)
    (hwy1 : w₁ ≠ y) (huz1 : u ≠ z₁) (hNw1 : G.neighborFinset w₁ = {u, z₁})
    (hnot1 : ¬ G.Adj u z₁) (huw1 : G.Adj u w₁) (hw1z1 : G.Adj w₁ z₁)
    (hz1_ne_y : z₁ ≠ y) (hA1x : ((G.neighborFinset z₁).erase w₁).erase y = {x}) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hB_nn : ∀ d : Fin 5, 2 ≤ d.1 → 0 ≤ B27 d.1 := by decide
  have hB_in : ∀ a b : Fin 5, 2 ≤ a.1 → 2 ≤ b.1 → penF840 a.1 b.1 ≤ B27 a.1 + B27 b.1 := by decide
  have hB_drop : ∀ ds dt tp : Fin 5, 2 ≤ ds.1 → 2 ≤ dt.1 → 1 ≤ tp.1 → tp.1 < dt.1 →
      ((dt.1 - tp.1 : ℕ) : ℤ) * penF840 ds.1 dt.1 + noleafRhoBound840 dt.1 tp.1 2 2 ≤
        ((dt.1 - tp.1 : ℕ) : ℤ) * B27 ds.1 := by decide
  have hBpos : ∀ v : V, 0 < G.degree v → (0 : ℚ) ≤ (B27 (G.degree v) : ℚ) / 840 := fun v hv => by
    have := hB_nn ⟨G.degree v, by have := hdeg v; omega⟩ (hge2 v hv)
    have hq : (0 : ℚ) ≤ (B27 (G.degree v) : ℚ) := by exact_mod_cast this
    linarith
  have hxA1 : x ∈ ((G.neighborFinset z₁).erase w₁).erase y := by rw [hA1x]; simp
  have hx_y : x ≠ y := (Finset.mem_erase.mp hxA1).1
  have hx_w1 : x ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hxA1).2).1
  have hz1x : G.Adj z₁ x := (G.mem_neighborFinset z₁ x).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hxA1).2).2
  have hx_u : x ≠ u := fun h => hnot1 (h ▸ hz1x).symm
  have hM := isEdgeMatching_pair G huy hz1x huz1 hx_u.symm hz1_ne_y.symm hx_y.symm
  refine ⟨{s(u, y), s(z₁, x)}, hM, by simp, ?_⟩
  set S := matchingVerts ({s(u, y), s(z₁, x)} : Finset (Sym2 V))
  have hS : S = {u, y, z₁, x} := matchingVerts_pair u y z₁ x
  have hw1_ns : w₁ ∉ S := by rw [hS]; simp [huw1.ne.symm, hwy1, hw1z1.ne, hx_w1.symm]
  have hw1_0 : (deleteVerts G S).degree w₁ = 0 := by
    rw [deleteVerts_degree_of_not_mem G S hw1_ns, hNw1, hS]
    have hsub : ({u, z₁} : Finset V) ∩ {u, y, z₁, x} = {u, z₁} := Finset.inter_eq_left.mpr (by simp)
    rw [hsub, Finset.card_pair huz1, hw1]
  have hNz1_sub : G.neighborFinset z₁ ⊆ {w₁, y, x} := by
    intro t ht; by_contra hnt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
    have : t ∈ ((G.neighborFinset z₁).erase w₁).erase y := Finset.mem_erase.mpr ⟨hnt.2.1, Finset.mem_erase.mpr ⟨hnt.1, ht⟩⟩
    rw [hA1x] at this; exact hnt.2.2 (Finset.mem_singleton.mp this)
  have hx2 := hge2 x (degree_pos_of_adj G hz1x.symm); have hx4 := hdeg x; have hy4 := hdeg y
  by_cases hyz1 : G.Adj y z₁
  · have hNz1 : G.neighborFinset z₁ = {w₁, y, x} := Finset.eq_of_subset_of_card_le hNz1_sub (by
      have hsub2 : ({w₁, y, x} : Finset V) ⊆ G.neighborFinset z₁ := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with h | h | h <;> rw [h]
        · exact (G.mem_neighborFinset z₁ w₁).mpr hw1z1.symm
        · exact (G.mem_neighborFinset z₁ y).mpr hyz1.symm
        · exact (G.mem_neighborFinset z₁ x).mpr hz1x
      exact Finset.card_le_card hsub2)
    have hz1_3 : G.degree z₁ = 3 := by
      rw [← card_neighborFinset_eq_degree, hNz1,
          Finset.card_insert_of_notMem (by simp [hwy1, hx_w1.symm]), Finset.card_pair hx_y.symm]
    set E₀ : Finset (Sym2 V) := {s(u, y), s(z₁, x), s(y, z₁)}
    have hE₀_sub : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) := by
      intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun t ht => by
          rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp⟩
    refine deltaModHarmonic_ge_of_noleaf_budget G hdeg hge2 hk3 hk4 B27 hB_nn hB_in hB_drop
      hM {w₁} (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact ⟨hw1_ns, by omega, hw1_0⟩)
      E₀ hE₀_sub ?_
    have hn1 : s(u, y) ∉ ({s(z₁, x), s(y, z₁)} : Finset (Sym2 V)) := by
      simp [huz1, hx_u.symm, huy.ne]
    have hn2 : s(z₁, x) ≠ s(y, z₁) := by simp [hz1_ne_y, hx_y]
    have hE₀_sum : (∑ e ∈ E₀, edgePenF G e) =
        penF 3 (G.degree y) + penF 3 (G.degree x) + penF (G.degree y) 3 := by
      simp only [E₀, Finset.sum_insert hn1, Finset.sum_pair hn2]
      unfold edgePenF; simp [hu3, hz1_3]; ring
    have hI₀_sum : (∑ t ∈ ({w₁} : Finset V), ∑ s ∈ G.neighborFinset t ∩ S, penF (G.degree s) (G.degree t)) =
        penF 3 2 + penF 3 2 := by
      rw [Finset.sum_singleton, hNw1, hS]
      have h1 : ({u, z₁} : Finset V) ∩ {u, y, z₁, x} = {u, z₁} := Finset.inter_eq_left.mpr (by simp)
      rw [h1, Finset.sum_pair huz1, hu3, hz1_3, hw1]
    have hS_sum : (∑ s ∈ S,
        (((G.neighborFinset s).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(s, t) ∉ E₀)).card : ℚ) *
          ((B27 (G.degree s) : ℚ) / 840)) ≤
        (1 : ℚ) * ((B27 3 : ℚ) / 840) +
        ((G.degree y - 2 : ℕ) : ℚ) * ((B27 (G.degree y) : ℚ) / 840) +
        ((G.degree x - 1 : ℕ) : ℚ) * ((B27 (G.degree x) : ℚ) / 840) := by
      rw [hS, Finset.sum_insert (by simp [huy.ne, huz1, hx_u.symm]),
          Finset.sum_insert (by simp [hz1_ne_y.symm, hx_y.symm]), Finset.sum_pair hz1x.ne]
      have hcu : ((G.neighborFinset u).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(u, t) ∉ E₀)).card ≤ 1 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset u).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(u, t) ∉ E₀) ⊆ {w₂} from
          fun t ht => by
            have hf := Finset.mem_filter.mp ht; have h2 := hf.1
            rw [hNu] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
            rcases h2 with rfl | rfl | rfl
            · exact absurd (by simp) hf.2.1
            · rfl
            · exact absurd (by simp [E₀]) hf.2.2)
        exact h1.trans (by simp)
      have hcy : ((G.neighborFinset y).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(y, t) ∉ E₀)).card ≤ G.degree y - 2 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset y).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(y, t) ∉ E₀) ⊆
            ((G.neighborFinset y).erase u).erase z₁ from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h]; simp [E₀]),
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]),
              (Finset.mem_filter.mp ht).1⟩⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huz1.symm, (G.mem_neighborFinset y z₁).mpr hyz1⟩),
            Finset.card_erase_of_mem ((G.mem_neighborFinset y u).mpr huy.symm), card_neighborFinset_eq_degree] at h1; omega
      have hcz1 : ((G.neighborFinset z₁).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(z₁, t) ∉ E₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
        rw [hNz1] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · simp
        · intro h; exact h.2 (by rw [Sym2.eq_swap]; simp [E₀])
        · intro h; exact h.2 (by simp [E₀])
      have hcx : ((G.neighborFinset x).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(x, t) ∉ E₀)).card ≤ G.degree x - 1 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset x).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(x, t) ∉ E₀) ⊆
            (G.neighborFinset x).erase z₁ from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x z₁).mpr hz1x.symm), card_neighborFinset_eq_degree] at h1; exact h1
      rw [hcz1, hu3]; simp only [Nat.cast_zero, zero_mul, zero_add]
      have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcu) (hu3 ▸ hBpos u (by omega))
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcy) (hBpos y (by omega))
      have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcx) (hBpos x (by omega))
      linarith
    rw [hE₀_sum, hI₀_sum, Finset.card_singleton, Nat.cast_one, penF_symm (G.degree y) 3]
    rw [penF_eq_div840 (by omega) (by omega) (by omega) hy4,
        penF_eq_div840 (by omega) (by omega) (by omega) hx4,
        penF_eq_div840 (by omega) (by omega) (by omega) (by omega)]
    have hdec : ∀ dy dx : Fin 5, 3 ≤ dy.1 → 2 ≤ dx.1 →
        2 * penF840 3 dy.1 + penF840 3 dx.1 + 2 * penF840 3 2 +
          B27 3 + ((dy.1 - 2 : ℕ) : ℤ) * B27 dy.1 + ((dx.1 - 1 : ℕ) : ℤ) * B27 dx.1 ≤ 420 := by decide
    have hq : 2 * (penF840 3 (G.degree y) : ℚ) + (penF840 3 (G.degree x) : ℚ) + 2 * (penF840 3 2 : ℚ) +
        (B27 3 : ℚ) + ((G.degree y - 2 : ℕ) : ℚ) * (B27 (G.degree y) : ℚ) +
        ((G.degree x - 1 : ℕ) : ℚ) * (B27 (G.degree x) : ℚ) ≤ 420 := by
      exact_mod_cast hdec ⟨G.degree y, by omega⟩ ⟨G.degree x, by omega⟩ hy3 hx2
    linarith
  · have hNz1 : G.neighborFinset z₁ = {w₁, x} := Finset.eq_of_subset_of_card_le
      (by intro t ht; have h1 := hNz1_sub ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
          rcases h1 with h | h | h
          · left; exact h
          · rw [h] at ht; exact absurd ((G.mem_neighborFinset z₁ y).mp ht).symm hyz1
          · right; exact h)
      (by rw [card_neighborFinset_eq_degree, Finset.card_pair hx_w1.symm]
          exact hge2 z₁ (degree_pos_of_adj G hw1z1.symm))
    have hz1_2 : G.degree z₁ = 2 := by
      rw [← card_neighborFinset_eq_degree, hNz1, Finset.card_pair hx_w1.symm]
    set E₀ : Finset (Sym2 V) := {s(u, y), s(z₁, x)}
    have hE₀_sub : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) := by
      intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun t ht => by
          rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp⟩
    refine deltaModHarmonic_ge_of_noleaf_budget G hdeg hge2 hk3 hk4 B27 hB_nn hB_in hB_drop
      hM {w₁} (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact ⟨hw1_ns, by omega, hw1_0⟩)
      E₀ hE₀_sub ?_
    have hn1 : s(u, y) ≠ s(z₁, x) := by simp [huz1, hx_u.symm]
    have hE₀_sum : (∑ e ∈ E₀, edgePenF G e) = penF 3 (G.degree y) + penF 2 (G.degree x) := by
      simp only [E₀, Finset.sum_pair hn1]; unfold edgePenF; simp [hu3, hz1_2]
    have hI₀_sum : (∑ t ∈ ({w₁} : Finset V), ∑ s ∈ G.neighborFinset t ∩ S, penF (G.degree s) (G.degree t)) =
        penF 3 2 + penF 2 2 := by
      rw [Finset.sum_singleton, hNw1, hS]
      have h1 : ({u, z₁} : Finset V) ∩ {u, y, z₁, x} = {u, z₁} := Finset.inter_eq_left.mpr (by simp)
      rw [h1, Finset.sum_pair huz1, hu3, hz1_2, hw1]
    have hS_sum : (∑ s ∈ S,
        (((G.neighborFinset s).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(s, t) ∉ E₀)).card : ℚ) *
          ((B27 (G.degree s) : ℚ) / 840)) ≤
        (1 : ℚ) * ((B27 3 : ℚ) / 840) +
        ((G.degree y - 1 : ℕ) : ℚ) * ((B27 (G.degree y) : ℚ) / 840) +
        ((G.degree x - 1 : ℕ) : ℚ) * ((B27 (G.degree x) : ℚ) / 840) := by
      rw [hS, Finset.sum_insert (by simp [huy.ne, huz1, hx_u.symm]),
          Finset.sum_insert (by simp [hz1_ne_y.symm, hx_y.symm]), Finset.sum_pair hz1x.ne]
      have hcu : ((G.neighborFinset u).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(u, t) ∉ E₀)).card ≤ 1 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset u).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(u, t) ∉ E₀) ⊆ {w₂} from
          fun t ht => by
            have hf := Finset.mem_filter.mp ht; have h2 := hf.1
            rw [hNu] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢
            rcases h2 with rfl | rfl | rfl
            · exact absurd (by simp) hf.2.1
            · rfl
            · exact absurd (by simp [E₀]) hf.2.2)
        exact h1.trans (by simp)
      have hcy : ((G.neighborFinset y).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(y, t) ∉ E₀)).card ≤ G.degree y - 1 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset y).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(y, t) ∉ E₀) ⊆
            (G.neighborFinset y).erase u from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y u).mpr huy.symm), card_neighborFinset_eq_degree] at h1; exact h1
      have hcz1 : ((G.neighborFinset z₁).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(z₁, t) ∉ E₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
        rw [hNz1] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · simp
        · intro h; exact h.2 (by simp [E₀])
      have hcx : ((G.neighborFinset x).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(x, t) ∉ E₀)).card ≤ G.degree x - 1 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset x).filter (fun t => t ∉ ({w₁} : Finset V) ∧ s(x, t) ∉ E₀) ⊆
            (G.neighborFinset x).erase z₁ from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x z₁).mpr hz1x.symm), card_neighborFinset_eq_degree] at h1; exact h1
      rw [hcz1, hu3]; simp only [Nat.cast_zero, zero_mul, zero_add]
      have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcu) (hu3 ▸ hBpos u (by omega))
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcy) (hBpos y (by omega))
      have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcx) (hBpos x (by omega))
      linarith
    rw [hE₀_sum, hI₀_sum, Finset.card_singleton, Nat.cast_one]
    rw [penF_eq_div840 (by omega) (by omega) (by omega) hy4,
        penF_eq_div840 (by omega) (by omega) (by omega) hx4,
        penF_eq_div840 (by omega) (by omega) (by omega) (by omega)]
    have hp22 : penF 2 2 = (penF840 2 2 : ℚ) / 840 := penF_eq_div840 (by omega) (by omega) (by omega) (by omega)
    have hdec : ∀ dy dx : Fin 5, 3 ≤ dy.1 → 2 ≤ dx.1 →
        penF840 3 dy.1 + penF840 2 dx.1 + penF840 3 2 + penF840 2 2 +
          B27 3 + ((dy.1 - 1 : ℕ) : ℤ) * B27 dy.1 + ((dx.1 - 1 : ℕ) : ℤ) * B27 dx.1 ≤ 420 := by decide
    have hq : (penF840 3 (G.degree y) : ℚ) + (penF840 2 (G.degree x) : ℚ) + (penF840 3 2 : ℚ) +
        (penF840 2 2 : ℚ) + (B27 3 : ℚ) + ((G.degree y - 1 : ℕ) : ℚ) * (B27 (G.degree y) : ℚ) +
        ((G.degree x - 1 : ℕ) : ℚ) * (B27 (G.degree x) : ℚ) ≤ 420 := by
      exact_mod_cast hdec ⟨G.degree y, by omega⟩ ⟨G.degree x, by omega⟩ hy3 hx2
    linarith

/-- Step 2.7: Degree-3 vertex `u` with exactly two degree-2 neighbors (no leaves, no deg-2 tri,
no twins, `deg2Count ≤ 2` on all degree-3 and degree-4 vertices). -/
lemma step_phase2_7 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (hnotri : ∀ v x y : V, G.degree v = 2 → G.neighborFinset v = {x, y} → ¬ G.Adj x y)
    (hnotwin : ∀ w₁ w₂ : V, w₁ ≠ w₂ → G.degree w₁ = 2 → G.degree w₂ = 2 →
      G.neighborFinset w₁ ≠ G.neighborFinset w₂)
    (hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 2)
    (hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ 2)
    {u : V} (hu3 : G.degree u = 3) (hk2 : deg2Count G u = 2) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  set W₂ := (G.neighborFinset u).filter (fun v => G.degree v = 2)
  have hk2' : W₂.card = 2 := hk2
  obtain ⟨w₁, w₂, hw12, hW2⟩ := exists_pair_of_card_two hk2'
  have hrem_card : ((G.neighborFinset u) \ W₂).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => G.degree v = 2) (G.neighborFinset u))
    change (G.neighborFinset u \ W₂).card + W₂.card = (G.neighborFinset u).card at h
    rw [card_neighborFinset_eq_degree, hu3, hk2'] at h; omega
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hy_mem : y ∈ G.neighborFinset u \ W₂ := by rw [hy_eq]; simp
  have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (Finset.mem_sdiff.mp hy_mem).1
  have hy_ne2 : G.degree y ≠ 2 := fun h => (Finset.mem_sdiff.mp hy_mem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy_mem).1, h⟩)
  have hy3 : 3 ≤ G.degree y := by have := hge2 y (degree_pos_of_adj G huy.symm); omega
  have hNu : G.neighborFinset u = {w₁, w₂, y} := by
    have hu_eq : G.neighborFinset u = W₂ ∪ (G.neighborFinset u \ W₂) :=
      (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    rw [hu_eq, hy_eq, hW2]; ext t; simp
  have hwy : w₁ ≠ y ∧ w₂ ≠ y := by
    have hny : y ∉ W₂ := (Finset.mem_sdiff.mp hy_mem).2
    exact ⟨fun h => hny (h ▸ (by rw [hW2]; simp)), fun h => hny (h ▸ (by rw [hW2]; simp))⟩
  have hw_other : ∀ w ∈ W₂, G.degree w = 2 ∧ ∃ z : V, u ≠ z ∧ G.neighborFinset w = {u, z} ∧ ¬ G.Adj u z := by
    intro w hw
    have hw2 : G.degree w = 2 := (Finset.mem_filter.mp hw).2
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_filter.mp hw).1
    have hc : ((G.neighborFinset w).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr huw.symm), card_neighborFinset_eq_degree, hw2]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hzmem : z ∈ (G.neighborFinset w).erase u := by rw [hz]; simp
    have hNw : G.neighborFinset w = {u, z} := by
      rw [← Finset.insert_erase ((G.mem_neighborFinset w u).mpr huw.symm), hz]
    exact ⟨hw2, z, (Finset.mem_erase.mp hzmem).1.symm, hNw, hnotri w u z hw2 hNw⟩
  obtain ⟨hw1, z₁, huz1, hNw1, hnot1⟩ := hw_other w₁ (by rw [hW2]; simp)
  obtain ⟨hw2, z₂, huz2, hNw2, hnot2⟩ := hw_other w₂ (by rw [hW2]; simp)
  have huw1 : G.Adj u w₁ := (G.mem_neighborFinset u w₁).mp (by rw [hNu]; simp)
  have huw2 : G.Adj u w₂ := (G.mem_neighborFinset u w₂).mp (by rw [hNu]; simp)
  have hw1z1 : G.Adj w₁ z₁ := (G.mem_neighborFinset w₁ z₁).mp (by rw [hNw1]; simp)
  have hw2z2 : G.Adj w₂ z₂ := (G.mem_neighborFinset w₂ z₂).mp (by rw [hNw2]; simp)
  have hz12 : z₁ ≠ z₂ := fun h => hnotwin w₁ w₂ hw12 hw1 hw2 (by rw [hNw1, hNw2, h])
  have hz1_ne : z₁ ≠ u ∧ z₁ ≠ y ∧ z₁ ≠ w₁ ∧ z₁ ≠ w₂ :=
    ⟨huz1.symm, fun h => hnot1 (h ▸ huy), hw1z1.ne.symm, fun h => hnot1 (h ▸ huw2)⟩
  have hz2_ne : z₂ ≠ u ∧ z₂ ≠ y ∧ z₂ ≠ w₁ ∧ z₂ ≠ w₂ :=
    ⟨huz2.symm, fun h => hnot2 (h ▸ huy), fun h => hnot2 (h ▸ huw1), hw2z2.ne.symm⟩
  have hB_nn : ∀ d : Fin 5, 2 ≤ d.1 → 0 ≤ B27 d.1 := by decide
  have hB_in : ∀ a b : Fin 5, 2 ≤ a.1 → 2 ≤ b.1 → penF840 a.1 b.1 ≤ B27 a.1 + B27 b.1 := by decide
  have hB_drop : ∀ ds dt tp : Fin 5, 2 ≤ ds.1 → 2 ≤ dt.1 → 1 ≤ tp.1 → tp.1 < dt.1 →
      ((dt.1 - tp.1 : ℕ) : ℤ) * penF840 ds.1 dt.1 + noleafRhoBound840 dt.1 tp.1 2 2 ≤
        ((dt.1 - tp.1 : ℕ) : ℤ) * B27 ds.1 := by decide
  have hBpos : ∀ v : V, 0 < G.degree v → (0 : ℚ) ≤ (B27 (G.degree v) : ℚ) / 840 := fun v hv => by
    have := hB_nn ⟨G.degree v, by have := hdeg v; omega⟩ (hge2 v hv)
    have hq : (0 : ℚ) ≤ (B27 (G.degree v) : ℚ) := by exact_mod_cast this
    linarith
  by_cases hAz12 : G.Adj z₁ z₂
  · -- Subcase A: z₁ adj z₂ → M₀ = {s(u, y), s(z₁, z₂)} isolates {w₁, w₂}!
    have hM := isEdgeMatching_pair G huy hAz12 hz1_ne.1.symm hz2_ne.1.symm hz1_ne.2.1.symm hz2_ne.2.1.symm
    refine ⟨{s(u, y), s(z₁, z₂)}, hM, by simp, ?_⟩
    set S := matchingVerts ({s(u, y), s(z₁, z₂)} : Finset (Sym2 V))
    have hS : S = {u, y, z₁, z₂} := matchingVerts_pair u y z₁ z₂
    have hw1_ns : w₁ ∉ S := by rw [hS]; simp [huw1.ne.symm, hwy.1, hz1_ne.2.2.1.symm, hz2_ne.2.2.1.symm]
    have hw2_ns : w₂ ∉ S := by rw [hS]; simp [huw2.ne.symm, hwy.2, hz1_ne.2.2.2.symm, hz2_ne.2.2.2.symm]
    have hw1_0 : (deleteVerts G S).degree w₁ = 0 := by
      rw [deleteVerts_degree_of_not_mem G S hw1_ns, hNw1, hS]
      have hsub : ({u, z₁} : Finset V) ∩ {u, y, z₁, z₂} = {u, z₁} := Finset.inter_eq_left.mpr (by simp)
      rw [hsub, Finset.card_pair huz1, hw1]
    have hw2_0 : (deleteVerts G S).degree w₂ = 0 := by
      rw [deleteVerts_degree_of_not_mem G S hw2_ns, hNw2, hS]
      have hsub : ({u, z₂} : Finset V) ∩ {u, y, z₁, z₂} = {u, z₂} := Finset.inter_eq_left.mpr (by simp)
      rw [hsub, Finset.card_pair huz2, hw2]
    set E₀ : Finset (Sym2 V) := {s(u, y), s(z₁, z₂)}
    have hE₀_sub : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) := by
      intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun t ht => by
          rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp⟩
    refine deltaModHarmonic_ge_of_noleaf_budget G hdeg hge2 hk3 hk4 B27 hB_nn hB_in hB_drop
      hM {w₁, w₂} (fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨hw1_ns, by omega, hw1_0⟩
        · exact ⟨hw2_ns, by omega, hw2_0⟩) E₀ hE₀_sub ?_
    have he12 : s(u, y) ≠ s(z₁, z₂) := by simp [hz1_ne.1.symm, hz2_ne.1.symm]
    have hE₀_sum : (∑ e ∈ E₀, edgePenF G e) = penF 3 (G.degree y) + penF (G.degree z₁) (G.degree z₂) := by
      simp only [E₀, Finset.sum_pair he12]; unfold edgePenF; simp [hu3]
    have hI₀_sum : (∑ x ∈ ({w₁, w₂} : Finset V), ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) =
        (penF 3 2 + penF (G.degree z₁) 2) + (penF 3 2 + penF (G.degree z₂) 2) := by
      rw [Finset.sum_pair hw12, hNw1, hNw2, hS]
      have h1 : ({u, z₁} : Finset V) ∩ {u, y, z₁, z₂} = {u, z₁} := Finset.inter_eq_left.mpr (by simp)
      have h2 : ({u, z₂} : Finset V) ∩ {u, y, z₁, z₂} = {u, z₂} := Finset.inter_eq_left.mpr (by simp)
      rw [h1, h2, Finset.sum_pair huz1, Finset.sum_pair huz2, hu3, hw1, hw2]
    have hS_sum : (∑ s ∈ S,
        (((G.neighborFinset s).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(s, t) ∉ E₀)).card : ℚ) *
          ((B27 (G.degree s) : ℚ) / 840)) ≤
        ((G.degree y - 1 : ℕ) : ℚ) * ((B27 (G.degree y) : ℚ) / 840) +
        ((G.degree z₁ - 2 : ℕ) : ℚ) * ((B27 (G.degree z₁) : ℚ) / 840) +
        ((G.degree z₂ - 2 : ℕ) : ℚ) * ((B27 (G.degree z₂) : ℚ) / 840) := by
      rw [hS, Finset.sum_insert (by simp [huy.ne, hz1_ne.1.symm, hz2_ne.1.symm]),
          Finset.sum_insert (by simp [hz1_ne.2.1.symm, hz2_ne.2.1.symm]), Finset.sum_pair hz12]
      have hcu : ((G.neighborFinset u).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(u, t) ∉ E₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
        rw [hNu] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> simp [E₀]
      have hcy : ((G.neighborFinset y).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(y, t) ∉ E₀)).card ≤ G.degree y - 1 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset y).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(y, t) ∉ E₀) ⊆
            (G.neighborFinset y).erase u from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y u).mpr huy.symm), card_neighborFinset_eq_degree] at h1; exact h1
      have hcz1 : ((G.neighborFinset z₁).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₁, t) ∉ E₀)).card ≤ G.degree z₁ - 2 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset z₁).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₁, t) ∉ E₀) ⊆
            ((G.neighborFinset z₁).erase w₁).erase z₂ from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h]; simp [E₀]),
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.1 (by simp [h]), (Finset.mem_filter.mp ht).1⟩⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz2_ne.2.2.1, (G.mem_neighborFinset z₁ z₂).mpr hAz12⟩),
            Finset.card_erase_of_mem ((G.mem_neighborFinset z₁ w₁).mpr hw1z1.symm), card_neighborFinset_eq_degree] at h1; omega
      have hcz2 : ((G.neighborFinset z₂).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₂, t) ∉ E₀)).card ≤ G.degree z₂ - 2 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset z₂).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₂, t) ∉ E₀) ⊆
            ((G.neighborFinset z₂).erase w₂).erase z₁ from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]),
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.1 (by simp [h]), (Finset.mem_filter.mp ht).1⟩⟩)
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz1_ne.2.2.2, (G.mem_neighborFinset z₂ z₁).mpr hAz12.symm⟩),
            Finset.card_erase_of_mem ((G.mem_neighborFinset z₂ w₂).mpr hw2z2.symm), card_neighborFinset_eq_degree] at h1; omega
      rw [hcu]; simp only [Nat.cast_zero, zero_mul, zero_add]
      have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcy) (hBpos y (by omega))
      have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcz1) (hBpos z₁ (degree_pos_of_adj G hw1z1.symm))
      have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcz2) (hBpos z₂ (degree_pos_of_adj G hw2z2.symm))
      linarith
    rw [hE₀_sum, hI₀_sum, Finset.card_pair hw12]
    have hz1_2 := hge2 z₁ (degree_pos_of_adj G hw1z1.symm)
    have hz2_2 := hge2 z₂ (degree_pos_of_adj G hw2z2.symm)
    have hy4 := hdeg y; have hz1_4 := hdeg z₁; have hz2_4 := hdeg z₂
    rw [penF_eq_div840 (by omega) (by omega) (by omega) hy4,
        penF_eq_div840 (by omega) hz1_4 (by omega) hz2_4,
        penF_eq_div840 (by omega) (by omega) (by omega) (by omega),
        penF_eq_div840 (by omega) hz1_4 (by omega) (by omega),
        penF_eq_div840 (by omega) hz2_4 (by omega) (by omega)]
    have hdec_y : ∀ dy : Fin 5, 3 ≤ dy.1 →
        penF840 3 dy.1 + ((dy.1 - 1 : ℕ) : ℤ) * B27 dy.1 ≤ 146 := by decide
    have hdec_z : ∀ dz1 dz2 : Fin 5, 2 ≤ dz1.1 → 2 ≤ dz2.1 →
        penF840 dz1.1 dz2.1 + penF840 dz1.1 2 + penF840 dz2.1 2 +
          ((dz1.1 - 2 : ℕ) : ℤ) * B27 dz1.1 + ((dz2.1 - 2 : ℕ) : ℤ) * B27 dz2.1 ≤ 652 := by decide
    have hp32 : (penF840 3 2 : ℚ) = 21 := by norm_num [penF840, modW840]
    have hqy : (penF840 3 (G.degree y) : ℚ) + ((G.degree y - 1 : ℕ) : ℚ) * (B27 (G.degree y) : ℚ) ≤ 146 := by
      exact_mod_cast hdec_y ⟨G.degree y, by omega⟩ hy3
    have hqz : (penF840 (G.degree z₁) (G.degree z₂) : ℚ) + (penF840 (G.degree z₁) 2 : ℚ) +
        (penF840 (G.degree z₂) 2 : ℚ) + ((G.degree z₁ - 2 : ℕ) : ℚ) * (B27 (G.degree z₁) : ℚ) +
        ((G.degree z₂ - 2 : ℕ) : ℚ) * (B27 (G.degree z₂) : ℚ) ≤ 652 := by
      exact_mod_cast hdec_z ⟨G.degree z₁, by omega⟩ ⟨G.degree z₂, by omega⟩ hz1_2 hz2_2
    push_cast; linarith
  · -- ¬ G.Adj z₁ z₂. Look at A₁ = (N(z₁)\{w₁})\{y} and A₂ = (N(z₂)\{w₂})\{y}!
    set A₁ := ((G.neighborFinset z₁).erase w₁).erase y
    set A₂ := ((G.neighborFinset z₂).erase w₂).erase y
    by_cases hA1 : A₁ = ∅
    · have hNz1_sub : G.neighborFinset z₁ ⊆ {w₁, y} := by
        intro t ht; by_contra hnt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
        have : t ∈ A₁ := Finset.mem_erase.mpr ⟨hnt.2, Finset.mem_erase.mpr ⟨hnt.1, ht⟩⟩
        rw [hA1] at this; exact Finset.notMem_empty t this
      have hNz1 : G.neighborFinset z₁ = {w₁, y} := Finset.eq_of_subset_of_card_le hNz1_sub (by
        rw [card_neighborFinset_eq_degree, Finset.card_pair hwy.1]
        exact hge2 z₁ (degree_pos_of_adj G hw1z1.symm))
      exact step_phase2_7_subcaseC1 G hdeg hge2 hk3 hk4 hu3 huy hy3 hw12 hwy.1 hwy.2 hNu hw1 hw2 hNw1 hz1_ne.1 hz1_ne.2.2.2 hNz1
    · by_cases hA2 : A₂ = ∅
      · have hNz2_sub : G.neighborFinset z₂ ⊆ {w₂, y} := by
          intro t ht; by_contra hnt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnt
          have : t ∈ A₂ := Finset.mem_erase.mpr ⟨hnt.2, Finset.mem_erase.mpr ⟨hnt.1, ht⟩⟩
          rw [hA2] at this; exact Finset.notMem_empty t this
        have hNz2 : G.neighborFinset z₂ = {w₂, y} := Finset.eq_of_subset_of_card_le hNz2_sub (by
          rw [card_neighborFinset_eq_degree, Finset.card_pair hwy.2]
          exact hge2 z₂ (degree_pos_of_adj G hw2z2.symm))
        exact step_phase2_7_subcaseC1 G hdeg hge2 hk3 hk4 hu3 huy hy3 hw12.symm hwy.2 hwy.1
          (by rw [hNu, Finset.insert_comm w₁ w₂]) hw2 hw1 hNw2 hz2_ne.1 hz2_ne.2.2.1 hNz2
      · rcases exists_distinct_pair_or_eq_singleton (Finset.nonempty_iff_ne_empty.mpr hA1)
            (Finset.nonempty_iff_ne_empty.mpr hA2) with
          ⟨z₁', hz1p, z₂', hz2p, hz12p⟩ | ⟨x, hA1x, _⟩
        · -- Subcase B: M₀ = {s(u, y), s(z₁, z₁'), s(z₂, z₂')} isolates {w₁, w₂}!
          have hz1p_y : z₁' ≠ y := (Finset.mem_erase.mp hz1p).1
          have hz1p_w1 : z₁' ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz1p).2).1
          have hz1z1p : G.Adj z₁ z₁' := (G.mem_neighborFinset z₁ z₁').mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz1p).2).2
          have hz2p_y : z₂' ≠ y := (Finset.mem_erase.mp hz2p).1
          have hz2p_w2 : z₂' ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz2p).2).1
          have hz2z2p : G.Adj z₂ z₂' := (G.mem_neighborFinset z₂ z₂').mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz2p).2).2
          have hz1p_u : z₁' ≠ u := fun h => hnot1 (h ▸ hz1z1p).symm
          have hz1p_z2 : z₁' ≠ z₂ := fun h => hAz12 (h ▸ hz1z1p)
          have hz1p_w2 : z₁' ≠ w₂ := fun h => by
            have h1 : z₁ ∈ G.neighborFinset w₂ := (G.mem_neighborFinset w₂ z₁).mpr (h ▸ hz1z1p.symm)
            rw [hNw2] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact hz1_ne.1 rfl
            · exact hz12 rfl
          have hz2p_u : z₂' ≠ u := fun h => hnot2 (h ▸ hz2z2p).symm
          have hz2p_z1 : z₂' ≠ z₁ := fun h => hAz12 (h ▸ hz2z2p).symm
          have hz2p_w1 : z₂' ≠ w₁ := fun h => by
            have h1 : z₂ ∈ G.neighborFinset w₁ := (G.mem_neighborFinset w₁ z₂).mpr (h ▸ hz2z2p.symm)
            rw [hNw1] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with rfl | rfl
            · exact hz2_ne.1 rfl
            · exact hz12.symm rfl
          have hM := isEdgeMatching_triple G huy hz1z1p hz2z2p
            ⟨hz1_ne.1.symm, hz1p_u.symm, hz1_ne.2.1.symm, hz1p_y.symm⟩
            ⟨hz2_ne.1.symm, hz2p_u.symm, hz2_ne.2.1.symm, hz2p_y.symm⟩
            ⟨hz12, hz2p_z1.symm, hz1p_z2, hz12p⟩
          refine ⟨{s(u, y), s(z₁, z₁'), s(z₂, z₂')}, hM, by simp, ?_⟩
          set S := matchingVerts ({s(u, y), s(z₁, z₁'), s(z₂, z₂')} : Finset (Sym2 V))
          have hS : S = {u, y, z₁, z₁', z₂, z₂'} := matchingVerts_triple u y z₁ z₁' z₂ z₂'
          have hw1_ns : w₁ ∉ S := by rw [hS]; simp [huw1.ne.symm, hwy.1, hz1_ne.2.2.1.symm, hz1p_w1.symm, hz2_ne.2.2.1.symm, hz2p_w1.symm]
          have hw2_ns : w₂ ∉ S := by rw [hS]; simp [huw2.ne.symm, hwy.2, hz1_ne.2.2.2.symm, hz1p_w2.symm, hz2_ne.2.2.2.symm, hz2p_w2.symm]
          have hw1_0 : (deleteVerts G S).degree w₁ = 0 := by
            rw [deleteVerts_degree_of_not_mem G S hw1_ns, hNw1, hS]
            have hsub : ({u, z₁} : Finset V) ∩ {u, y, z₁, z₁', z₂, z₂'} = {u, z₁} := Finset.inter_eq_left.mpr (by simp)
            rw [hsub, Finset.card_pair huz1, hw1]
          have hw2_0 : (deleteVerts G S).degree w₂ = 0 := by
            rw [deleteVerts_degree_of_not_mem G S hw2_ns, hNw2, hS]
            have hsub : ({u, z₂} : Finset V) ∩ {u, y, z₁, z₁', z₂, z₂'} = {u, z₂} := Finset.inter_eq_left.mpr (by simp)
            rw [hsub, Finset.card_pair huz2, hw2]
          set E₀ : Finset (Sym2 V) := {s(u, y), s(z₁, z₁'), s(z₂, z₂')}
          have hE₀_sub : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) := by
            intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;>
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun t ht => by
                rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp⟩
          refine deltaModHarmonic_ge_of_noleaf_budget G hdeg hge2 hk3 hk4 B27 hB_nn hB_in hB_drop
            hM {w₁, w₂} (fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ⟨hw1_ns, by omega, hw1_0⟩
              · exact ⟨hw2_ns, by omega, hw2_0⟩) E₀ hE₀_sub ?_
          have hn1 : s(u, y) ∉ ({s(z₁, z₁'), s(z₂, z₂')} : Finset (Sym2 V)) := by
            simp [hz1_ne.1.symm, hz1p_u.symm, hz2_ne.1.symm, hz2p_u.symm]
          have hn2 : s(z₁, z₁') ≠ s(z₂, z₂') := by simp [hz12, hz2p_z1.symm]
          have hE₀_sum : (∑ e ∈ E₀, edgePenF G e) =
              penF 3 (G.degree y) + penF (G.degree z₁) (G.degree z₁') + penF (G.degree z₂) (G.degree z₂') := by
            simp only [E₀, Finset.sum_insert hn1, Finset.sum_pair hn2]; unfold edgePenF; simp [hu3]; ring
          have hI₀_sum : (∑ x ∈ ({w₁, w₂} : Finset V), ∑ s ∈ G.neighborFinset x ∩ S, penF (G.degree s) (G.degree x)) =
              (penF 3 2 + penF (G.degree z₁) 2) + (penF 3 2 + penF (G.degree z₂) 2) := by
            rw [Finset.sum_pair hw12, hNw1, hNw2, hS]
            have h1 : ({u, z₁} : Finset V) ∩ {u, y, z₁, z₁', z₂, z₂'} = {u, z₁} := Finset.inter_eq_left.mpr (by simp)
            have h2 : ({u, z₂} : Finset V) ∩ {u, y, z₁, z₁', z₂, z₂'} = {u, z₂} := Finset.inter_eq_left.mpr (by simp)
            rw [h1, h2, Finset.sum_pair huz1, Finset.sum_pair huz2, hu3, hw1, hw2]
          have hS_sum : (∑ s ∈ S,
              (((G.neighborFinset s).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(s, t) ∉ E₀)).card : ℚ) *
                ((B27 (G.degree s) : ℚ) / 840)) ≤
              ((G.degree y - 1 : ℕ) : ℚ) * ((B27 (G.degree y) : ℚ) / 840) +
              ((G.degree z₁ - 2 : ℕ) : ℚ) * ((B27 (G.degree z₁) : ℚ) / 840) +
              ((G.degree z₁' - 1 : ℕ) : ℚ) * ((B27 (G.degree z₁') : ℚ) / 840) +
              ((G.degree z₂ - 2 : ℕ) : ℚ) * ((B27 (G.degree z₂) : ℚ) / 840) +
              ((G.degree z₂' - 1 : ℕ) : ℚ) * ((B27 (G.degree z₂') : ℚ) / 840) := by
            rw [hS,
                Finset.sum_insert (by simp [huy.ne, hz1_ne.1.symm, hz1p_u.symm, hz2_ne.1.symm, hz2p_u.symm]),
                Finset.sum_insert (by simp [hz1_ne.2.1.symm, hz1p_y.symm, hz2_ne.2.1.symm, hz2p_y.symm]),
                Finset.sum_insert (by simp [hz1z1p.ne, hz12, hz2p_z1.symm]),
                Finset.sum_insert (by simp [hz1p_z2, hz12p]),
                Finset.sum_pair hz2z2p.ne]
            have hcu : ((G.neighborFinset u).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(u, t) ∉ E₀)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t ht
              rw [hNu] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl <;> simp [E₀]
            have hcy : ((G.neighborFinset y).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(y, t) ∉ E₀)).card ≤ G.degree y - 1 := by
              have h1 := Finset.card_le_card (show (G.neighborFinset y).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(y, t) ∉ E₀) ⊆
                  (G.neighborFinset y).erase u from fun t ht =>
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
              rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y u).mpr huy.symm), card_neighborFinset_eq_degree] at h1; exact h1
            have hcz1 : ((G.neighborFinset z₁).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₁, t) ∉ E₀)).card ≤ G.degree z₁ - 2 := by
              have h1 := Finset.card_le_card (show (G.neighborFinset z₁).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₁, t) ∉ E₀) ⊆
                  ((G.neighborFinset z₁).erase w₁).erase z₁' from fun t ht =>
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h]; simp [E₀]),
                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.1 (by simp [h]), (Finset.mem_filter.mp ht).1⟩⟩)
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz1p_w1, (G.mem_neighborFinset z₁ z₁').mpr hz1z1p⟩),
                  Finset.card_erase_of_mem ((G.mem_neighborFinset z₁ w₁).mpr hw1z1.symm), card_neighborFinset_eq_degree] at h1; omega
            have hcz1p : ((G.neighborFinset z₁').filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₁', t) ∉ E₀)).card ≤ G.degree z₁' - 1 := by
              have h1 := Finset.card_le_card (show (G.neighborFinset z₁').filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₁', t) ∉ E₀) ⊆
                  (G.neighborFinset z₁').erase z₁ from fun t ht =>
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
              rw [Finset.card_erase_of_mem ((G.mem_neighborFinset z₁' z₁).mpr hz1z1p.symm), card_neighborFinset_eq_degree] at h1; exact h1
            have hcz2 : ((G.neighborFinset z₂).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₂, t) ∉ E₀)).card ≤ G.degree z₂ - 2 := by
              have h1 := Finset.card_le_card (show (G.neighborFinset z₂).filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₂, t) ∉ E₀) ⊆
                  ((G.neighborFinset z₂).erase w₂).erase z₂' from fun t ht =>
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h]; simp [E₀]),
                  Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.1 (by simp [h]), (Finset.mem_filter.mp ht).1⟩⟩)
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz2p_w2, (G.mem_neighborFinset z₂ z₂').mpr hz2z2p⟩),
                  Finset.card_erase_of_mem ((G.mem_neighborFinset z₂ w₂).mpr hw2z2.symm), card_neighborFinset_eq_degree] at h1; omega
            have hcz2p : ((G.neighborFinset z₂').filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₂', t) ∉ E₀)).card ≤ G.degree z₂' - 1 := by
              have h1 := Finset.card_le_card (show (G.neighborFinset z₂').filter (fun t => t ∉ ({w₁, w₂} : Finset V) ∧ s(z₂', t) ∉ E₀) ⊆
                  (G.neighborFinset z₂').erase z₂ from fun t ht =>
                Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
              rw [Finset.card_erase_of_mem ((G.mem_neighborFinset z₂' z₂).mpr hz2z2p.symm), card_neighborFinset_eq_degree] at h1; exact h1
            rw [hcu]; simp only [Nat.cast_zero, zero_mul, zero_add]
            have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcy) (hBpos y (by omega))
            have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcz1) (hBpos z₁ (degree_pos_of_adj G hw1z1.symm))
            have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcz1p) (hBpos z₁' (degree_pos_of_adj G hz1z1p.symm))
            have h4 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcz2) (hBpos z₂ (degree_pos_of_adj G hw2z2.symm))
            have h5 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcz2p) (hBpos z₂' (degree_pos_of_adj G hz2z2p.symm))
            linarith
          rw [hE₀_sum, hI₀_sum, Finset.card_pair hw12]
          have hz1_2 := hge2 z₁ (degree_pos_of_adj G hw1z1.symm)
          have hz2_2 := hge2 z₂ (degree_pos_of_adj G hw2z2.symm)
          have hz1p_2 := hge2 z₁' (degree_pos_of_adj G hz1z1p.symm)
          have hz2p_2 := hge2 z₂' (degree_pos_of_adj G hz2z2p.symm)
          have hy4 := hdeg y; have hz1_4 := hdeg z₁; have hz2_4 := hdeg z₂
          have hz1p_4 := hdeg z₁'; have hz2p_4 := hdeg z₂'
          rw [penF_eq_div840 (by omega) (by omega) (by omega) hy4,
              penF_eq_div840 (by omega) hz1_4 (by omega) hz1p_4,
              penF_eq_div840 (by omega) hz2_4 (by omega) hz2p_4,
              penF_eq_div840 (by omega) (by omega) (by omega) (by omega),
              penF_eq_div840 (by omega) hz1_4 (by omega) (by omega),
              penF_eq_div840 (by omega) hz2_4 (by omega) (by omega)]
          have hdec_y : ∀ dy : Fin 5, 3 ≤ dy.1 →
              penF840 3 dy.1 + ((dy.1 - 1 : ℕ) : ℤ) * B27 dy.1 ≤ 146 := by decide
          have hdec_z : ∀ dz dzp : Fin 5, 2 ≤ dz.1 → 2 ≤ dzp.1 →
              penF840 dz.1 dzp.1 + penF840 dz.1 2 +
                ((dz.1 - 2 : ℕ) : ℤ) * B27 dz.1 + ((dzp.1 - 1 : ℕ) : ℤ) * B27 dzp.1 ≤ 326 := by decide
          have hp32 : (penF840 3 2 : ℚ) = 21 := by norm_num [penF840, modW840]
          have hqy : (penF840 3 (G.degree y) : ℚ) + ((G.degree y - 1 : ℕ) : ℚ) * (B27 (G.degree y) : ℚ) ≤ 146 := by
            exact_mod_cast hdec_y ⟨G.degree y, by omega⟩ hy3
          have hqz1 : (penF840 (G.degree z₁) (G.degree z₁') : ℚ) + (penF840 (G.degree z₁) 2 : ℚ) +
              ((G.degree z₁ - 2 : ℕ) : ℚ) * (B27 (G.degree z₁) : ℚ) +
              ((G.degree z₁' - 1 : ℕ) : ℚ) * (B27 (G.degree z₁') : ℚ) ≤ 326 := by
            exact_mod_cast hdec_z ⟨G.degree z₁, by omega⟩ ⟨G.degree z₁', by omega⟩ hz1_2 hz1p_2
          have hqz2 : (penF840 (G.degree z₂) (G.degree z₂') : ℚ) + (penF840 (G.degree z₂) 2 : ℚ) +
              ((G.degree z₂ - 2 : ℕ) : ℚ) * (B27 (G.degree z₂) : ℚ) +
              ((G.degree z₂' - 1 : ℕ) : ℚ) * (B27 (G.degree z₂') : ℚ) ≤ 326 := by
            exact_mod_cast hdec_z ⟨G.degree z₂, by omega⟩ ⟨G.degree z₂', by omega⟩ hz2_2 hz2p_2
          push_cast; linarith
        · exact step_phase2_7_subcaseC2 G hdeg hge2 hk3 hk4 hu3 huy hy3 hNu hw1 hwy.1 huz1 hNw1 hnot1 huw1 hw1z1 hz1_ne.2.1 hA1x

/-- Step 2.8: Any remaining degree-2 vertex `v` when `deg2Count ≤ 1` on degree-3 vertices and
`deg2Count ≤ 2` on degree-4 vertices (no leaves, no deg-2 tri, no twins). -/
lemma step_phase2_8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (hnotri : ∀ v x y : V, G.degree v = 2 → G.neighborFinset v = {x, y} → ¬ G.Adj x y)
    (hnotwin : ∀ w₁ w₂ : V, w₁ ≠ w₂ → G.degree w₁ = 2 → G.degree w₂ = 2 →
      G.neighborFinset w₁ ≠ G.neighborFinset w₂)
    (hk3 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 1)
    (hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ 2)
    {v : V} (hv2 : G.degree v = 2) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hcard : (G.neighborFinset v).card = 2 := by rw [card_neighborFinset_eq_degree, hv2]
  obtain ⟨x, y, hxy, hNv⟩ := exists_pair_of_card_two hcard
  have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (by rw [hNv]; simp)
  have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (by rw [hNv]; simp)
  have hnot_xy : ¬ G.Adj x y := hnotri v x y hv2 hNv
  set Ax := (G.neighborFinset x).erase v
  set Ay := (G.neighborFinset y).erase v
  have hAx_ne : Ax.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x v).mpr hvx.symm), card_neighborFinset_eq_degree]
    have := hge2 x (degree_pos_of_adj G hvx.symm); omega)
  have hAy_ne : Ay.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y v).mpr hvy.symm), card_neighborFinset_eq_degree]
    have := hge2 y (degree_pos_of_adj G hvy.symm); omega)
  rcases exists_distinct_pair_or_eq_singleton hAx_ne hAy_ne with
    ⟨xp, hxp, yp, hyp, hxpyp⟩ | ⟨q, hAxq, hAyq⟩
  · have hxp_v : xp ≠ v := (Finset.mem_erase.mp hxp).1
    have hxxp : G.Adj x xp := (G.mem_neighborFinset x xp).mp (Finset.mem_erase.mp hxp).2
    have hyp_v : yp ≠ v := (Finset.mem_erase.mp hyp).1
    have hyyp : G.Adj y yp := (G.mem_neighborFinset y yp).mp (Finset.mem_erase.mp hyp).2
    have hxp_y : xp ≠ y := fun h => hnot_xy (h ▸ hxxp)
    have hyp_x : yp ≠ x := fun h => hnot_xy (h ▸ hyyp).symm
    have hM := isEdgeMatching_pair G hxxp hyyp hxy hyp_x.symm hxp_y hxpyp
    refine ⟨{s(x, xp), s(y, yp)}, hM, by simp, ?_⟩
    set S := matchingVerts ({s(x, xp), s(y, yp)} : Finset (Sym2 V))
    have hS : S = {x, xp, y, yp} := matchingVerts_pair x xp y yp
    have hv_ns : v ∉ S := by rw [hS]; simp [hvx.ne, hxp_v.symm, hvy.ne, hyp_v.symm]
    have hv0 : (deleteVerts G S).degree v = 0 := by
      rw [deleteVerts_degree_of_not_mem G S hv_ns, hNv, hS]
      have hsub : ({x, y} : Finset V) ∩ {x, xp, y, yp} = {x, y} := Finset.inter_eq_left.mpr (by simp)
      rw [hsub, Finset.card_pair hxy, hv2]
    set E₀ : Finset (Sym2 V) := {s(x, xp), s(y, yp)}
    have hE₀_sub : E₀ ⊆ G.edgeFinset.filter (fun e => ∀ t ∈ e, t ∈ S) := by
      intro e he; simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (by assumption), fun t ht => by
          rw [hS]; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp⟩
    let B28 : ℕ → ℤ := fun d => if d = 2 then 70 else if d = 3 then 40 else 35
    have hB_nn : ∀ d : Fin 5, 2 ≤ d.1 → 0 ≤ B28 d.1 := by decide
    have hB_in : ∀ a b : Fin 5, 2 ≤ a.1 → 2 ≤ b.1 → penF840 a.1 b.1 ≤ B28 a.1 + B28 b.1 := by decide
    have hB_drop : ∀ ds dt tp : Fin 5, 2 ≤ ds.1 → 2 ≤ dt.1 → 1 ≤ tp.1 → tp.1 < dt.1 →
        ((dt.1 - tp.1 : ℕ) : ℤ) * penF840 ds.1 dt.1 + noleafRhoBound840 dt.1 tp.1 1 2 ≤
          ((dt.1 - tp.1 : ℕ) : ℤ) * B28 ds.1 := by decide
    refine deltaModHarmonic_ge_of_noleaf_budget G hdeg hge2 hk3 hk4 B28 hB_nn hB_in hB_drop
      hM {v} (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact ⟨hv_ns, by omega, hv0⟩)
      E₀ hE₀_sub ?_
    have he12 : s(x, xp) ≠ s(y, yp) := by simp [hxy, hyp_x.symm]
    have hE₀_sum : (∑ e ∈ E₀, edgePenF G e) = penF (G.degree x) (G.degree xp) + penF (G.degree y) (G.degree yp) := by
      simp only [E₀, Finset.sum_pair he12]; rfl
    have hI₀_sum : (∑ t ∈ ({v} : Finset V), ∑ s ∈ G.neighborFinset t ∩ S, penF (G.degree s) (G.degree t)) =
        penF (G.degree x) 2 + penF (G.degree y) 2 := by
      rw [Finset.sum_singleton, hNv, hS]
      have hsub : ({x, y} : Finset V) ∩ {x, xp, y, yp} = {x, y} := Finset.inter_eq_left.mpr (by simp)
      rw [hsub, Finset.sum_pair hxy, hv2]
    have hBpos : ∀ w : V, 0 < G.degree w → (0 : ℚ) ≤ (B28 (G.degree w) : ℚ) / 840 := fun w hw => by
      have := hB_nn ⟨G.degree w, by have := hdeg w; omega⟩ (hge2 w hw)
      have hq : (0 : ℚ) ≤ (B28 (G.degree w) : ℚ) := by exact_mod_cast this
      linarith
    have hS_sum : (∑ s ∈ S,
        (((G.neighborFinset s).filter (fun t => t ∉ ({v} : Finset V) ∧ s(s, t) ∉ E₀)).card : ℚ) *
          ((B28 (G.degree s) : ℚ) / 840)) ≤
        ((G.degree x - 2 : ℕ) : ℚ) * ((B28 (G.degree x) : ℚ) / 840) +
        ((G.degree xp - 1 : ℕ) : ℚ) * ((B28 (G.degree xp) : ℚ) / 840) +
        ((G.degree y - 2 : ℕ) : ℚ) * ((B28 (G.degree y) : ℚ) / 840) +
        ((G.degree yp - 1 : ℕ) : ℚ) * ((B28 (G.degree yp) : ℚ) / 840) := by
      rw [hS, Finset.sum_insert (by simp [hxxp.ne, hxy, hyp_x.symm]),
          Finset.sum_insert (by simp [hxp_y, hxpyp]), Finset.sum_pair hyyp.ne]
      have hcx : ((G.neighborFinset x).filter (fun t => t ∉ ({v} : Finset V) ∧ s(x, t) ∉ E₀)).card ≤ G.degree x - 2 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset x).filter (fun t => t ∉ ({v} : Finset V) ∧ s(x, t) ∉ E₀) ⊆
            ((G.neighborFinset x).erase v).erase xp from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h]; simp [E₀]),
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.1 (by simp [h]), (Finset.mem_filter.mp ht).1⟩⟩)
        rw [Finset.card_erase_of_mem hxp,
            Finset.card_erase_of_mem ((G.mem_neighborFinset x v).mpr hvx.symm), card_neighborFinset_eq_degree] at h1; omega
      have hcy : ((G.neighborFinset y).filter (fun t => t ∉ ({v} : Finset V) ∧ s(y, t) ∉ E₀)).card ≤ G.degree y - 2 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset y).filter (fun t => t ∉ ({v} : Finset V) ∧ s(y, t) ∉ E₀) ⊆
            ((G.neighborFinset y).erase v).erase yp from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h]; simp [E₀]),
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.1 (by simp [h]), (Finset.mem_filter.mp ht).1⟩⟩)
        rw [Finset.card_erase_of_mem hyp,
            Finset.card_erase_of_mem ((G.mem_neighborFinset y v).mpr hvy.symm), card_neighborFinset_eq_degree] at h1; omega
      have hcxp : ((G.neighborFinset xp).filter (fun t => t ∉ ({v} : Finset V) ∧ s(xp, t) ∉ E₀)).card ≤ G.degree xp - 1 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset xp).filter (fun t => t ∉ ({v} : Finset V) ∧ s(xp, t) ∉ E₀) ⊆
            (G.neighborFinset xp).erase x from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset xp x).mpr hxxp.symm), card_neighborFinset_eq_degree] at h1; exact h1
      have hcyp : ((G.neighborFinset yp).filter (fun t => t ∉ ({v} : Finset V) ∧ s(yp, t) ∉ E₀)).card ≤ G.degree yp - 1 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset yp).filter (fun t => t ∉ ({v} : Finset V) ∧ s(yp, t) ∉ E₀) ⊆
            (G.neighborFinset yp).erase y from fun t ht =>
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp ht).2.2 (by rw [h, Sym2.eq_swap]; simp [E₀]), (Finset.mem_filter.mp ht).1⟩)
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset yp y).mpr hyyp.symm), card_neighborFinset_eq_degree] at h1; exact h1
      have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcx) (hBpos x (degree_pos_of_adj G hvx.symm))
      have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcxp) (hBpos xp (degree_pos_of_adj G hxxp.symm))
      have h3 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcy) (hBpos y (degree_pos_of_adj G hvy.symm))
      have h4 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).mpr hcyp) (hBpos yp (degree_pos_of_adj G hyyp.symm))
      linarith
    rw [hE₀_sum, hI₀_sum, Finset.card_singleton, Nat.cast_one]
    have hhalf : ∀ {a b : V}, 2 ≤ G.degree a → G.degree a ≤ 4 → 2 ≤ G.degree b → G.degree b ≤ 4 →
        penF (G.degree a) 2 + penF (G.degree a) (G.degree b) +
          ((G.degree a - 2 : ℕ) : ℚ) * ((B28 (G.degree a) : ℚ) / 840) +
          ((G.degree b - 1 : ℕ) : ℚ) * ((B28 (G.degree b) : ℚ) / 840) ≤ 1 / 4 := by
      intro a b ha2 ha4 hb2 hb4
      rw [penF_eq_div840 (by omega) ha4 (by omega) (by omega),
          penF_eq_div840 (by omega) ha4 (by omega) hb4]
      have hdec : ∀ da db : Fin 5, 2 ≤ da.1 → 2 ≤ db.1 →
          penF840 da.1 2 + penF840 da.1 db.1 + ((da.1 - 2 : ℕ) : ℤ) * B28 da.1 +
            ((db.1 - 1 : ℕ) : ℤ) * B28 db.1 ≤ 210 := by decide
      have hi := hdec ⟨G.degree a, by omega⟩ ⟨G.degree b, by omega⟩ ha2 hb2
      have hq : (penF840 (G.degree a) 2 : ℚ) + (penF840 (G.degree a) (G.degree b) : ℚ) +
          ((G.degree a - 2 : ℕ) : ℚ) * (B28 (G.degree a) : ℚ) +
          ((G.degree b - 1 : ℕ) : ℚ) * (B28 (G.degree b) : ℚ) ≤ 210 := by exact_mod_cast hi
      linarith
    have hx_half := hhalf (hge2 x (degree_pos_of_adj G hvx.symm)) (hdeg x) (hge2 xp (degree_pos_of_adj G hxxp.symm)) (hdeg xp)
    have hy_half := hhalf (hge2 y (degree_pos_of_adj G hvy.symm)) (hdeg y) (hge2 yp (degree_pos_of_adj G hyyp.symm)) (hdeg yp)
    linarith
  · -- Contradiction: x and y are twin deg-2 vertices with N(x) = N(y) = {v, q}!
    exfalso
    have hqAx : q ∈ Ax := by rw [hAxq]; simp
    have hqv : q ≠ v := (Finset.mem_erase.mp hqAx).1
    have hNx : G.neighborFinset x = {v, q} := by
      rw [← Finset.insert_erase ((G.mem_neighborFinset x v).mpr hvx.symm)]
      change insert v Ax = {v, q}; rw [hAxq]
    have hNy : G.neighborFinset y = {v, q} := by
      rw [← Finset.insert_erase ((G.mem_neighborFinset y v).mpr hvy.symm)]
      change insert v Ay = {v, q}; rw [hAyq]
    have hx2 : G.degree x = 2 := by rw [← card_neighborFinset_eq_degree, hNx, Finset.card_pair hqv.symm]
    have hy2 : G.degree y = 2 := by rw [← card_neighborFinset_eq_degree, hNy, Finset.card_pair hqv.symm]
    exact hnotwin x y hxy hx2 hy2 (by rw [hNx, hNy])

/-- Complete Phase 2: Every graph with all active degrees in `{2, 3, 4}` and at least one
degree-2 vertex admits a nonempty matching `M₀` with `ΔH_f(M₀) ≥ |M₀|`. -/
lemma step_phase2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hge2 : ∀ v : V, 0 < G.degree v → 2 ≤ G.degree v)
    (h2 : ∃ v : V, G.degree v = 2) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  by_cases htri : ∃ v x y : V, G.degree v = 2 ∧ G.neighborFinset v = {x, y} ∧ G.Adj x y
  · obtain ⟨v, x, y, hv2, hNv, hAxy⟩ := htri
    exact step_phase2_1 G hdeg hge2 hv2 hAxy.ne hNv hAxy
  · push Not at htri
    by_cases htwin : ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.degree w₁ = 2 ∧ G.degree w₂ = 2 ∧
        G.neighborFinset w₁ = G.neighborFinset w₂
    · obtain ⟨w₁, w₂, hw12, hw1, hw2, hNeq⟩ := htwin
      obtain ⟨u, z, huz, hNw1⟩ := exists_pair_of_card_two (by rw [card_neighborFinset_eq_degree G w₁, hw1])
      exact step_phase2_2 G hdeg hge2 htri hw12 hw1 hw2 huz hNw1 (hNeq ▸ hNw1)
    · push Not at htwin
      by_cases h44 : ∃ u : V, G.degree u = 4 ∧ deg2Count G u = 4
      · obtain ⟨u, hu4, hk⟩ := h44
        exact step_phase2_4 G hdeg hge2 htri htwin hu4 hk
      · by_cases h43 : ∃ u : V, G.degree u = 4 ∧ deg2Count G u = 3
        · obtain ⟨u, hu4, hk⟩ := h43
          exact step_phase2_5 G hdeg hge2 htri htwin hu4 hk
        · have hk4 : ∀ v : V, G.degree v = 4 → deg2Count G v ≤ 2 := by
            intro v hv4
            have hle : deg2Count G v ≤ 4 :=
              (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hv4])
            have hne4 : deg2Count G v ≠ 4 := fun h => h44 ⟨v, hv4, h⟩
            have hne3 : deg2Count G v ≠ 3 := fun h => h43 ⟨v, hv4, h⟩
            omega
          by_cases h33 : ∃ u : V, G.degree u = 3 ∧ deg2Count G u = 3
          · obtain ⟨u, hu3, hk⟩ := h33
            exact step_phase2_6 G hdeg hge2 htri htwin hk4 hu3 hk
          · have hk3_2 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 2 := by
              intro v hv3
              have hle : deg2Count G v ≤ 3 :=
                (Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hv3])
              have hne3 : deg2Count G v ≠ 3 := fun h => h33 ⟨v, hv3, h⟩
              omega
            by_cases h32 : ∃ u : V, G.degree u = 3 ∧ deg2Count G u = 2
            · obtain ⟨u, hu3, hk⟩ := h32
              exact step_phase2_7 G hdeg hge2 htri htwin hk3_2 hk4 hu3 hk
            · have hk3_1 : ∀ v : V, G.degree v = 3 → deg2Count G v ≤ 1 := by
                intro v hv3
                have hle := hk3_2 v hv3
                have hne2 : deg2Count G v ≠ 2 := fun h => h32 ⟨v, hv3, h⟩
                omega
              obtain ⟨v, hv2⟩ := h2
              exact step_phase2_8 G hdeg hge2 htri htwin hk3_1 hk4 hv2

end Phase2

/-! ### Phase 1: Graphs with At Least One Leaf (Degree-1 Vertex) -/

section Phase1

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma leafCount_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    leafCount G u ≤ G.degree u := by
  unfold leafCount
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

omit [DecidableEq V] in
lemma neighborFinset_of_degree_one (G : SimpleGraph V) [DecidableRel G.Adj] {u l : V}
    (hul : G.Adj u l) (hl1 : G.degree l = 1) :
    G.neighborFinset l = {u} := by
  have hmem : u ∈ G.neighborFinset l := (G.mem_neighborFinset l u).mpr hul.symm
  have hcard : (G.neighborFinset l).card = 1 := by rw [card_neighborFinset_eq_degree, hl1]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  rw [hx] at hmem
  rw [hx, Finset.mem_singleton.mp hmem]

lemma deleteVerts_degree_leaf_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {u l : V} (hul : G.Adj u l) (hl1 : G.degree l = 1) (huS : u ∈ S) :
    (deleteVerts G S).degree l = 0 := by
  by_cases hlS : l ∈ S
  · exact deleteVerts_degree_of_mem G S hlS
  · rw [deleteVerts_degree_of_not_mem G S hlS, neighborFinset_of_degree_one G hul hl1, hl1]
    have hinter : ({u} : Finset V) ∩ S = {u} := by ext t; simp [huS]
    rw [hinter, Finset.card_singleton]

lemma phiSurplus_leaf_eq (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {u l : V} (hul : G.Adj u l) (hl1 : G.degree l = 1) (huS : u ∈ S) :
    phiSurplus G S l = modW (G.degree u) 1 := by
  rw [phiSurplus_of_deg_zero G S (deleteVerts_degree_leaf_eq_zero G S hul hl1 huS),
      neighborFinset_of_degree_one G hul hl1, hl1]
  have hinter : ({u} : Finset V) ∩ S = {u} := by ext t; simp [huS]
  rw [hinter, Finset.sum_singleton]

lemma card_neighborFinset_inter_eq_sub_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {w : V} (hw : w ∉ S) :
    (G.neighborFinset w ∩ S).card = G.degree w - (deleteVerts G S).degree w := by
  have h := deleteVerts_degree_of_not_mem G S hw
  have hle : (G.neighborFinset w ∩ S).card ≤ G.degree w := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  omega

lemma phiSurplus_nonneg_of_leafCount_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) (hl1 : ∀ x : V, leafCount G x ≤ 1)
    (S : Finset V) {w : V} (hw : w ∉ S) :
    0 ≤ phiSurplus G S w := by
  by_cases h0 : (deleteVerts G S).degree w = 0
  · exact phiSurplus_nonneg_of_deg_zero G hdeg S h0
  · by_cases heq : (deleteVerts G S).degree w = G.degree w
    · rw [phiSurplus_of_deg_eq G S hw heq]
    · have hle := deleteVerts_degree_le G S w
      have hpos : 0 < (deleteVerts G S).degree w := Nat.pos_of_ne_zero h0
      have hlt : (deleteVerts G S).degree w < G.degree w := by omega
      have h1 := phiDropBound_ge_zero (hdeg w) hpos hlt (leafSurv_le_degree G S w)
        ((leafSurv_le_leafCount G S w).trans (hl1 w))
      exact h1.trans (phiDropBound_le_phiSurplus G hdeg S hw hpos hlt)

/-- Single-edge `φ_f` lower bound on `ΔH_f({u, v})`, separating an explicit set `I₀` of vertices
outside `{u, v}` and routing the remaining `φ_f` surpluses to the cut edges incident to `u` and `v`. -/
lemma deltaModHarmonic_ge_of_single_edge_phi (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) {u v : V} (huv : G.Adj u v)
    (I₀ : Finset V) (hI₀ : ∀ x ∈ I₀, x ∉ ({u, v} : Finset V))
    (b : V → ℚ)
    (hother : ∀ w : V, w ∉ ({u, v} : Finset V) → w ∉ I₀ →
      (∑ s ∈ G.neighborFinset w ∩ {u, v}, b s) ≤ phiSurplus G (matchingVerts {s(u, v)}) w) :
    modW (G.degree u) (G.degree v) +
      (∑ x ∈ I₀, phiSurplus G (matchingVerts {s(u, v)}) x) +
      (((G.neighborFinset u).filter (fun t => t ≠ v ∧ t ∉ I₀)).card : ℚ) * b u +
      (((G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ I₀)).card : ℚ) * b v ≤
    modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, v)})) := by
  set S := matchingVerts ({s(u, v)} : Finset (Sym2 V))
  have hS : S = {u, v} := matchingVerts_singleton u v
  have hmain := deltaModHarmonic_ge_of_phi G hdeg S
  have hEin : G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S) = {s(u, v)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [hS]
      simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, hall⟩
        have ha := hall a (Sym2.mem_mk_left a b)
        have hb := hall b (Sym2.mem_mk_right a b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab.ne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hab.ne
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨huv, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
        · refine ⟨huv.symm, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  have hEin_sum : (∑ e ∈ G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S), edgeModW G e) =
      modW (G.degree u) (G.degree v) := by
    rw [hEin, Finset.sum_singleton]; rfl
  have hI₀_sub : I₀ ⊆ Finset.univ.filter (fun x => x ∉ S) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hS]; exact hI₀ x hx⟩
  set X := (Finset.univ.filter (fun x => x ∉ S)) \ I₀
  have hsplit : (∑ x ∈ Finset.univ.filter (fun x => x ∉ S), phiSurplus G S x) =
      (∑ x ∈ I₀, phiSurplus G S x) + (∑ x ∈ X, phiSurplus G S x) := by
    rw [← Finset.sum_sdiff hI₀_sub, add_comm]
  have hX_ge : (∑ s ∈ S, ∑ _x ∈ G.neighborFinset s ∩ X, b s) ≤ ∑ x ∈ X, phiSurplus G S x := by
    rw [← sum_cut_swap G S X (fun s _ => b s)]
    refine Finset.sum_le_sum fun w hw => ?_
    have hsd := Finset.mem_sdiff.mp hw
    have hwS : w ∉ ({u, v} : Finset V) := by rw [← hS]; exact (Finset.mem_filter.mp hsd.1).2
    have h := hother w hwS hsd.2
    rwa [← hS] at h
  have hS_sum : (∑ s ∈ S, ∑ _x ∈ G.neighborFinset s ∩ X, b s) =
      (((G.neighborFinset u).filter (fun t => t ≠ v ∧ t ∉ I₀)).card : ℚ) * b u +
      (((G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ I₀)).card : ℚ) * b v := by
    rw [hS, Finset.sum_pair huv.ne, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hXu : G.neighborFinset u ∩ X = (G.neighborFinset u).filter (fun t => t ≠ v ∧ t ∉ I₀) := by
      ext t
      simp only [X, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_neighborFinset, hS, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun ⟨hut, ⟨_, htv⟩, htI⟩ => ⟨hut, htv, htI⟩,
        fun ⟨hut, htv, htI⟩ => ⟨hut, ⟨hut.ne.symm, htv⟩, htI⟩⟩
    have hXv : G.neighborFinset v ∩ X = (G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ I₀) := by
      ext t
      simp only [X, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_neighborFinset, hS, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun ⟨hvt, ⟨htu, _⟩, htI⟩ => ⟨hvt, htu, htI⟩,
        fun ⟨hvt, htu, htI⟩ => ⟨hvt, ⟨htu, hvt.ne.symm⟩, htI⟩⟩
    rw [hXu, hXv]
  linarith

/-- Step 1.0: Star component (every neighbor of `u` is a leaf, `1 ≤ deg u ≤ 4`). -/
lemma step_phase1_0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    {u : V} (hpos : 0 < leafCount G u) (hstar : leafCount G u = G.degree u) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hall_leaf : ∀ x ∈ G.neighborFinset u, G.degree x = 1 := by
    have hsub := Finset.filter_subset (fun v => G.degree v = 1) (G.neighborFinset u)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, ← hstar]; rfl)
    intro x hx; rw [← heq] at hx; exact (Finset.mem_filter.mp hx).2
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree G u, ← hstar]; exact hpos)
  have hul : G.Adj u l := (G.mem_neighborFinset u l).mp hl
  have hl1 : G.degree l = 1 := hall_leaf l hl
  refine ⟨{s(u, l)}, isEdgeMatching_singleton G hul, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  set I₀ := (G.neighborFinset u).erase l
  have hI₀ : ∀ x ∈ I₀, x ∉ ({u, l} : Finset V) := fun x hx => by
    have hxl : x ≠ l := (Finset.mem_erase.mp hx).1
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_erase.mp hx).2
    simp [hux.ne.symm, hxl]
  have hmain := deltaModHarmonic_ge_of_single_edge_phi G hdeg hul I₀ hI₀ (fun _ => 0) (fun w hw hwI => by
    simp only [Finset.sum_const_zero]
    have hwS : w ∉ matchingVerts ({s(u, l)} : Finset (Sym2 V)) := by rw [matchingVerts_singleton]; exact hw
    have hinter : G.neighborFinset w ∩ matchingVerts ({s(u, l)} : Finset (Sym2 V)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem, matchingVerts_singleton]
      intro s hs
      have hws : G.Adj w s := (G.mem_neighborFinset w s).mp (Finset.mem_inter.mp hs).1
      have hsul := (Finset.mem_inter.mp hs).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsul
      rcases hsul with hsu | hsl
      · rw [hsu] at hws
        exact hwI (Finset.mem_erase.mpr ⟨fun h => hw (by simp [h]), (G.mem_neighborFinset u w).mpr hws.symm⟩)
      · rw [hsl] at hws
        have hwNl : w ∈ G.neighborFinset l := (G.mem_neighborFinset l w).mpr hws.symm
        rw [neighborFinset_of_degree_one G hul hl1, Finset.mem_singleton] at hwNl
        exact hw (by simp [hwNl])
    have heq : (deleteVerts G (matchingVerts {s(u, l)})).degree w = G.degree w := by
      rw [deleteVerts_degree_of_not_mem G _ hwS, hinter, Finset.card_empty, Nat.sub_zero]
    rw [phiSurplus_of_deg_eq G _ hwS heq])
  have hI₀_sum : (∑ x ∈ I₀, phiSurplus G (matchingVerts {s(u, l)}) x) =
      ((G.degree u - 1 : ℕ) : ℚ) * modW (G.degree u) 1 := by
    have hterm : ∀ x ∈ I₀, phiSurplus G (matchingVerts {s(u, l)}) x = modW (G.degree u) 1 := fun x hx =>
      phiSurplus_leaf_eq G _ ((G.mem_neighborFinset u x).mp (Finset.mem_erase.mp hx).2)
        (hall_leaf x (Finset.mem_erase.mp hx).2) (by rw [matchingVerts_singleton]; simp)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hl, card_neighborFinset_eq_degree]
  rw [hI₀_sum, hl1, mul_zero, mul_zero, add_zero, add_zero] at hmain
  have hu1 : 1 ≤ G.degree u := by omega
  have hu4 : G.degree u ≤ 4 := hdeg u
  have hbound : (1 : ℚ) ≤ modW (G.degree u) 1 + ((G.degree u - 1 : ℕ) : ℚ) * modW (G.degree u) 1 := by
    interval_cases (G.degree u) <;> norm_num [modW]
  linarith

/-- Step 1.1: Vertex `u` with `3` leaves (and no star component, so `deg u = 4`). -/
lemma step_phase1_1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hnostar : ∀ x : V, 0 < leafCount G x → leafCount G x < G.degree x)
    {u : V} (hlu : leafCount G u = 3) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hu4 : G.degree u = 4 := by
    have hlt := hnostar u (by omega)
    have hle := hdeg u
    omega
  set L_u := (G.neighborFinset u).filter (fun x => G.degree x = 1)
  have hL_sub : L_u ⊆ G.neighborFinset u := Finset.filter_subset _ _
  have hrem_card : (G.neighborFinset u \ L_u).card = 1 := by
    rw [Finset.card_sdiff_of_subset hL_sub, card_neighborFinset_eq_degree, hu4]
    change 4 - leafCount G u = 1; omega
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hv_mem : v ∈ G.neighborFinset u \ L_u := by rw [hv_eq]; simp
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp hv_mem).1
  have hv1 : G.degree v ≠ 1 := fun h =>
    (Finset.mem_sdiff.mp hv_mem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv_mem).1, h⟩)
  refine ⟨{s(u, v)}, isEdgeMatching_singleton G huv, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  have hI₀ : ∀ x ∈ L_u, x ∉ ({u, v} : Finset V) := fun x hx => by
    have hx1 : G.degree x = 1 := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by rw [h] at hx1; omega, fun h => hv1 (h ▸ hx1)⟩
  have hmain := deltaModHarmonic_ge_of_single_edge_phi G hdeg huv L_u hI₀ (fun _ => -(1 / 20 : ℚ))
    (fun w hw _ => by
      set S := matchingVerts ({s(u, v)} : Finset (Sym2 V))
      have hS : S = {u, v} := matchingVerts_singleton u v
      have hwS : w ∉ S := by rw [hS]; exact hw
      by_cases h0 : (deleteVerts G S).degree w = 0
      · have hsum_np : (∑ _s ∈ G.neighborFinset w ∩ {u, v}, -(1 / 20 : ℚ)) ≤ 0 :=
          Finset.sum_nonpos fun _ _ => by norm_num
        exact hsum_np.trans (phiSurplus_nonneg_of_deg_zero G hdeg S h0)
      · by_cases heq : (deleteVerts G S).degree w = G.degree w
        · have hcut0 : (G.neighborFinset w ∩ {u, v}).card = 0 := by
            rw [← hS, card_neighborFinset_inter_eq_sub_degree G S hwS, heq, Nat.sub_self]
          rw [Finset.card_eq_zero.mp hcut0, Finset.sum_empty, phiSurplus_of_deg_eq G S hwS heq]
        · have hle := deleteVerts_degree_le G S w
          have hpos : 0 < (deleteVerts G S).degree w := Nat.pos_of_ne_zero h0
          have hlt : (deleteVerts G S).degree w < G.degree w := by omega
          have hcut : (G.neighborFinset w ∩ {u, v}).card = G.degree w - (deleteVerts G S).degree w := by
            rw [← hS]; exact card_neighborFinset_inter_eq_sub_degree G S hwS
          rw [Finset.sum_const, nsmul_eq_mul, hcut, mul_comm]
          have hL_le := leafSurv_le_degree G S w
          exact (phiDropBound_ge_neg_1_20 (hdeg w) hpos hlt hL_le (by omega)).trans
            (phiDropBound_le_phiSurplus G hdeg S hwS hpos hlt))
  have hI₀_sum : (∑ x ∈ L_u, phiSurplus G (matchingVerts {s(u, v)}) x) = 6 / 5 := by
    have hterm : ∀ x ∈ L_u, phiSurplus G (matchingVerts {s(u, v)}) x = modW 4 1 := fun x hx => by
      have hf := Finset.mem_filter.mp hx
      rw [phiSurplus_leaf_eq G _ ((G.mem_neighborFinset u x).mp hf.1) hf.2 (by rw [matchingVerts_singleton]; simp), hu4]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hc : L_u.card = 3 := hlu
    rw [hc]; norm_num [modW]
  have hcu : ((G.neighborFinset u).filter (fun t => t ≠ v ∧ t ∉ L_u)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht ⟨htv, htL⟩
    have hmem : t ∈ G.neighborFinset u \ L_u := Finset.mem_sdiff.mpr ⟨ht, htL⟩
    rw [hv_eq, Finset.mem_singleton] at hmem
    exact htv hmem
  have hcv : ((G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ L_u)).card ≤ 3 := by
    have h1 := Finset.card_le_card (show (G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ L_u) ⊆
        (G.neighborFinset v).erase u from fun t ht =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).1⟩)
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm), card_neighborFinset_eq_degree] at h1
    have hv4 := hdeg v; omega
  have hcv_mul : (3 : ℚ) * -(1 / 20 : ℚ) ≤
      (((G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ L_u)).card : ℚ) * -(1 / 20 : ℚ) :=
    mul_le_mul_of_nonpos_right (Nat.cast_le (α := ℚ).mpr hcv) (by norm_num)
  have hmw : (1 / 4 : ℚ) ≤ modW (G.degree u) (G.degree v) := by
    rw [hu4]
    have h1 := modW_ge_four_right (a := 4) (by omega) (by omega) (degree_pos_of_adj G huv.symm) (hdeg v)
    norm_num [modW] at h1; exact h1
  rw [hI₀_sum, hcu, Nat.cast_zero, zero_mul] at hmain
  linarith

/-- Step 1.2: Degree-3 vertex `u` with `2` leaves (and `∀ x, leafCount G x ≤ 2`). -/
lemma step_phase1_2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl2 : ∀ x : V, leafCount G x ≤ 2)
    {u : V} (hu3 : G.degree u = 3) (hlu : leafCount G u = 2) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  set L_u := (G.neighborFinset u).filter (fun x => G.degree x = 1)
  have hL_sub : L_u ⊆ G.neighborFinset u := Finset.filter_subset _ _
  have hrem_card : (G.neighborFinset u \ L_u).card = 1 := by
    rw [Finset.card_sdiff_of_subset hL_sub, card_neighborFinset_eq_degree, hu3]
    change 3 - leafCount G u = 1; omega
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hv_mem : v ∈ G.neighborFinset u \ L_u := by rw [hv_eq]; simp
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp hv_mem).1
  have hv1 : G.degree v ≠ 1 := fun h =>
    (Finset.mem_sdiff.mp hv_mem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv_mem).1, h⟩)
  refine ⟨{s(u, v)}, isEdgeMatching_singleton G huv, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  have hI₀ : ∀ x ∈ L_u, x ∉ ({u, v} : Finset V) := fun x hx => by
    have hx1 : G.degree x = 1 := (Finset.mem_filter.mp hx).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by rw [h] at hx1; omega, fun h => hv1 (h ▸ hx1)⟩
  have hmain := deltaModHarmonic_ge_of_single_edge_phi G hdeg huv L_u hI₀ (fun _ => -(1 / 21 : ℚ))
    (fun w hw _ => by
      set S := matchingVerts ({s(u, v)} : Finset (Sym2 V))
      have hS : S = {u, v} := matchingVerts_singleton u v
      have hwS : w ∉ S := by rw [hS]; exact hw
      by_cases h0 : (deleteVerts G S).degree w = 0
      · have hsum_np : (∑ _s ∈ G.neighborFinset w ∩ {u, v}, -(1 / 21 : ℚ)) ≤ 0 :=
          Finset.sum_nonpos fun _ _ => by norm_num
        exact hsum_np.trans (phiSurplus_nonneg_of_deg_zero G hdeg S h0)
      · by_cases heq : (deleteVerts G S).degree w = G.degree w
        · have hcut0 : (G.neighborFinset w ∩ {u, v}).card = 0 := by
            rw [← hS, card_neighborFinset_inter_eq_sub_degree G S hwS, heq, Nat.sub_self]
          rw [Finset.card_eq_zero.mp hcut0, Finset.sum_empty, phiSurplus_of_deg_eq G S hwS heq]
        · have hle := deleteVerts_degree_le G S w
          have hpos : 0 < (deleteVerts G S).degree w := Nat.pos_of_ne_zero h0
          have hlt : (deleteVerts G S).degree w < G.degree w := by omega
          have hcut : (G.neighborFinset w ∩ {u, v}).card = G.degree w - (deleteVerts G S).degree w := by
            rw [← hS]; exact card_neighborFinset_inter_eq_sub_degree G S hwS
          rw [Finset.sum_const, nsmul_eq_mul, hcut, mul_comm]
          exact (phiDropBound_ge_neg_1_21 (hdeg w) hpos hlt (leafSurv_le_degree G S w)
            ((leafSurv_le_leafCount G S w).trans (hl2 w))).trans
            (phiDropBound_le_phiSurplus G hdeg S hwS hpos hlt))
  have hI₀_sum : (∑ x ∈ L_u, phiSurplus G (matchingVerts {s(u, v)}) x) = 1 := by
    have hterm : ∀ x ∈ L_u, phiSurplus G (matchingVerts {s(u, v)}) x = modW 3 1 := fun x hx => by
      have hf := Finset.mem_filter.mp hx
      rw [phiSurplus_leaf_eq G _ ((G.mem_neighborFinset u x).mp hf.1) hf.2 (by rw [matchingVerts_singleton]; simp), hu3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hc : L_u.card = 2 := hlu
    rw [hc]; norm_num [modW]
  have hcu : ((G.neighborFinset u).filter (fun t => t ≠ v ∧ t ∉ L_u)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht ⟨htv, htL⟩
    have hmem : t ∈ G.neighborFinset u \ L_u := Finset.mem_sdiff.mpr ⟨ht, htL⟩
    rw [hv_eq, Finset.mem_singleton] at hmem
    exact htv hmem
  have hcv : ((G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ L_u)).card ≤ 3 := by
    have h1 := Finset.card_le_card (show (G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ L_u) ⊆
        (G.neighborFinset v).erase u from fun t ht =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).1⟩)
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm), card_neighborFinset_eq_degree] at h1
    have hv4 := hdeg v; omega
  have hcv_mul : (3 : ℚ) * -(1 / 21 : ℚ) ≤
      (((G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ L_u)).card : ℚ) * -(1 / 21 : ℚ) :=
    mul_le_mul_of_nonpos_right (Nat.cast_le (α := ℚ).mpr hcv) (by norm_num)
  have hmw : (2 / 7 : ℚ) ≤ modW (G.degree u) (G.degree v) := by
    rw [hu3]
    calc (2 / 7 : ℚ) = modW 3 4 := by norm_num [modW]
      _ ≤ modW 3 (G.degree v) := modW_ge_four_right (by omega) (by omega) (degree_pos_of_adj G huv.symm) (hdeg v)
  rw [hI₀_sum, hcu, Nat.cast_zero, zero_mul] at hmain
  linarith

/-- Step 1.3: Degree-4 vertex `u` with `2` leaves (no star, `leafCount ≤ 2`, and `deg 3 → leafCount ≤ 1`). -/
lemma step_phase1_3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl2 : ∀ x : V, leafCount G x ≤ 2)
    (h31 : ∀ x : V, G.degree x = 3 → leafCount G x ≤ 1)
    {u : V} (hu4 : G.degree u = 4) (hlu : leafCount G u = 2) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  set L_u := (G.neighborFinset u).filter (fun x => G.degree x = 1)
  have hL_sub : L_u ⊆ G.neighborFinset u := Finset.filter_subset _ _
  have hrem_card : (G.neighborFinset u \ L_u).card = 2 := by
    rw [Finset.card_sdiff_of_subset hL_sub, card_neighborFinset_eq_degree, hu4]
    change 4 - leafCount G u = 2; omega
  obtain ⟨v₁, v₂, hv12, hv_eq⟩ := exists_pair_of_card_two hrem_card
  have hv1_mem : v₁ ∈ G.neighborFinset u \ L_u := by rw [hv_eq]; simp
  have hv2_mem : v₂ ∈ G.neighborFinset u \ L_u := by rw [hv_eq]; simp
  have huv1 : G.Adj u v₁ := (G.mem_neighborFinset u v₁).mp (Finset.mem_sdiff.mp hv1_mem).1
  have huv2 : G.Adj u v₂ := (G.mem_neighborFinset u v₂).mp (Finset.mem_sdiff.mp hv2_mem).1
  have hv1_ne1 : G.degree v₁ ≠ 1 := fun h =>
    (Finset.mem_sdiff.mp hv1_mem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv1_mem).1, h⟩)
  have hv2_ne1 : G.degree v₂ ≠ 1 := fun h =>
    (Finset.mem_sdiff.mp hv2_mem).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv2_mem).1, h⟩)
  -- Subcase 1.3a helper: a non-leaf neighbor `v` of `u` also has `leafCount G v = 2`.
  have hsub_a : ∀ v : V, G.Adj u v → G.degree v ≠ 1 → leafCount G v = 2 →
      ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
        (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
    intro v huv hvne1 hlv
    have hv4 : G.degree v = 4 := by
      have hv_ge : 2 ≤ G.degree v := by have := degree_pos_of_adj G huv.symm; omega
      have hlv_le : leafCount G v ≤ G.degree v - 1 := by
        have hsub : (G.neighborFinset v).filter (fun x => G.degree x = 1) ⊆ (G.neighborFinset v).erase u :=
          fun x hx => Finset.mem_erase.mpr ⟨fun h => by
            have := (Finset.mem_filter.mp hx).2; rw [h] at this; omega, (Finset.mem_filter.mp hx).1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm), card_neighborFinset_eq_degree] at hc
        exact hc
      have hv3 := h31 v
      have hv_ub := hdeg v
      omega
    set L_v := (G.neighborFinset v).filter (fun x => G.degree x = 1)
    have hdisj : Disjoint L_u L_v := by
      rw [Finset.disjoint_left]; intro x hxu hxv
      have hx1 : G.degree x = 1 := (Finset.mem_filter.mp hxu).2
      have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_filter.mp hxu).1
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (Finset.mem_filter.mp hxv).1
      have hvNx : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr hvx.symm
      rw [neighborFinset_of_degree_one G hux hx1, Finset.mem_singleton] at hvNx
      exact huv.ne.symm hvNx
    refine ⟨{s(u, v)}, isEdgeMatching_singleton G huv, by simp, ?_⟩
    rw [Finset.card_singleton, Nat.cast_one]
    have hI₀ : ∀ x ∈ L_u ∪ L_v, x ∉ ({u, v} : Finset V) := fun x hx => by
      have hx1 : G.degree x = 1 := by
        rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by rw [h] at hx1; omega, fun h => by rw [h] at hx1; omega⟩
    have hmain := deltaModHarmonic_ge_of_single_edge_phi G hdeg huv (L_u ∪ L_v) hI₀ (fun _ => -(1 / 60 : ℚ))
      (fun w hw _ => by
        set S := matchingVerts ({s(u, v)} : Finset (Sym2 V))
        have hS : S = {u, v} := matchingVerts_singleton u v
        have hwS : w ∉ S := by rw [hS]; exact hw
        by_cases h0 : (deleteVerts G S).degree w = 0
        · exact (Finset.sum_nonpos fun _ _ => by norm_num).trans (phiSurplus_nonneg_of_deg_zero G hdeg S h0)
        · by_cases heq : (deleteVerts G S).degree w = G.degree w
          · have hcut0 : (G.neighborFinset w ∩ {u, v}).card = 0 := by
              rw [← hS, card_neighborFinset_inter_eq_sub_degree G S hwS, heq, Nat.sub_self]
            rw [Finset.card_eq_zero.mp hcut0, Finset.sum_empty, phiSurplus_of_deg_eq G S hwS heq]
          · have hle := deleteVerts_degree_le G S w
            have hpos : 0 < (deleteVerts G S).degree w := Nat.pos_of_ne_zero h0
            have hlt : (deleteVerts G S).degree w < G.degree w := by omega
            have hcut : (G.neighborFinset w ∩ {u, v}).card = G.degree w - (deleteVerts G S).degree w := by
              rw [← hS]; exact card_neighborFinset_inter_eq_sub_degree G S hwS
            rw [Finset.sum_const, nsmul_eq_mul, hcut, mul_comm]
            have hnot32 : ¬ (G.degree w = 3 ∧ leafSurv G S w = 2) := by
              rintro ⟨hw3, hls2⟩
              have := (leafSurv_le_leafCount G S w).trans (h31 w hw3); omega
            exact (phiDropBound_ge_neg_1_60 (hdeg w) hpos hlt (leafSurv_le_degree G S w)
              ((leafSurv_le_leafCount G S w).trans (hl2 w)) hnot32).trans
              (phiDropBound_le_phiSurplus G hdeg S hwS hpos hlt))
    have hI₀_sum : (∑ x ∈ L_u ∪ L_v, phiSurplus G (matchingVerts {s(u, v)}) x) = 8 / 5 := by
      rw [Finset.sum_union hdisj]
      have h1 : (∑ x ∈ L_u, phiSurplus G (matchingVerts {s(u, v)}) x) = 4 / 5 := by
        have ht : ∀ x ∈ L_u, phiSurplus G (matchingVerts {s(u, v)}) x = modW 4 1 := fun x hx => by
          have hf := Finset.mem_filter.mp hx
          rw [phiSurplus_leaf_eq G _ ((G.mem_neighborFinset u x).mp hf.1) hf.2 (by rw [matchingVerts_singleton]; simp), hu4]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; change (leafCount G u : ℚ) * _ = _
        rw [hlu]; norm_num [modW]
      have h2 : (∑ x ∈ L_v, phiSurplus G (matchingVerts {s(u, v)}) x) = 4 / 5 := by
        have ht : ∀ x ∈ L_v, phiSurplus G (matchingVerts {s(u, v)}) x = modW 4 1 := fun x hx => by
          have hf := Finset.mem_filter.mp hx
          rw [phiSurplus_leaf_eq G _ ((G.mem_neighborFinset v x).mp hf.1) hf.2 (by rw [matchingVerts_singleton]; simp), hv4]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; change (leafCount G v : ℚ) * _ = _
        rw [hlv]; norm_num [modW]
      linarith
    have hcu : ((G.neighborFinset u).filter (fun t => t ≠ v ∧ t ∉ L_u ∪ L_v)).card ≤ 1 := by
      have h1 := Finset.card_le_card (show (G.neighborFinset u).filter (fun t => t ≠ v ∧ t ∉ L_u ∪ L_v) ⊆
          (G.neighborFinset u \ L_u).erase v from fun t ht =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2.1,
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ht).1, fun h => (Finset.mem_filter.mp ht).2.2 (Finset.mem_union_left _ h)⟩⟩)
      have hv_sd : v ∈ G.neighborFinset u \ L_u := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset u v).mpr huv, fun h => hvne1 (Finset.mem_filter.mp h).2⟩
      rw [Finset.card_erase_of_mem hv_sd, Finset.card_sdiff_of_subset hL_sub, card_neighborFinset_eq_degree, hu4] at h1
      change _ ≤ 4 - leafCount G u - 1 at h1; omega
    have hcv : ((G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ L_u ∪ L_v)).card ≤ 1 := by
      have hLv_sub : L_v ⊆ G.neighborFinset v := Finset.filter_subset _ _
      have h1 := Finset.card_le_card (show (G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ L_u ∪ L_v) ⊆
          (G.neighborFinset v \ L_v).erase u from fun t ht =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2.1,
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ht).1, fun h => (Finset.mem_filter.mp ht).2.2 (Finset.mem_union_right _ h)⟩⟩)
      have hu_sd : u ∈ G.neighborFinset v \ L_v := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset v u).mpr huv.symm, fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
      rw [Finset.card_erase_of_mem hu_sd, Finset.card_sdiff_of_subset hLv_sub, card_neighborFinset_eq_degree, hv4] at h1
      change _ ≤ 4 - leafCount G v - 1 at h1; omega
    have hcu_mul : (1 : ℚ) * -(1 / 60 : ℚ) ≤
        (((G.neighborFinset u).filter (fun t => t ≠ v ∧ t ∉ L_u ∪ L_v)).card : ℚ) * -(1 / 60 : ℚ) :=
      mul_le_mul_of_nonpos_right (Nat.cast_le (α := ℚ).mpr hcu) (by norm_num)
    have hcv_mul : (1 : ℚ) * -(1 / 60 : ℚ) ≤
        (((G.neighborFinset v).filter (fun t => t ≠ u ∧ t ∉ L_u ∪ L_v)).card : ℚ) * -(1 / 60 : ℚ) :=
      mul_le_mul_of_nonpos_right (Nat.cast_le (α := ℚ).mpr hcv) (by norm_num)
    have hm44 : modW 4 4 = 1 / 4 := by norm_num [modW]
    rw [hu4, hv4, hm44, hI₀_sum] at hmain
    linarith
  by_cases hv1_l : leafCount G v₁ = 2
  · exact hsub_a v₁ huv1 hv1_ne1 hv1_l
  · by_cases hv2_l : leafCount G v₂ = 2
    · exact hsub_a v₂ huv2 hv2_ne1 hv2_l
    · -- Subcase 1.3b: both v₁ and v₂ have leafCount ≤ 1; delete {s(u, v₁)} with b(u)=0, b(v₁)=-1/60!
      have hv2_le1 : leafCount G v₂ ≤ 1 := by have := hl2 v₂; omega
      refine ⟨{s(u, v₁)}, isEdgeMatching_singleton G huv1, by simp, ?_⟩
      rw [Finset.card_singleton, Nat.cast_one]
      have hI₀ : ∀ x ∈ L_u, x ∉ ({u, v₁} : Finset V) := fun x hx => by
        have hx1 : G.degree x = 1 := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by rw [h] at hx1; omega, fun h => hv1_ne1 (h ▸ hx1)⟩
      let b : V → ℚ := fun s => if s = u then 0 else -(1 / 60 : ℚ)
      have hb_np : ∀ s : V, b s ≤ 0 := fun s => by dsimp only [b]; split_ifs <;> norm_num
      have hmain := deltaModHarmonic_ge_of_single_edge_phi G hdeg huv1 L_u hI₀ b (fun w hw hwL => by
        set S := matchingVerts ({s(u, v₁)} : Finset (Sym2 V))
        have hS : S = {u, v₁} := matchingVerts_singleton u v₁
        have hwS : w ∉ S := by rw [hS]; exact hw
        by_cases h0 : (deleteVerts G S).degree w = 0
        · exact (Finset.sum_nonpos fun s _ => hb_np s).trans (phiSurplus_nonneg_of_deg_zero G hdeg S h0)
        · by_cases heq : (deleteVerts G S).degree w = G.degree w
          · have hcut0 : (G.neighborFinset w ∩ {u, v₁}).card = 0 := by
              rw [← hS, card_neighborFinset_inter_eq_sub_degree G S hwS, heq, Nat.sub_self]
            rw [Finset.card_eq_zero.mp hcut0, Finset.sum_empty, phiSurplus_of_deg_eq G S hwS heq]
          · have hle := deleteVerts_degree_le G S w
            have hpos : 0 < (deleteVerts G S).degree w := Nat.pos_of_ne_zero h0
            have hlt : (deleteVerts G S).degree w < G.degree w := by omega
            by_cases hwu : G.Adj w u
            · -- w must equal v₂, which has leafCount ≤ 1, so phiSurplus ≥ 0 ≥ ∑ b!
              have hw_rem : w ∈ G.neighborFinset u \ L_u :=
                Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr hwu.symm, hwL⟩
              rw [hv_eq, Finset.mem_insert, Finset.mem_singleton] at hw_rem
              have hwv2 : w = v₂ := by
                rcases hw_rem with rfl | rfl
                · exfalso; exact hw (by simp)
                · rfl
              have hls1 : leafSurv G S w ≤ 1 := (leafSurv_le_leafCount G S w).trans (hwv2 ▸ hv2_le1)
              have hphi0 := (phiDropBound_ge_zero (hdeg w) hpos hlt (leafSurv_le_degree G S w) hls1).trans
                (phiDropBound_le_phiSurplus G hdeg S hwS hpos hlt)
              exact (Finset.sum_nonpos fun s _ => hb_np s).trans hphi0
            · -- ¬ G.Adj w u, so N(w) ∩ {u, v₁} = {v₁} and drop = 1!
              have hcut_eq : G.neighborFinset w ∩ {u, v₁} = {v₁} := by
                have hsub : G.neighborFinset w ∩ {u, v₁} ⊆ {v₁} := fun s hs => by
                  have hws : G.Adj w s := (G.mem_neighborFinset w s).mp (Finset.mem_inter.mp hs).1
                  have hsu := (Finset.mem_inter.mp hs).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hsu ⊢
                  rcases hsu with rfl | rfl
                  · exact absurd hws hwu
                  · rfl
                have hne : (G.neighborFinset w ∩ {u, v₁}).Nonempty := Finset.card_pos.mp (by
                  rw [← hS, card_neighborFinset_inter_eq_sub_degree G S hwS]; omega)
                obtain ⟨s, hs⟩ := hne
                have hsv : s = v₁ := Finset.mem_singleton.mp (hsub hs)
                exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hsv ▸ hs))
              have hdrop1 : G.degree w - (deleteVerts G S).degree w = 1 := by
                rw [← card_neighborFinset_inter_eq_sub_degree G S hwS, hS, hcut_eq, Finset.card_singleton]
              rw [hcut_eq, Finset.sum_singleton]
              have hbv1 : b v₁ = -(1 / 60 : ℚ) * ((G.degree w - (deleteVerts G S).degree w : ℕ) : ℚ) := by
                dsimp only [b]; simp [huv1.ne.symm, hdrop1]
              rw [hbv1]
              have hnot32 : ¬ (G.degree w = 3 ∧ leafSurv G S w = 2) := by
                rintro ⟨hw3, hls2⟩
                have := (leafSurv_le_leafCount G S w).trans (h31 w hw3); omega
              exact (phiDropBound_ge_neg_1_60 (hdeg w) hpos hlt (leafSurv_le_degree G S w)
                ((leafSurv_le_leafCount G S w).trans (hl2 w)) hnot32).trans
                (phiDropBound_le_phiSurplus G hdeg S hwS hpos hlt))
      have hI₀_sum : (∑ x ∈ L_u, phiSurplus G (matchingVerts {s(u, v₁)}) x) = 4 / 5 := by
        have ht : ∀ x ∈ L_u, phiSurplus G (matchingVerts {s(u, v₁)}) x = modW 4 1 := fun x hx => by
          have hf := Finset.mem_filter.mp hx
          rw [phiSurplus_leaf_eq G _ ((G.mem_neighborFinset u x).mp hf.1) hf.2 (by rw [matchingVerts_singleton]; simp), hu4]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]; change (leafCount G u : ℚ) * _ = _
        rw [hlu]; norm_num [modW]
      have hbu : b u = 0 := by simp [b]
      have hbv1 : b v₁ = -(1 / 60 : ℚ) := by simp [b, huv1.ne.symm]
      have hcv1 : ((G.neighborFinset v₁).filter (fun t => t ≠ u ∧ t ∉ L_u)).card ≤ 3 := by
        have h1 := Finset.card_le_card (show (G.neighborFinset v₁).filter (fun t => t ≠ u ∧ t ∉ L_u) ⊆
            (G.neighborFinset v₁).erase u from fun t ht =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).1⟩)
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v₁ u).mpr huv1.symm), card_neighborFinset_eq_degree] at h1
        have := hdeg v₁; omega
      have hcv1_mul : (3 : ℚ) * -(1 / 60 : ℚ) ≤
          (((G.neighborFinset v₁).filter (fun t => t ≠ u ∧ t ∉ L_u)).card : ℚ) * -(1 / 60 : ℚ) :=
        mul_le_mul_of_nonpos_right (Nat.cast_le (α := ℚ).mpr hcv1) (by norm_num)
      have hmw : (1 / 4 : ℚ) ≤ modW (G.degree u) (G.degree v₁) := by
        rw [hu4]
        have h1 := modW_ge_four_right (a := 4) (by omega) (by omega) (degree_pos_of_adj G huv1.symm) (hdeg v₁)
        norm_num [modW] at h1; exact h1
      rw [hI₀_sum, hbu, hbv1, mul_zero, add_zero] at hmain
      linarith

/-- Step 1.4: Degree-2 vertex `u` with a leaf (when `∀ x, leafCount G x ≤ 1`). -/
lemma step_phase1_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl1 : ∀ x : V, leafCount G x ≤ 1)
    {u : V} (hu2 : G.degree u = 2) (hlu : leafCount G u = 1) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hlu
  have hl_mem : l ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) := by rw [hl_eq]; simp
  have hul : G.Adj u l := (G.mem_neighborFinset u l).mp (Finset.mem_filter.mp hl_mem).1
  have hl1_deg : G.degree l = 1 := (Finset.mem_filter.mp hl_mem).2
  have hrem_card : ((G.neighborFinset u).erase l).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hl_mem).1, card_neighborFinset_eq_degree, hu2]
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hv_mem : v ∈ (G.neighborFinset u).erase l := by rw [hv_eq]; simp
  have hvl : v ≠ l := (Finset.mem_erase.mp hv_mem).1
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_erase.mp hv_mem).2
  refine ⟨{s(u, v)}, isEdgeMatching_singleton G huv, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  have hmain := deltaModHarmonic_ge_of_single_edge_phi G hdeg huv {l}
    (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp [hul.ne.symm, hvl.symm])
    (fun _ => 0)
    (fun w hw _ => by
      simp only [Finset.sum_const_zero]
      exact phiSurplus_nonneg_of_leafCount_le_one G hdeg hl1 _ (by rw [matchingVerts_singleton]; exact hw))
  have hm21 : modW 2 1 = 2 / 3 := by norm_num [modW]
  rw [Finset.sum_singleton, phiSurplus_leaf_eq G _ hul hl1_deg (by rw [matchingVerts_singleton]; simp),
      hu2, hm21, mul_zero, mul_zero, add_zero, add_zero] at hmain
  have hmw : (1 / 3 : ℚ) ≤ modW 2 (G.degree v) :=
    calc (1 / 3 : ℚ) = modW 2 4 := by norm_num [modW]
      _ ≤ modW 2 (G.degree v) := modW_ge_four_right (by omega) (by omega) (degree_pos_of_adj G huv.symm) (hdeg v)
  linarith

/-- Step 1.5: Two adjacent leaf-bearing vertices `u, v` (with `∀ x, leafCount G x ≤ 1` and
`deg u, deg v ≥ 3`). -/
lemma step_phase1_5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl1 : ∀ x : V, leafCount G x ≤ 1)
    {u v : V} (huv : G.Adj u v) (hu3 : 3 ≤ G.degree u) (hv3 : 3 ≤ G.degree v)
    (hlu : leafCount G u = 1) (hlv : leafCount G v = 1) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  obtain ⟨lu, hlu_eq⟩ := Finset.card_eq_one.mp hlu
  obtain ⟨lv, hlv_eq⟩ := Finset.card_eq_one.mp hlv
  have hlu_mem : lu ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) := by rw [hlu_eq]; simp
  have hlv_mem : lv ∈ (G.neighborFinset v).filter (fun x => G.degree x = 1) := by rw [hlv_eq]; simp
  have hulu : G.Adj u lu := (G.mem_neighborFinset u lu).mp (Finset.mem_filter.mp hlu_mem).1
  have hlu1 : G.degree lu = 1 := (Finset.mem_filter.mp hlu_mem).2
  have hvlv : G.Adj v lv := (G.mem_neighborFinset v lv).mp (Finset.mem_filter.mp hlv_mem).1
  have hlv1 : G.degree lv = 1 := (Finset.mem_filter.mp hlv_mem).2
  have hlulv : lu ≠ lv := fun h => by
    have hvN : v ∈ G.neighborFinset lu := (G.mem_neighborFinset lu v).mpr (h ▸ hvlv.symm)
    rw [neighborFinset_of_degree_one G hulu hlu1, Finset.mem_singleton] at hvN
    exact huv.ne.symm hvN
  refine ⟨{s(u, v)}, isEdgeMatching_singleton G huv, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  have hmain := deltaModHarmonic_ge_of_single_edge_phi G hdeg huv {lu, lv}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      push Not
      rcases hx with rfl | rfl
      · exact ⟨fun h => by rw [h] at hlu1; omega, fun h => by rw [h] at hlu1; omega⟩
      · exact ⟨fun h => by rw [h] at hlv1; omega, fun h => by rw [h] at hlv1; omega⟩)
    (fun _ => 0)
    (fun w hw _ => by
      simp only [Finset.sum_const_zero]
      exact phiSurplus_nonneg_of_leafCount_le_one G hdeg hl1 _ (by rw [matchingVerts_singleton]; exact hw))
  rw [Finset.sum_pair hlulv,
      phiSurplus_leaf_eq G _ hulu hlu1 (by rw [matchingVerts_singleton]; simp),
      phiSurplus_leaf_eq G _ hvlv hlv1 (by rw [matchingVerts_singleton]; simp),
      mul_zero, mul_zero, add_zero, add_zero] at hmain
  have hmw : (1 / 4 : ℚ) ≤ modW (G.degree u) (G.degree v) :=
    calc (1 / 4 : ℚ) = modW 4 4 := by norm_num [modW]
      _ ≤ modW 4 (G.degree v) := modW_ge_four_right (by omega) (by omega) (by omega) (hdeg v)
      _ ≤ modW (G.degree u) (G.degree v) := modW_ge_four (by omega) (hdeg u) (by omega) (hdeg v)
  have hmu : (2 / 5 : ℚ) ≤ modW (G.degree u) 1 :=
    calc (2 / 5 : ℚ) = modW 4 1 := by norm_num [modW]
      _ ≤ modW (G.degree u) 1 := modW_ge_four (by omega) (hdeg u) (by omega) (by omega)
  have hmv : (2 / 5 : ℚ) ≤ modW (G.degree v) 1 :=
    calc (2 / 5 : ℚ) = modW 4 1 := by norm_num [modW]
      _ ≤ modW (G.degree v) 1 := modW_ge_four (by omega) (hdeg v) (by omega) (by omega)
  linarith

/-- Step 1.6a: Leaf-bearing vertex `u` with a degree-2 neighbor `w` lying in a triangle `u-w-z`. -/
lemma step_phase1_6a (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl1 : ∀ x : V, leafCount G x ≤ 1)
    {u w z : V} (hu3 : 3 ≤ G.degree u) (hlu : leafCount G u = 1)
    (hw2 : G.degree w = 2) (hNw : G.neighborFinset w = {u, z}) (huz : G.Adj u z) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hlu
  have hl_mem : l ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) := by rw [hl_eq]; simp
  have hul : G.Adj u l := (G.mem_neighborFinset u l).mp (Finset.mem_filter.mp hl_mem).1
  have hl1_deg : G.degree l = 1 := (Finset.mem_filter.mp hl_mem).2
  have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (by rw [hNw]; simp)
  have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (by rw [hNw]; simp)
  have hz2 : 2 ≤ G.degree z := by
    have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset z := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with h | h <;> rw [h]
      · exact (G.mem_neighborFinset z u).mpr huz.symm
      · exact (G.mem_neighborFinset z w).mpr hwz.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hwu.ne.symm, card_neighborFinset_eq_degree] at hcard; exact hcard
  have hlw : l ≠ w := fun h => by rw [h] at hl1_deg; omega
  refine ⟨{s(u, z)}, isEdgeMatching_singleton G huz, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  have hmain := deltaModHarmonic_ge_of_single_edge_phi G hdeg huz {l, w}
    (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      push Not
      rcases hx with rfl | rfl
      · exact ⟨fun h => by rw [h] at hl1_deg; omega, fun h => by rw [h] at hl1_deg; omega⟩
      · exact ⟨hwu.ne, hwz.ne⟩)
    (fun _ => 0)
    (fun x hx _ => by
      simp only [Finset.sum_const_zero]
      exact phiSurplus_nonneg_of_leafCount_le_one G hdeg hl1 _ (by rw [matchingVerts_singleton]; exact hx))
  have hw_phi : phiSurplus G (matchingVerts {s(u, z)}) w = modW (G.degree u) 2 + modW (G.degree z) 2 := by
    have hwS : w ∉ matchingVerts ({s(u, z)} : Finset (Sym2 V)) := by
      rw [matchingVerts_singleton]; simp [hwu.ne, hwz.ne]
    have hinter : G.neighborFinset w ∩ matchingVerts ({s(u, z)} : Finset (Sym2 V)) = {u, z} := by
      rw [hNw, matchingVerts_singleton, Finset.inter_self]
    have hw0 : (deleteVerts G (matchingVerts {s(u, z)})).degree w = 0 := by
      rw [deleteVerts_degree_of_not_mem G _ hwS, hinter, Finset.card_pair huz.ne, hw2]
    rw [phiSurplus_of_deg_zero G _ hw0, hinter, Finset.sum_pair huz.ne, hw2]
  rw [Finset.sum_pair hlw,
      phiSurplus_leaf_eq G _ hul hl1_deg (by rw [matchingVerts_singleton]; simp),
      hw_phi, mul_zero, mul_zero, add_zero, add_zero] at hmain
  have hmw : (1 / 4 : ℚ) ≤ modW (G.degree u) (G.degree z) :=
    calc (1 / 4 : ℚ) = modW 4 4 := by norm_num [modW]
      _ ≤ modW 4 (G.degree z) := modW_ge_four_right (by omega) (by omega) (by omega) (hdeg z)
      _ ≤ modW (G.degree u) (G.degree z) := modW_ge_four (by omega) (hdeg u) (by omega) (hdeg z)
  have hmu1 : (2 / 5 : ℚ) ≤ modW (G.degree u) 1 :=
    calc (2 / 5 : ℚ) = modW 4 1 := by norm_num [modW]
      _ ≤ modW (G.degree u) 1 := modW_ge_four (by omega) (hdeg u) (by omega) (by omega)
  have hmu2 : (1 / 3 : ℚ) ≤ modW (G.degree u) 2 :=
    calc (1 / 3 : ℚ) = modW 4 2 := by norm_num [modW]
      _ ≤ modW (G.degree u) 2 := modW_ge_four (by omega) (hdeg u) (by omega) (by omega)
  have hmz2 : (1 / 3 : ℚ) ≤ modW (G.degree z) 2 :=
    calc (1 / 3 : ℚ) = modW 4 2 := by norm_num [modW]
      _ ≤ modW (G.degree z) 2 := modW_ge_four (by omega) (hdeg z) (by omega) (by omega)
  linarith

/-! #### Phase 1 Group B: `edgeRho` Charging Steps (1.6b, 1.6c, 1.6d, 1.7a, 1.7b) -/

lemma rhoCharge_eq_sum_of_leafCount_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {x : V} (hl0 : leafCount G x = 0)
    (hlt : (deleteVerts G S).degree x < G.degree x) :
    rhoCharge G S ∅ x =
      ∑ y ∈ (deleteVerts G S).neighborFinset x,
        edgeRho (G.degree x) ((deleteVerts G S).degree x) (G.degree y) := by
  unfold rhoCharge
  dsimp only
  have hne : (deleteVerts G S).degree x ≠ G.degree x := by omega
  have hfilt : ((deleteVerts G S).neighborFinset x).filter (fun y => s(x, y) ∉ (∅ : Finset (Sym2 V))) =
      (deleteVerts G S).neighborFinset x := by simp
  rw [hfilt]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hxy : G.Adj x y := ((deleteVerts G S).mem_neighborFinset x y).mp hy |>.1
  have hy1 : G.degree y ≠ 1 := fun h => by
    have hpos : 0 < leafCount G x :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, h⟩⟩
    omega
  simp [hne, hy1]

lemma rhoCharge_noleaf_drop1_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) (S : Finset V) {x : V}
    (hl0 : leafCount G x = 0) (hx2 : 2 ≤ G.degree x)
    (hdrop : (deleteVerts G S).degree x = G.degree x - 1) :
    rhoCharge G S ∅ x ≤ if G.degree x = 2 then 0 else (42 : ℚ) / 840 := by
  have hx4 := hdeg x
  rw [rhoCharge_eq_sum_of_leafCount_zero G S hl0 (by omega), hdrop]
  have hcard : ((deleteVerts G S).neighborFinset x).card = G.degree x - 1 := by
    rw [card_neighborFinset_eq_degree, hdrop]
  have hx_cases : G.degree x = 2 ∨ G.degree x = 3 ∨ G.degree x = 4 := by omega
  rcases hx_cases with hx | hx | hx
  · rw [hx]; simp only [↓reduceIte, Nat.reduceSub, edgeRho, edgeRho840]; norm_num
  · rw [hx]; simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.reduceSub]
    calc (∑ y ∈ (deleteVerts G S).neighborFinset x, edgeRho 3 2 (G.degree y))
        ≤ ∑ _y ∈ (deleteVerts G S).neighborFinset x, (21 : ℚ) / 840 := by
          refine Finset.sum_le_sum fun y _ => ?_
          unfold edgeRho edgeRho840; split_ifs <;> norm_num
      _ = ((deleteVerts G S).neighborFinset x).card * ((21 : ℚ) / 840) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (42 : ℚ) / 840 := by rw [hcard, hx]; norm_num
  · rw [hx]; simp only [show (4 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.reduceSub]
    calc (∑ y ∈ (deleteVerts G S).neighborFinset x, edgeRho 4 3 (G.degree y))
        ≤ ∑ _y ∈ (deleteVerts G S).neighborFinset x, (14 : ℚ) / 840 := by
          refine Finset.sum_le_sum fun y _ => ?_
          unfold edgeRho edgeRho840; split_ifs <;> norm_num
      _ = ((deleteVerts G S).neighborFinset x).card * ((14 : ℚ) / 840) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (42 : ℚ) / 840 := by rw [hcard, hx]; norm_num

lemma rhoCharge_noleaf_drop2_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) (S : Finset V) {x : V}
    (hl0 : leafCount G x = 0) (hx3 : 3 ≤ G.degree x)
    (hdrop : (deleteVerts G S).degree x = G.degree x - 2) :
    rhoCharge G S ∅ x = if G.degree x = 3 then (21 : ℚ) / 840 else (70 : ℚ) / 840 := by
  have hx4 := hdeg x
  rw [rhoCharge_eq_sum_of_leafCount_zero G S hl0 (by omega), hdrop]
  have hcard : ((deleteVerts G S).neighborFinset x).card = G.degree x - 2 := by
    rw [card_neighborFinset_eq_degree, hdrop]
  have hx_cases : G.degree x = 3 ∨ G.degree x = 4 := by omega
  rcases hx_cases with hx | hx
  · rw [hx]; simp only [↓reduceIte, Nat.reduceSub, edgeRho, edgeRho840, show (1 : ℕ) ≠ 3 by decide]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, hx]; norm_num
  · rw [hx]; simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, Nat.reduceSub, edgeRho, edgeRho840,
      show (2 : ℕ) ≠ 4 by decide]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, hx]; norm_num

lemma rhoCharge_leaf1_drop1_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4) (S : Finset V) {x : V}
    (hl1 : leafCount G x ≤ 1) (hx3 : 3 ≤ G.degree x)
    (hdrop : (deleteVerts G S).degree x = G.degree x - 1)
    {k₂ : ℕ} (hk2 : ((deleteVerts G S).neighborFinset x |>.filter (fun y => G.degree y = 2)).card ≤ k₂) :
    rhoCharge G S ∅ x ≤
      if G.degree x = 3 then (if k₂ = 0 then (70 : ℚ) / 840 else (91 : ℚ) / 840)
      else (if k₂ = 0 then (59 : ℚ) / 840 else (77 : ℚ) / 840) := by
  set G' := deleteVerts G S
  set N' := G'.neighborFinset x
  set F1 := N'.filter (fun y => G.degree y = 1)
  set F2 := N'.filter (fun y => G.degree y = 2)
  set F3 := N'.filter (fun y => G.degree y ≠ 1 ∧ G.degree y ≠ 2)
  have hdisj23 : Disjoint F2 F3 := by
    rw [Finset.disjoint_left]; intro y h2 h3
    exact (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h2).2
  have hdisj1 : Disjoint F1 (F2 ∪ F3) := by
    rw [Finset.disjoint_left]; intro y h1 h23
    have hy1 := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h23 with h2 | h3
    · have hy2 := (Finset.mem_filter.mp h2).2; omega
    · exact (Finset.mem_filter.mp h3).2.1 hy1
  have hpart_eq : N' = F1 ∪ (F2 ∪ F3) := by
    ext y; simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter]
    by_cases hy : y ∈ N'
    · by_cases h1 : G.degree y = 1
      · simp [hy, h1]
      · by_cases h2 : G.degree y = 2 <;> simp [hy, h1, h2]
    · simp [hy]
  have hcard_sum : F1.card + F2.card + F3.card = G'.degree x := by
    rw [← card_neighborFinset_eq_degree G' x]
    change F1.card + F2.card + F3.card = N'.card
    rw [hpart_eq, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj23, add_assoc]
  have hF1_le : F1.card ≤ 1 := (leafSurv_le_leafCount G S x).trans hl1
  have hF2_le : F2.card ≤ k₂ := hk2
  have hx4 := hdeg x
  have hdrop' : G'.degree x = G.degree x - 1 := hdrop
  have hne : G'.degree x ≠ G.degree x := by omega
  have hfilt : N'.filter (fun y => s(x, y) ∉ (∅ : Finset (Sym2 V))) = N' := by simp
  have hrho_split : rhoCharge G S ∅ x =
      (F1.card : ℚ) * (penF (G.degree x) 1 - penF (G'.degree x) 1) +
      (F2.card : ℚ) * edgeRho (G.degree x) (G'.degree x) 2 +
      (∑ y ∈ F3, edgeRho (G.degree x) (G'.degree x) (G.degree y)) := by
    unfold rhoCharge
    change (∑ y ∈ N'.filter (fun y => s(x, y) ∉ (∅ : Finset (Sym2 V))),
      if G'.degree x = G.degree x then 0
      else if G.degree y = 1 then penF (G.degree x) 1 - penF (G'.degree x) 1
      else edgeRho (G.degree x) (G'.degree x) (G.degree y)) = _
    rw [hfilt, hpart_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj23, ← add_assoc]
    have h1 : (∑ y ∈ F1, if G'.degree x = G.degree x then 0
        else if G.degree y = 1 then penF (G.degree x) 1 - penF (G'.degree x) 1
        else edgeRho (G.degree x) (G'.degree x) (G.degree y)) =
        (F1.card : ℚ) * (penF (G.degree x) 1 - penF (G'.degree x) 1) := by
      have ht : ∀ y ∈ F1, (if G'.degree x = G.degree x then 0
          else if G.degree y = 1 then penF (G.degree x) 1 - penF (G'.degree x) 1
          else edgeRho (G.degree x) (G'.degree x) (G.degree y)) =
          penF (G.degree x) 1 - penF (G'.degree x) 1 := fun y hy => by
        simp [hne, (Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ y ∈ F2, if G'.degree x = G.degree x then 0
        else if G.degree y = 1 then penF (G.degree x) 1 - penF (G'.degree x) 1
        else edgeRho (G.degree x) (G'.degree x) (G.degree y)) =
        (F2.card : ℚ) * edgeRho (G.degree x) (G'.degree x) 2 := by
      have ht : ∀ y ∈ F2, (if G'.degree x = G.degree x then 0
          else if G.degree y = 1 then penF (G.degree x) 1 - penF (G'.degree x) 1
          else edgeRho (G.degree x) (G'.degree x) (G.degree y)) =
          edgeRho (G.degree x) (G'.degree x) 2 := fun y hy => by
        have hy2 := (Finset.mem_filter.mp hy).2
        simp [hne, hy2]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ y ∈ F3, if G'.degree x = G.degree x then 0
        else if G.degree y = 1 then penF (G.degree x) 1 - penF (G'.degree x) 1
        else edgeRho (G.degree x) (G'.degree x) (G.degree y)) =
        ∑ y ∈ F3, edgeRho (G.degree x) (G'.degree x) (G.degree y) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      simp [hne, (Finset.mem_filter.mp hy).2.1]
    rw [h1, h2, h3]
  rw [hrho_split]
  have hx_cases : G.degree x = 3 ∨ G.degree x = 4 := by omega
  rcases hx_cases with hx | hx
  · have hd' : G'.degree x = 2 := by omega
    rw [hx, hd']; simp only [↓reduceIte]
    have h3 : (∑ y ∈ F3, edgeRho 3 2 (G.degree y)) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hy2 := (Finset.mem_filter.mp hy).2.2
      simp [edgeRho, edgeRho840, hy2]
    rw [h3, add_zero]
    have hp : penF 3 1 - penF 2 1 = 70 / 840 := by norm_num [penF, modW]
    have he : edgeRho 3 2 2 = 21 / 840 := by norm_num [edgeRho, edgeRho840]
    rw [hp, he]
    split_ifs with hk0
    · have hnat : 70 * F1.card + 21 * F2.card ≤ 70 := by omega
      have hq : (70 : ℚ) * (F1.card : ℚ) + 21 * (F2.card : ℚ) ≤ 70 := by exact_mod_cast hnat
      linarith
    · have hnat : 70 * F1.card + 21 * F2.card ≤ 91 := by omega
      have hq : (70 : ℚ) * (F1.card : ℚ) + 21 * (F2.card : ℚ) ≤ 91 := by exact_mod_cast hnat
      linarith
  · have hd' : G'.degree x = 3 := by omega
    rw [hx, hd']; simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
    have h3 : (∑ y ∈ F3, edgeRho 4 3 (G.degree y)) = (F3.card : ℚ) * ((5 : ℚ) / 840) := by
      have ht : ∀ y ∈ F3, edgeRho 4 3 (G.degree y) = (5 : ℚ) / 840 := fun y hy => by
        have hy2 := (Finset.mem_filter.mp hy).2.2
        simp [edgeRho, edgeRho840, hy2]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
    rw [h3]
    have hp : penF 4 1 - penF 3 1 = 49 / 840 := by norm_num [penF, modW]
    have he : edgeRho 4 3 2 = 14 / 840 := by norm_num [edgeRho, edgeRho840]
    rw [hp, he]
    split_ifs with hk0
    · have hnat : 49 * F1.card + 14 * F2.card + 5 * F3.card ≤ 59 := by omega
      have hq : (49 : ℚ) * (F1.card : ℚ) + 14 * (F2.card : ℚ) + 5 * (F3.card : ℚ) ≤ 59 := by exact_mod_cast hnat
      linarith
    · have hnat : 49 * F1.card + 14 * F2.card + 5 * F3.card ≤ 77 := by omega
      have hq : (49 : ℚ) * (F1.card : ℚ) + 14 * (F2.card : ℚ) + 5 * (F3.card : ℚ) ≤ 77 := by exact_mod_cast hnat
      linarith

/-- Shared penalty decomposition for Steps 1.6b, 1.6c, 1.6d: deleting `S = {u, w}` where `u` has
leaf `l` and degree-2 neighbor `w` (`N(w) = {u, z}`, `¬ G.Adj u z`). -/
lemma phase1_6_common_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    {u w z l : V} (huw : G.Adj u w) (hw2 : G.degree w = 2)
    (hNw : G.neighborFinset w = {u, z}) (huz_ne : u ≠ z) (hnot_uz : ¬ G.Adj u z)
    (hul : G.Adj u l) (hl1 : G.degree l = 1) :
    let S := matchingVerts ({s(u, w)} : Finset (Sym2 V))
    let G' := deleteVerts G S
    let R := ((G.neighborFinset u).erase w).erase l
    1 - (modHarmonic G - modHarmonic G') ≤
      (penF (G.degree u) 1 + penF (G.degree u) 2 +
        (penF 2 (G.degree z) + rhoCharge G S ∅ z) +
        ∑ v ∈ R, (penF (G.degree u) (G.degree v) + rhoCharge G S ∅ v)) - 1 / 2 := by
  intro S G' R
  have hM := isEdgeMatching_singleton G huw
  have heq := deltaModHarmonic_sub_card_eq G hM
  rw [Finset.card_singleton, Nat.cast_one] at heq
  have hpen := totalPenalty_sub_le_of_edgeRho G hdeg S ∅ (Finset.empty_subset _)
  simp only [Finset.sum_empty, add_zero] at hpen
  obtain ⟨hdel, hv_deg, _, _, hX_sub⟩ := deleteVerts_deg2_edge_decomp G huw hNw huz_ne hnot_uz
  have hlw : l ≠ w := fun h => by rw [h] at hl1; omega
  have hl_er : l ∈ (G.neighborFinset u).erase w :=
    Finset.mem_erase.mpr ⟨hlw, (G.mem_neighborFinset u l).mpr hul⟩
  have hl_ns : l ∉ S := (hv_deg l hl_er).1
  have hl_0 : G'.degree l = 0 := by
    have h := (hv_deg l hl_er).2
    change G'.degree l = G.degree l - 1 at h
    omega
  have hI_ge : (1 : ℚ) / 2 ≤
      ((Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) / 2 := by
    have h1 : 1 ≤ (Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card :=
      Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_ns, by omega, hl_0⟩⟩
    have hq : (1 : ℚ) ≤ _ := Nat.cast_le (α := ℚ).mpr h1
    linarith
  have hNu_sum : (∑ v ∈ G.neighborFinset u, penF (G.degree u) (G.degree v)) =
      penF (G.degree u) 2 + penF (G.degree u) 1 + ∑ v ∈ R, penF (G.degree u) (G.degree v) := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset u w).mpr huw),
        Finset.sum_insert (Finset.notMem_erase w _),
        ← Finset.insert_erase hl_er,
        Finset.sum_insert (Finset.notMem_erase l _), hw2, hl1]
    ring
  have hX_sub' : Finset.univ.filter (fun x : V => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x) ⊆
      insert z R := by
    intro x hx
    have h1 := hX_sub hx
    have hf := Finset.mem_filter.mp hx
    simp only [Finset.mem_insert] at h1 ⊢
    rcases h1 with rfl | hmem
    · exact Or.inl rfl
    · right
      refine Finset.mem_erase.mpr ⟨fun hxl => ?_, hmem⟩
      rw [hxl] at hf; omega
  have hz_not_R : z ∉ R := fun hz =>
    hnot_uz ((G.mem_neighborFinset u z).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2)
  have hrho_le : (∑ x ∈ Finset.univ.filter (fun x : V => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
        rhoCharge G S ∅ x) ≤
      rhoCharge G S ∅ z + ∑ v ∈ R, rhoCharge G S ∅ v := by
    calc _ ≤ ∑ x ∈ insert z R, rhoCharge G S ∅ x :=
            Finset.sum_le_sum_of_subset_of_nonneg hX_sub' fun x _ _ => rhoCharge_nonneg G hdeg S ∅ x
      _ = rhoCharge G S ∅ z + ∑ v ∈ R, rhoCharge G S ∅ v := Finset.sum_insert hz_not_R
  rw [Finset.sum_add_distrib]
  rw [hw2, hNu_sum] at hdel
  linarith

/-- Step 1.6b: Degree-3 leaf-bearing vertex `u` with a degree-2 neighbor `w` (no 1.4, 1.5, 1.6a). -/
lemma step_phase1_6b (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl1 : ∀ x : V, leafCount G x ≤ 1)
    (h14 : ∀ x : V, G.degree x = 2 → leafCount G x = 0)
    (h15 : ∀ a b : V, G.Adj a b → leafCount G a = 1 → leafCount G b = 0)
    (h16a : ∀ a b c : V, leafCount G a = 1 → G.degree b = 2 → G.neighborFinset b = {a, c} → ¬ G.Adj a c)
    {u : V} (hu3 : G.degree u = 3) (hlu : leafCount G u = 1) (hk2 : 0 < deg2Count G u) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hlu
  have hl_mem : l ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) := by rw [hl_eq]; simp
  have hul : G.Adj u l := (G.mem_neighborFinset u l).mp (Finset.mem_filter.mp hl_mem).1
  have hl1_deg : G.degree l = 1 := (Finset.mem_filter.mp hl_mem).2
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hk2
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_filter.mp hw_mem).1
  have hw2 : G.degree w = 2 := (Finset.mem_filter.mp hw_mem).2
  have hcw : ((G.neighborFinset w).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr huw.symm), card_neighborFinset_eq_degree, hw2]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcw
  have hz_mem : z ∈ (G.neighborFinset w).erase u := by rw [hz_eq]; simp
  have huz_ne : u ≠ z := (Finset.mem_erase.mp hz_mem).1.symm
  have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_erase.mp hz_mem).2
  have hNw : G.neighborFinset w = {u, z} := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset w u).mpr huw.symm), hz_eq]
  have hnot_uz : ¬ G.Adj u z := h16a u w z hlu hw2 hNw
  refine ⟨{s(u, w)}, isEdgeMatching_singleton G huw, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  set S := matchingVerts ({s(u, w)} : Finset (Sym2 V))
  set R := ((G.neighborFinset u).erase w).erase l
  have hbound := phase1_6_common_bound G hdeg huw hw2 hNw huz_ne hnot_uz hul hl1_deg
  dsimp only at hbound
  obtain ⟨_, hv_deg, ⟨_, hz_deg⟩, _, _⟩ := deleteVerts_deg2_edge_decomp G huw hNw huz_ne hnot_uz
  have hlw : l ≠ w := fun h => by rw [h] at hl1_deg; omega
  have hR_card : R.card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlw, (G.mem_neighborFinset u l).mpr hul⟩),
        Finset.card_erase_of_mem ((G.mem_neighborFinset u w).mpr huw), card_neighborFinset_eq_degree, hu3]
  obtain ⟨y, hR_eq⟩ := Finset.card_eq_one.mp hR_card
  have hy_R : y ∈ R := by rw [hR_eq]; simp
  have hyl : y ≠ l := (Finset.mem_erase.mp hy_R).1
  have hy_er : y ∈ (G.neighborFinset u).erase w := (Finset.mem_erase.mp hy_R).2
  have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (Finset.mem_erase.mp hy_er).2
  have hy_ge2 : 2 ≤ G.degree y := by
    have h1 := degree_pos_of_adj G huy.symm
    have hne1 : G.degree y ≠ 1 := fun h => by
      have hm : y ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, h⟩
      rw [hl_eq, Finset.mem_singleton] at hm; exact hyl hm
    omega
  have hy_cost : penF 3 (G.degree y) + rhoCharge G S ∅ y ≤ 47 / 840 := by
    have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h15 u y huy hlu) hy_ge2 (hv_deg y hy_er).2
    have hy4 := hdeg y
    interval_cases (G.degree y) <;> norm_num [penF, modW] at hrho ⊢ <;> linarith
  have hz_ge2 : 2 ≤ G.degree z := by
    have h1 := degree_pos_of_adj G hwz.symm
    have hne1 : G.degree z ≠ 1 := fun h => by
      have hpos : 0 < leafCount G w :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w z).mpr hwz, h⟩⟩
      have := h14 w hw2; omega
    omega
  have hz_cost : penF 2 (G.degree z) + rhoCharge G S ∅ z ≤ 112 / 840 := by
    have hz4 := hdeg z
    by_cases hz2 : G.degree z = 2
    · have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h14 z hz2) hz_ge2 hz_deg
      rw [hz2] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
    · have hrho := rhoCharge_leaf1_drop1_le G hdeg S (hl1 z) (by omega) hz_deg
        (k₂ := 3) (by
          have h1 := (Finset.card_filter_le ((deleteVerts G S).neighborFinset z) (fun t => G.degree t = 2)).trans
            (by rw [card_neighborFinset_eq_degree, hz_deg]; omega : ((deleteVerts G S).neighborFinset z).card ≤ 3)
          exact h1)
      have hz_cases : G.degree z = 3 ∨ G.degree z = 4 := by omega
      rcases hz_cases with hz3 | hz4'
      · rw [hz3] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
      · rw [hz4'] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
  have hp31 : penF 3 1 = 140 / 840 := by norm_num [penF, modW]
  have hp32 : penF 3 2 = 21 / 840 := by norm_num [penF, modW]
  rw [show ((G.neighborFinset u).erase w).erase l = R from rfl, hR_eq, Finset.sum_singleton, hu3, hp31, hp32] at hbound
  linarith

/-- Step 1.6c: Degree-4 leaf-bearing vertex `u` with at least two degree-2 neighbors (no 1.4–1.6b). -/
lemma step_phase1_6c (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl1 : ∀ x : V, leafCount G x ≤ 1)
    (h14 : ∀ x : V, G.degree x = 2 → leafCount G x = 0)
    (h15 : ∀ a b : V, G.Adj a b → leafCount G a = 1 → leafCount G b = 0)
    (h16a : ∀ a b c : V, leafCount G a = 1 → G.degree b = 2 → G.neighborFinset b = {a, c} → ¬ G.Adj a c)
    (h16b : ∀ a : V, G.degree a = 3 → leafCount G a = 1 → deg2Count G a = 0)
    {u : V} (hu4 : G.degree u = 4) (hlu : leafCount G u = 1) (hk2 : 2 ≤ deg2Count G u) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hlu
  have hl_mem : l ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) := by rw [hl_eq]; simp
  have hul : G.Adj u l := (G.mem_neighborFinset u l).mp (Finset.mem_filter.mp hl_mem).1
  have hl1_deg : G.degree l = 1 := (Finset.mem_filter.mp hl_mem).2
  set W2 := (G.neighborFinset u).filter (fun x => G.degree x = 2)
  have hW2_card : 2 ≤ W2.card := hk2
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega : 0 < W2.card)
  obtain ⟨w₂, hw2_mem⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw_mem]; omega : 0 < (W2.erase w).card)
  have hw2_ne : w₂ ≠ w := (Finset.mem_erase.mp hw2_mem).1
  have hw2_W : w₂ ∈ W2 := (Finset.mem_erase.mp hw2_mem).2
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_filter.mp hw_mem).1
  have hw_deg : G.degree w = 2 := (Finset.mem_filter.mp hw_mem).2
  have huw2 : G.Adj u w₂ := (G.mem_neighborFinset u w₂).mp (Finset.mem_filter.mp hw2_W).1
  have hw2_deg : G.degree w₂ = 2 := (Finset.mem_filter.mp hw2_W).2
  have hcw : ((G.neighborFinset w).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr huw.symm), card_neighborFinset_eq_degree, hw_deg]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcw
  have hz_mem : z ∈ (G.neighborFinset w).erase u := by rw [hz_eq]; simp
  have huz_ne : u ≠ z := (Finset.mem_erase.mp hz_mem).1.symm
  have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_erase.mp hz_mem).2
  have hNw : G.neighborFinset w = {u, z} := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset w u).mpr huw.symm), hz_eq]
  have hnot_uz : ¬ G.Adj u z := h16a u w z hlu hw_deg hNw
  refine ⟨{s(u, w)}, isEdgeMatching_singleton G huw, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  set S := matchingVerts ({s(u, w)} : Finset (Sym2 V))
  set R := ((G.neighborFinset u).erase w).erase l
  have hbound := phase1_6_common_bound G hdeg huw hw_deg hNw huz_ne hnot_uz hul hl1_deg
  dsimp only at hbound
  obtain ⟨_, hv_deg, ⟨_, hz_deg⟩, _, _⟩ := deleteVerts_deg2_edge_decomp G huw hNw huz_ne hnot_uz
  have hlw : l ≠ w := fun h => by rw [h] at hl1_deg; omega
  have hw2l : w₂ ≠ l := fun h => by rw [h] at hw2_deg; omega
  have hw2_R : w₂ ∈ R :=
    Finset.mem_erase.mpr ⟨hw2l, Finset.mem_erase.mpr ⟨hw2_ne, (G.mem_neighborFinset u w₂).mpr huw2⟩⟩
  have hR_card : R.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlw, (G.mem_neighborFinset u l).mpr hul⟩),
        Finset.card_erase_of_mem ((G.mem_neighborFinset u w).mpr huw), card_neighborFinset_eq_degree, hu4]
  have hRy_card : (R.erase w₂).card = 1 := by rw [Finset.card_erase_of_mem hw2_R, hR_card]
  obtain ⟨y, hRy_eq⟩ := Finset.card_eq_one.mp hRy_card
  have hy_er2 : y ∈ R.erase w₂ := by rw [hRy_eq]; simp
  have hyw2 : y ≠ w₂ := (Finset.mem_erase.mp hy_er2).1
  have hy_R : y ∈ R := (Finset.mem_erase.mp hy_er2).2
  have hR_eq : R = {w₂, y} := by rw [← Finset.insert_erase hw2_R, hRy_eq]
  have hyl : y ≠ l := (Finset.mem_erase.mp hy_R).1
  have hy_er : y ∈ (G.neighborFinset u).erase w := (Finset.mem_erase.mp hy_R).2
  have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (Finset.mem_erase.mp hy_er).2
  have hw2_er : w₂ ∈ (G.neighborFinset u).erase w := (Finset.mem_erase.mp hw2_R).2
  have hw2_cost : penF 4 (G.degree w₂) + rhoCharge G S ∅ w₂ ≤ 35 / 840 := by
    have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h15 u w₂ huw2 hlu) (by omega) (hv_deg w₂ hw2_er).2
    rw [hw2_deg] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
  have hy_ge2 : 2 ≤ G.degree y := by
    have h1 := degree_pos_of_adj G huy.symm
    have hne1 : G.degree y ≠ 1 := fun h => by
      have hm : y ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, h⟩
      rw [hl_eq, Finset.mem_singleton] at hm; exact hyl hm
    omega
  have hy_cost : penF 4 (G.degree y) + rhoCharge G S ∅ y ≤ 47 / 840 := by
    have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h15 u y huy hlu) hy_ge2 (hv_deg y hy_er).2
    have hy4 := hdeg y
    interval_cases (G.degree y) <;> norm_num [penF, modW] at hrho ⊢ <;> linarith
  have hz_ge2 : 2 ≤ G.degree z := by
    have h1 := degree_pos_of_adj G hwz.symm
    have hne1 : G.degree z ≠ 1 := fun h => by
      have hpos : 0 < leafCount G w :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w z).mpr hwz, h⟩⟩
      have := h14 w hw_deg; omega
    omega
  have hz_cost : penF 2 (G.degree z) + rhoCharge G S ∅ z ≤ 112 / 840 := by
    have hz4 := hdeg z
    have hz_cases : G.degree z = 2 ∨ G.degree z = 3 ∨ G.degree z = 4 := by omega
    rcases hz_cases with hz2 | hz3 | hz4'
    · have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h14 z hz2) hz_ge2 hz_deg
      rw [hz2] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
    · -- Since G.Adj z w and G.degree w = 2, h16b forces leafCount G z = 0!
      have hzl0 : leafCount G z = 0 := by
        have hpos2 : 0 < deg2Count G z :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset z w).mpr hwz.symm, hw_deg⟩⟩
        have hle := hl1 z
        by_contra hne0
        have := h16b z hz3 (by omega); omega
      have hrho := rhoCharge_noleaf_drop1_le G hdeg S hzl0 hz_ge2 hz_deg
      rw [hz3] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
    · have hrho := rhoCharge_leaf1_drop1_le G hdeg S (hl1 z) (by omega) hz_deg
        (k₂ := 3) ((Finset.card_filter_le _ _).trans (by rw [card_neighborFinset_eq_degree, hz_deg]; omega))
      rw [hz4'] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
  have hp41 : penF 4 1 = 189 / 840 := by norm_num [penF, modW]
  have hp42 : penF 4 2 = 35 / 840 := by norm_num [penF, modW]
  rw [show ((G.neighborFinset u).erase w).erase l = R from rfl, hR_eq, Finset.sum_pair hyw2.symm, hu4, hp41, hp42] at hbound
  linarith

/-- Step 1.6d: Degree-4 leaf-bearing vertex `u` with a unique degree-2 neighbor `w` (no 1.4–1.6c). -/
lemma step_phase1_6d (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl1 : ∀ x : V, leafCount G x ≤ 1)
    (h14 : ∀ x : V, G.degree x = 2 → leafCount G x = 0)
    (h15 : ∀ a b : V, G.Adj a b → leafCount G a = 1 → leafCount G b = 0)
    (h16a : ∀ a b c : V, leafCount G a = 1 → G.degree b = 2 → G.neighborFinset b = {a, c} → ¬ G.Adj a c)
    (h16b : ∀ a : V, G.degree a = 3 → leafCount G a = 1 → deg2Count G a = 0)
    (h16c : ∀ a : V, G.degree a = 4 → leafCount G a = 1 → deg2Count G a ≤ 1)
    {u : V} (hu4 : G.degree u = 4) (hlu : leafCount G u = 1) (hk2 : deg2Count G u = 1) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hlu
  have hl_mem : l ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) := by rw [hl_eq]; simp
  have hul : G.Adj u l := (G.mem_neighborFinset u l).mp (Finset.mem_filter.mp hl_mem).1
  have hl1_deg : G.degree l = 1 := (Finset.mem_filter.mp hl_mem).2
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hk2
  have hw_mem : w ∈ (G.neighborFinset u).filter (fun x => G.degree x = 2) := by rw [hw_eq]; simp
  have huw : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_filter.mp hw_mem).1
  have hw_deg : G.degree w = 2 := (Finset.mem_filter.mp hw_mem).2
  have hcw : ((G.neighborFinset w).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr huw.symm), card_neighborFinset_eq_degree, hw_deg]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcw
  have hz_mem : z ∈ (G.neighborFinset w).erase u := by rw [hz_eq]; simp
  have huz_ne : u ≠ z := (Finset.mem_erase.mp hz_mem).1.symm
  have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_erase.mp hz_mem).2
  have hNw : G.neighborFinset w = {u, z} := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset w u).mpr huw.symm), hz_eq]
  have hnot_uz : ¬ G.Adj u z := h16a u w z hlu hw_deg hNw
  refine ⟨{s(u, w)}, isEdgeMatching_singleton G huw, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  set S := matchingVerts ({s(u, w)} : Finset (Sym2 V))
  set R := ((G.neighborFinset u).erase w).erase l
  have hbound := phase1_6_common_bound G hdeg huw hw_deg hNw huz_ne hnot_uz hul hl1_deg
  dsimp only at hbound
  obtain ⟨_, hv_deg, ⟨_, hz_deg⟩, _, _⟩ := deleteVerts_deg2_edge_decomp G huw hNw huz_ne hnot_uz
  have hlw : l ≠ w := fun h => by rw [h] at hl1_deg; omega
  have hR_card : R.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlw, (G.mem_neighborFinset u l).mpr hul⟩),
        Finset.card_erase_of_mem ((G.mem_neighborFinset u w).mpr huw), card_neighborFinset_eq_degree, hu4]
  have hR_sum : (∑ v ∈ R, (penF 4 (G.degree v) + rhoCharge G S ∅ v)) ≤ 94 / 840 := by
    calc (∑ v ∈ R, (penF 4 (G.degree v) + rhoCharge G S ∅ v))
        ≤ ∑ _v ∈ R, (47 : ℚ) / 840 := by
          refine Finset.sum_le_sum fun y hy_R => ?_
          have hyl : y ≠ l := (Finset.mem_erase.mp hy_R).1
          have hy_er : y ∈ (G.neighborFinset u).erase w := (Finset.mem_erase.mp hy_R).2
          have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (Finset.mem_erase.mp hy_er).2
          have hy_ge2 : 2 ≤ G.degree y := by
            have h1 := degree_pos_of_adj G huy.symm
            have hne1 : G.degree y ≠ 1 := fun h => by
              have hm : y ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) :=
                Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, h⟩
              rw [hl_eq, Finset.mem_singleton] at hm; exact hyl hm
            omega
          have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h15 u y huy hlu) hy_ge2 (hv_deg y hy_er).2
          have hy4 := hdeg y
          interval_cases (G.degree y) <;> norm_num [penF, modW] at hrho ⊢ <;> linarith
      _ = (R.card : ℚ) * ((47 : ℚ) / 840) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 94 / 840 := by rw [hR_card]; norm_num
  have hz_ge2 : 2 ≤ G.degree z := by
    have h1 := degree_pos_of_adj G hwz.symm
    have hne1 : G.degree z ≠ 1 := fun h => by
      have hpos : 0 < leafCount G w :=
        Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w z).mpr hwz, h⟩⟩
      have := h14 w hw_deg; omega
    omega
  have hz_cost : penF 2 (G.degree z) + rhoCharge G S ∅ z ≤ 94 / 840 := by
    have hz4 := hdeg z
    have hz_cases : G.degree z = 2 ∨ G.degree z = 3 ∨ G.degree z = 4 := by omega
    rcases hz_cases with hz2 | hz3 | hz4'
    · have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h14 z hz2) hz_ge2 hz_deg
      rw [hz2] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
    · have hzl0 : leafCount G z = 0 := by
        have hpos2 : 0 < deg2Count G z :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset z w).mpr hwz.symm, hw_deg⟩⟩
        have hle := hl1 z
        by_contra hne0
        have := h16b z hz3 (by omega); omega
      have hrho := rhoCharge_noleaf_drop1_le G hdeg S hzl0 hz_ge2 hz_deg
      rw [hz3] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
    · by_cases hzl0 : leafCount G z = 0
      · have hrho := rhoCharge_noleaf_drop1_le G hdeg S hzl0 hz_ge2 hz_deg
        rw [hz4'] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
      · -- z has leafCount = 1 and deg = 4, so deg2Count G z ≤ 1; since w ∈ S is a deg-2 nb of z,
        -- z has ZERO surviving deg-2 neighbors in G'!
        have hzl1 : leafCount G z = 1 := by have := hl1 z; omega
        have hk2z : deg2Count G z ≤ 1 := h16c z hz4' hzl1
        have hw_in_z : w ∈ (G.neighborFinset z).filter (fun t => G.degree t = 2) :=
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset z w).mpr hwz.symm, hw_deg⟩
        have hsurv2_zero : ((deleteVerts G S).neighborFinset z |>.filter (fun t => G.degree t = 2)).card ≤ 0 := by
          have hsub : ((deleteVerts G S).neighborFinset z).filter (fun t => G.degree t = 2) ⊆
              ((G.neighborFinset z).filter (fun t => G.degree t = 2)).erase w := by
            intro t ht
            have hf := Finset.mem_filter.mp ht
            have hadj := ((deleteVerts G S).mem_neighborFinset z t).mp hf.1
            have htw : t ≠ w := fun h => hadj.2.2 (by rw [h]; simp [S, matchingVerts_singleton])
            exact Finset.mem_erase.mpr ⟨htw, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset z t).mpr hadj.1, hf.2⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hw_in_z] at hc
          change _ ≤ deg2Count G z - 1 at hc; omega
        have hrho := rhoCharge_leaf1_drop1_le G hdeg S (hl1 z) (by omega) hz_deg hsurv2_zero
        rw [hz4'] at hrho ⊢; norm_num [penF, modW] at hrho ⊢; linarith
  have hp41 : penF 4 1 = 189 / 840 := by norm_num [penF, modW]
  have hp42 : penF 4 2 = 35 / 840 := by norm_num [penF, modW]
  rw [hu4, hp41, hp42] at hbound
  linarith

/-- Exact deleted-edge penalty sum when deleting a single edge `S = {u, y}`. -/
lemma sum_deleteVerts_single_edge_penF (G : SimpleGraph V) [DecidableRel G.Adj]
    {u y : V} (huy : G.Adj u y) :
    let S := matchingVerts ({s(u, y)} : Finset (Sym2 V))
    (∑ e ∈ G.edgeFinset \ (deleteVerts G S).edgeFinset, edgePenF G e) =
      (∑ v ∈ G.neighborFinset u, penF (G.degree u) (G.degree v)) +
      (∑ v ∈ (G.neighborFinset y).erase u, penF (G.degree y) (G.degree v)) := by
  intro S
  have hS : S = {u, y} := matchingVerts_singleton u y
  have hdel_eq : G.edgeFinset \ (deleteVerts G S).edgeFinset =
      ((G.neighborFinset u).image (fun v => s(u, v))) ∪
      (((G.neighborFinset y).erase u).image (fun v => s(y, v))) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_sdiff, mem_deleteVerts_edgeFinset]
      simp only [not_and, not_forall, not_not, Finset.mem_union, Finset.mem_image,
        Finset.mem_erase, mem_neighborFinset, mem_edgeFinset]
      constructor
      · rintro ⟨hab, hhit⟩
        obtain ⟨x, hx, hxS⟩ := hhit hab
        rw [hS] at hxS; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · rcases hxS with hxu | hxy
          · rw [hxu] at hab ⊢; left; exact ⟨b, hab, rfl⟩
          · rw [hxy] at hab ⊢
            by_cases hbu : b = u
            · left; rw [hbu] at hab ⊢; exact ⟨y, hab.symm, Sym2.eq_swap⟩
            · right; exact ⟨b, ⟨hbu, hab⟩, rfl⟩
        · rcases hxS with hxu | hxy
          · rw [hxu] at hab ⊢; left; exact ⟨a, hab.symm, Sym2.eq_swap⟩
          · rw [hxy] at hab ⊢
            by_cases hau : a = u
            · left; rw [hau] at hab ⊢; exact ⟨y, hab, rfl⟩
            · right; exact ⟨a, ⟨hau, hab.symm⟩, Sym2.eq_swap⟩
      · rintro (⟨v, huv, heq⟩ | ⟨v, ⟨_, hyv⟩, heq⟩)
        · rw [← heq]; exact ⟨huv, fun _ => ⟨u, Sym2.mem_mk_left u v, by rw [hS]; simp⟩⟩
        · rw [← heq]; exact ⟨hyv, fun _ => ⟨y, Sym2.mem_mk_left y v, by rw [hS]; simp⟩⟩
  have hdisj : Disjoint ((G.neighborFinset u).image (fun v => s(u, v)))
      (((G.neighborFinset y).erase u).image (fun v => s(y, v))) := by
    rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v₂, hv₂, heq⟩ := Finset.mem_image.mp h2
    have hv2u : v₂ ≠ u := (Finset.mem_erase.mp hv₂).1
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨_, h⟩
    · exact huy.ne h.symm
    · exact hv2u h
  have hinj_u : Set.InjOn (fun v : V => s(u, v)) (G.neighborFinset u : Set V) := by
    intro v₁ _ v₂ _ heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  have hinj_y : Set.InjOn (fun v : V => s(y, v)) ((G.neighborFinset y).erase u : Set V) := by
    intro v₁ _ v₂ _ heq; rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  rw [hdel_eq, Finset.sum_union hdisj, Finset.sum_image hinj_u, Finset.sum_image hinj_y]
  rfl

/-- Exact surviving degree of `x ∉ {u, y}` when deleting a single edge `S = {u, y}`. -/
lemma deleteVerts_single_edge_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {u y x : V} (huy : G.Adj u y) (hx : x ∉ ({u, y} : Finset V)) :
    (deleteVerts G (matchingVerts {s(u, y)})).degree x =
      G.degree x - (if G.Adj u x then 1 else 0) - (if G.Adj y x then 1 else 0) := by
  have hxS : x ∉ matchingVerts ({s(u, y)} : Finset (Sym2 V)) := by rw [matchingVerts_singleton]; exact hx
  rw [deleteVerts_degree_of_not_mem G _ hxS, matchingVerts_singleton]
  have hc : (G.neighborFinset x ∩ {u, y}).card =
      (if G.Adj u x then 1 else 0) + (if G.Adj y x then 1 else 0) := by
    by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj y x
    · have heq : G.neighborFinset x ∩ {u, y} = {u, y} := by
        ext t; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨h1.symm, Or.inl rfl⟩
          · exact ⟨h2.symm, Or.inr rfl⟩
      rw [heq, Finset.card_pair huy.ne]; simp [h1, h2]
    · have heq : G.neighborFinset x ∩ {u, y} = {u} := by
        ext t; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxt, rfl | rfl⟩
          · rfl
          · exact absurd hxt.symm h2
        · rintro rfl; exact ⟨h1.symm, Or.inl rfl⟩
      rw [heq, Finset.card_singleton]; simp [h1, h2]
    · have heq : G.neighborFinset x ∩ {u, y} = {y} := by
        ext t; simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hxt, rfl | rfl⟩
          · exact absurd hxt.symm h1
          · rfl
        · rintro rfl; exact ⟨h2.symm, Or.inr rfl⟩
      rw [heq, Finset.card_singleton]; simp [h1, h2]
    · have heq : G.neighborFinset x ∩ {u, y} = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
        have hxt := (G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht).1
        have ht2 := (Finset.mem_inter.mp ht).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
        rcases ht2 with rfl | rfl
        · exact h1 hxt.symm
        · exact h2 hxt.symm
      rw [heq, Finset.card_empty]; simp [h1, h2]
  rw [hc, Nat.sub_add_eq]

/-- Step 1.7a: Degree-3 leaf-bearing vertex `u` when no leaf-bearing vertex has a degree-2 neighbor. -/
lemma step_phase1_7a (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl1 : ∀ x : V, leafCount G x ≤ 1)
    (h14 : ∀ x : V, G.degree x = 2 → leafCount G x = 0)
    (h15 : ∀ a b : V, G.Adj a b → leafCount G a = 1 → leafCount G b = 0)
    (hK2 : ∀ x : V, leafCount G x = 1 → deg2Count G x = 0)
    {u : V} (hu3 : G.degree u = 3) (hlu : leafCount G u = 1) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hlu
  have hl_mem : l ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) := by rw [hl_eq]; simp
  have hul : G.Adj u l := (G.mem_neighborFinset u l).mp (Finset.mem_filter.mp hl_mem).1
  have hl1_deg : G.degree l = 1 := (Finset.mem_filter.mp hl_mem).2
  have hrem_card : ((G.neighborFinset u).erase l).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u l).mpr hul), card_neighborFinset_eq_degree, hu3]
  obtain ⟨y₁, y₂, hy12, hrem_eq⟩ := exists_pair_of_card_two hrem_card
  have hNu : G.neighborFinset u = {l, y₁, y₂} := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset u l).mpr hul), hrem_eq]
  have hy1_er : y₁ ∈ (G.neighborFinset u).erase l := by rw [hrem_eq]; simp
  have hy2_er : y₂ ∈ (G.neighborFinset u).erase l := by rw [hrem_eq]; simp
  have hy1l : y₁ ≠ l := (Finset.mem_erase.mp hy1_er).1
  have hy2l : y₂ ≠ l := (Finset.mem_erase.mp hy2_er).1
  have huy1 : G.Adj u y₁ := (G.mem_neighborFinset u y₁).mp (Finset.mem_erase.mp hy1_er).2
  have huy2 : G.Adj u y₂ := (G.mem_neighborFinset u y₂).mp (Finset.mem_erase.mp hy2_er).2
  have hdeg_ge3 : ∀ y ∈ (G.neighborFinset u).erase l, 3 ≤ G.degree y := fun y hy => by
    have hyl : y ≠ l := (Finset.mem_erase.mp hy).1
    have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (Finset.mem_erase.mp hy).2
    have h1 := degree_pos_of_adj G huy.symm
    have hne1 : G.degree y ≠ 1 := fun h => by
      have hm : y ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, h⟩
      rw [hl_eq, Finset.mem_singleton] at hm; exact hyl hm
    have hne2 : G.degree y ≠ 2 := fun h => by
      have hpos : 0 < deg2Count G u :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, h⟩⟩
      have := hK2 u hlu; omega
    omega
  have hy1_3 : 3 ≤ G.degree y₁ := hdeg_ge3 y₁ hy1_er
  have hy2_3 : 3 ≤ G.degree y₂ := hdeg_ge3 y₂ hy2_er
  have hy1_l0 : leafCount G y₁ = 0 := h15 u y₁ huy1 hlu
  have hy2_l0 : leafCount G y₂ = 0 := h15 u y₂ huy2 hlu
  refine ⟨{s(u, y₁)}, isEdgeMatching_singleton G huy1, by simp, ?_⟩
  rw [Finset.card_singleton, Nat.cast_one]
  set S := matchingVerts ({s(u, y₁)} : Finset (Sym2 V))
  set G' := deleteVerts G S
  have hS : S = {u, y₁} := matchingVerts_singleton u y₁
  have hM := isEdgeMatching_singleton G huy1
  have heq := deltaModHarmonic_sub_card_eq G hM
  rw [Finset.card_singleton, Nat.cast_one] at heq
  have hpen := totalPenalty_sub_le_of_edgeRho G hdeg S ∅ (Finset.empty_subset _)
  simp only [Finset.sum_empty, add_zero] at hpen
  have hl_ns : l ∉ S := by rw [hS]; simp [hul.ne.symm, hy1l.symm]
  have hl_0 : G'.degree l = 0 := deleteVerts_degree_leaf_eq_zero G S hul hl1_deg (by rw [hS]; simp)
  have hI_ge : (1 : ℚ) / 2 ≤
      ((Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) / 2 := by
    have h1 : 1 ≤ (Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card :=
      Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_ns, by omega, hl_0⟩⟩
    have hq : (1 : ℚ) ≤ _ := Nat.cast_le (α := ℚ).mpr h1
    linarith
  set Ext := ((G.neighborFinset y₁).erase u).erase y₂
  have hy2_not_Ext : y₂ ∉ Ext := Finset.notMem_erase y₂ _
  have hExt_prop : ∀ t ∈ Ext, t ∉ ({u, y₁} : Finset V) ∧ ¬ G.Adj u t ∧ 2 ≤ G.degree t ∧ G'.degree t = G.degree t - 1 := by
    intro t ht
    have hty2 : t ≠ y₂ := (Finset.mem_erase.mp ht).1
    have htu : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have hy1t : G.Adj y₁ t := (G.mem_neighborFinset y₁ t).mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2
    have ht_ns : t ∉ ({u, y₁} : Finset V) := by simp [htu, hy1t.ne.symm]
    have htl : t ≠ l := fun h => by
      have hy1Nl : y₁ ∈ G.neighborFinset l := (G.mem_neighborFinset l y₁).mpr (h ▸ hy1t.symm)
      rw [neighborFinset_of_degree_one G hul hl1_deg, Finset.mem_singleton] at hy1Nl
      exact huy1.ne.symm hy1Nl
    have hnot_ut : ¬ G.Adj u t := fun h => by
      have hm : t ∈ G.neighborFinset u := (G.mem_neighborFinset u t).mpr h
      rw [hNu] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact htl rfl
      · exact hy1t.ne rfl
      · exact hty2 rfl
    have ht_ge2 : 2 ≤ G.degree t := by
      have h1 := degree_pos_of_adj G hy1t.symm
      have hne1 : G.degree t ≠ 1 := fun h => by
        have hpos : 0 < leafCount G y₁ :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y₁ t).mpr hy1t, h⟩⟩
        omega
      omega
    have ht_deg : G'.degree t = G.degree t - 1 := by
      have h := deleteVerts_single_edge_degree G huy1 ht_ns
      simp [hnot_ut, hy1t] at h; exact h
    exact ⟨ht_ns, hnot_ut, ht_ge2, ht_deg⟩
  have hExt_cost : ∀ t ∈ Ext,
      penF (G.degree y₁) (G.degree t) + rhoCharge G S ∅ t ≤
        if G.degree y₁ = 3 then (70 : ℚ) / 840 else (75 : ℚ) / 840 := by
    intro t ht
    obtain ⟨_, _, ht2, ht_deg⟩ := hExt_prop t ht
    have ht4 := hdeg t
    have hy1_4 := hdeg y₁
    have ht_cases : G.degree t = 2 ∨ G.degree t = 3 ∨ G.degree t = 4 := by omega
    have hy1_cases : G.degree y₁ = 3 ∨ G.degree y₁ = 4 := by omega
    rcases ht_cases with ht2' | ht3' | ht4'
    · have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h14 t ht2') ht2 ht_deg
      rcases hy1_cases with hy1' | hy1' <;>
        (rw [ht2'] at hrho ⊢; rw [hy1']; norm_num [penF, modW] at hrho ⊢; linarith)
    · by_cases htl0 : leafCount G t = 0
      · have hrho := rhoCharge_noleaf_drop1_le G hdeg S htl0 ht2 ht_deg
        rcases hy1_cases with hy1' | hy1' <;>
          (rw [ht3'] at hrho ⊢; rw [hy1']; norm_num [penF, modW] at hrho ⊢; linarith)
      · have htl1 : leafCount G t = 1 := by have := hl1 t; omega
        have hk2_0 : ((deleteVerts G S).neighborFinset t |>.filter (fun z => G.degree z = 2)).card ≤ 0 := by
          have hsub : ((deleteVerts G S).neighborFinset t).filter (fun z => G.degree z = 2) ⊆
              (G.neighborFinset t).filter (fun z => G.degree z = 2) := fun z hz =>
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset t z).mpr ((deleteVerts G S).mem_neighborFinset t z |>.mp (Finset.mem_filter.mp hz).1).1,
              (Finset.mem_filter.mp hz).2⟩
          have hc := Finset.card_le_card hsub
          have := hK2 t htl1; change _ ≤ deg2Count G t at hc; omega
        have hrho := rhoCharge_leaf1_drop1_le G hdeg S (hl1 t) (by omega) ht_deg hk2_0
        rcases hy1_cases with hy1' | hy1' <;>
          (rw [ht3'] at hrho ⊢; rw [hy1']; norm_num [penF, modW] at hrho ⊢; linarith)
    · by_cases htl0 : leafCount G t = 0
      · have hrho := rhoCharge_noleaf_drop1_le G hdeg S htl0 ht2 ht_deg
        rcases hy1_cases with hy1' | hy1' <;>
          (rw [ht4'] at hrho ⊢; rw [hy1']; norm_num [penF, modW] at hrho ⊢; linarith)
      · have htl1 : leafCount G t = 1 := by have := hl1 t; omega
        have hk2_0 : ((deleteVerts G S).neighborFinset t |>.filter (fun z => G.degree z = 2)).card ≤ 0 := by
          have hsub : ((deleteVerts G S).neighborFinset t).filter (fun z => G.degree z = 2) ⊆
              (G.neighborFinset t).filter (fun z => G.degree z = 2) := fun z hz =>
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset t z).mpr ((deleteVerts G S).mem_neighborFinset t z |>.mp (Finset.mem_filter.mp hz).1).1,
              (Finset.mem_filter.mp hz).2⟩
          have hc := Finset.card_le_card hsub
          have := hK2 t htl1; change _ ≤ deg2Count G t at hc; omega
        have hrho := rhoCharge_leaf1_drop1_le G hdeg S (hl1 t) (by omega) ht_deg hk2_0
        rcases hy1_cases with hy1' | hy1' <;>
          (rw [ht4'] at hrho ⊢; rw [hy1']; norm_num [penF, modW] at hrho ⊢; linarith)
  have hX_sub : Finset.univ.filter (fun x : V => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x) ⊆
      insert y₂ Ext := by
    intro x hx
    have hf := Finset.mem_filter.mp hx
    have hx_ns : x ∉ ({u, y₁} : Finset V) := by rw [← hS]; exact hf.2.1
    have hdegx := deleteVerts_single_edge_degree G huy1 hx_ns
    have hadj : G.Adj u x ∨ G.Adj y₁ x := by
      by_contra h; push Not at h
      simp [h.1, h.2] at hdegx; change G'.degree x = G.degree x at hdegx; omega
    simp only [Finset.mem_insert]
    by_cases hxy2 : x = y₂
    · exact Or.inl hxy2
    · right
      rcases hadj with hux | hy1x
      · exfalso
        have hm : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr hux
        rw [hNu] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · omega
        · exact hx_ns (by simp)
        · exact hxy2 rfl
      · exact Finset.mem_erase.mpr ⟨hxy2, Finset.mem_erase.mpr
          ⟨fun h => hx_ns (by simp [h]), (G.mem_neighborFinset y₁ x).mpr hy1x⟩⟩
  have hrho_le : (∑ x ∈ Finset.univ.filter (fun x : V => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
        rhoCharge G S ∅ x) ≤
      rhoCharge G S ∅ y₂ + ∑ t ∈ Ext, rhoCharge G S ∅ t := by
    calc _ ≤ ∑ x ∈ insert y₂ Ext, rhoCharge G S ∅ x :=
            Finset.sum_le_sum_of_subset_of_nonneg hX_sub fun x _ _ => rhoCharge_nonneg G hdeg S ∅ x
      _ = rhoCharge G S ∅ y₂ + ∑ t ∈ Ext, rhoCharge G S ∅ t := Finset.sum_insert hy2_not_Ext
  have hdel := sum_deleteVerts_single_edge_penF G huy1
  have hNu_sum : (∑ v ∈ G.neighborFinset u, penF (G.degree u) (G.degree v)) =
      penF 3 1 + penF 3 (G.degree y₁) + penF 3 (G.degree y₂) := by
    rw [hNu, Finset.sum_insert (by simp [hy1l.symm, hy2l.symm]), Finset.sum_pair hy12, hu3, hl1_deg]
    ring
  have hy2_ns : y₂ ∉ ({u, y₁} : Finset V) := by simp [huy2.ne.symm, hy12.symm]
  have hy1_4 := hdeg y₁
  have hy2_4 := hdeg y₂
  by_cases h12 : G.Adj y₁ y₂
  · have hy2_in : y₂ ∈ (G.neighborFinset y₁).erase u :=
      Finset.mem_erase.mpr ⟨huy2.ne.symm, (G.mem_neighborFinset y₁ y₂).mpr h12⟩
    have hNy1_sum : (∑ v ∈ (G.neighborFinset y₁).erase u, penF (G.degree y₁) (G.degree v)) =
        penF (G.degree y₁) (G.degree y₂) + ∑ t ∈ Ext, penF (G.degree y₁) (G.degree t) := by
      rw [← Finset.insert_erase hy2_in, Finset.sum_insert (Finset.notMem_erase y₂ _)]
    have hExt_card : Ext.card = G.degree y₁ - 2 := by
      rw [Finset.card_erase_of_mem hy2_in,
          Finset.card_erase_of_mem ((G.mem_neighborFinset y₁ u).mpr huy1.symm), card_neighborFinset_eq_degree]
      omega
    have hExt_sum : (∑ t ∈ Ext, penF (G.degree y₁) (G.degree t)) + (∑ t ∈ Ext, rhoCharge G S ∅ t) ≤
        ((G.degree y₁ - 2 : ℕ) : ℚ) * (if G.degree y₁ = 3 then (70 : ℚ) / 840 else (75 : ℚ) / 840) := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ _t ∈ Ext, (if G.degree y₁ = 3 then (70 : ℚ) / 840 else (75 : ℚ) / 840) :=
              Finset.sum_le_sum hExt_cost
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hExt_card]
    have hy2_deg : G'.degree y₂ = G.degree y₂ - 2 := by
      have h := deleteVerts_single_edge_degree G huy1 hy2_ns
      simp [huy2, h12] at h; exact h
    have hy2_rho := rhoCharge_noleaf_drop2_eq G hdeg S hy2_l0 hy2_3 hy2_deg
    have htot : penF 3 1 + penF 3 (G.degree y₁) + penF 3 (G.degree y₂) + penF (G.degree y₁) (G.degree y₂) +
        (if G.degree y₂ = 3 then (21 : ℚ) / 840 else (70 : ℚ) / 840) +
        ((G.degree y₁ - 2 : ℕ) : ℚ) * (if G.degree y₁ = 3 then (70 : ℚ) / 840 else (75 : ℚ) / 840) ≤ 1 / 2 := by
      have hy1_c : G.degree y₁ = 3 ∨ G.degree y₁ = 4 := by omega
      have hy2_c : G.degree y₂ = 3 ∨ G.degree y₂ = 4 := by omega
      rcases hy1_c with h1 | h1 <;> rcases hy2_c with h2 | h2 <;>
        (rw [h1, h2]; norm_num [penF, modW])
    rw [hNu_sum, hNy1_sum] at hdel
    linarith
  · have hy2_nin : y₂ ∉ (G.neighborFinset y₁).erase u := fun h =>
      h12 ((G.mem_neighborFinset y₁ y₂).mp (Finset.mem_erase.mp h).2)
    have hExt_eq : Ext = (G.neighborFinset y₁).erase u := Finset.erase_eq_of_notMem hy2_nin
    have hExt_card : Ext.card = G.degree y₁ - 1 := by
      rw [hExt_eq, Finset.card_erase_of_mem ((G.mem_neighborFinset y₁ u).mpr huy1.symm),
          card_neighborFinset_eq_degree]
    have hExt_sum : (∑ t ∈ (G.neighborFinset y₁).erase u, penF (G.degree y₁) (G.degree t)) +
        (∑ t ∈ Ext, rhoCharge G S ∅ t) ≤
        ((G.degree y₁ - 1 : ℕ) : ℚ) * (if G.degree y₁ = 3 then (70 : ℚ) / 840 else (75 : ℚ) / 840) := by
      rw [← hExt_eq, ← Finset.sum_add_distrib]
      calc _ ≤ ∑ _t ∈ Ext, (if G.degree y₁ = 3 then (70 : ℚ) / 840 else (75 : ℚ) / 840) :=
              Finset.sum_le_sum hExt_cost
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hExt_card]
    have hy2_deg : G'.degree y₂ = G.degree y₂ - 1 := by
      have h := deleteVerts_single_edge_degree G huy1 hy2_ns
      simp [huy2, h12] at h; exact h
    have hy2_rho := rhoCharge_noleaf_drop1_le G hdeg S hy2_l0 (by omega) hy2_deg
    have hy2_ne2 : G.degree y₂ ≠ 2 := by omega
    simp only [hy2_ne2, ↓reduceIte] at hy2_rho
    have htot : penF 3 1 + penF 3 (G.degree y₁) + penF 3 (G.degree y₂) + (42 : ℚ) / 840 +
        ((G.degree y₁ - 1 : ℕ) : ℚ) * (if G.degree y₁ = 3 then (70 : ℚ) / 840 else (75 : ℚ) / 840) ≤ 1 / 2 := by
      have hy1_c : G.degree y₁ = 3 ∨ G.degree y₁ = 4 := by omega
      have hy2_c : G.degree y₂ = 3 ∨ G.degree y₂ = 4 := by omega
      rcases hy1_c with h1 | h1 <;> rcases hy2_c with h2 | h2 <;>
        (rw [h1, h2]; norm_num [penF, modW])
    rw [hNu_sum] at hdel
    linarith

/-- Integer-scaled `840 * (penF da dt + rhoCharge t)` bound for external neighbors in Step 1.7b. -/
def cExt17b840 (da dt : ℕ) : ℤ :=
  penF840 da dt + if dt = 2 then 0 else if dt = 3 then 42 else 59

/-- Integer-scaled combined external-edge cost across the 3 deletions in Step 1.7b. -/
def extSum17b840 (di : ℕ) (ea eb : Bool) (dt : ℕ) : ℤ :=
  cExt17b840 di dt +
    edgeRho840 di (di - if ea then 2 else 1) dt +
    edgeRho840 di (di - if eb then 2 else 1) dt

/-- Maximum over `dt ∈ {2, 3, 4}` of `extSum17b840`. -/
def maxExt17b840 (di : ℕ) (ea eb : Bool) : ℤ :=
  max (extSum17b840 di ea eb 2) (max (extSum17b840 di ea eb 3) (extSum17b840 di ea eb 4))

/-- Total integer-scaled (`840 *`) upper bound on the sum of `totalPenalty` drops across all three
single-edge deletions `{u, y₀}`, `{u, y₁}`, `{u, y₂}` in Step 1.7b. -/
def total17b840 (d0 d1 d2 : ℕ) (e01 e02 e12 : Bool) : ℤ :=
  3 * (penF840 4 1 + penF840 4 d0 + penF840 4 d1 + penF840 4 d2) +
  (if e01 then 2 * penF840 d0 d1 + edgeRho840 d0 (d0 - if e02 then 2 else 1) 3 +
      edgeRho840 d1 (d1 - if e12 then 2 else 1) 3 else 0) +
  (if e02 then 2 * penF840 d0 d2 + edgeRho840 d0 (d0 - if e01 then 2 else 1) 3 +
      edgeRho840 d2 (d2 - if e12 then 2 else 1) 3 else 0) +
  (if e12 then 2 * penF840 d1 d2 + edgeRho840 d1 (d1 - if e01 then 2 else 1) 3 +
      edgeRho840 d2 (d2 - if e02 then 2 else 1) 3 else 0) +
  ((d0 - 1 - (if e01 then 1 else 0) - (if e02 then 1 else 0) : ℕ) : ℤ) * maxExt17b840 d0 e01 e02 +
  ((d1 - 1 - (if e01 then 1 else 0) - (if e12 then 1 else 0) : ℕ) : ℤ) * maxExt17b840 d1 e01 e12 +
  ((d2 - 1 - (if e02 then 1 else 0) - (if e12 then 1 else 0) : ℕ) : ℤ) * maxExt17b840 d2 e02 e12

/-- Single-edge penalty-drop bound for deleting `{s(u, y_a)}` in Step 1.7b, keeping exact external
neighbor sums for later averaging over `{y₀, y₁, y₂}`. -/
lemma step_phase1_7b_edge_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl1 : ∀ x : V, leafCount G x ≤ 1)
    (h14 : ∀ x : V, G.degree x = 2 → leafCount G x = 0)
    (hK2 : ∀ x : V, leafCount G x = 1 → deg2Count G x = 0)
    (h30 : ∀ x : V, G.degree x = 3 → leafCount G x = 0)
    {u l y_a y_b y_c : V} (hu4 : G.degree u = 4) (hl1_deg : G.degree l = 1)
    (hNu : G.neighborFinset u = {l, y_a, y_b, y_c})
    (hl_ne : l ≠ y_a ∧ l ≠ y_b ∧ l ≠ y_c) (hy_ne : y_a ≠ y_b ∧ y_a ≠ y_c ∧ y_b ≠ y_c)
    (ha3 : 3 ≤ G.degree y_a) (hb3 : 3 ≤ G.degree y_b) (hc3 : 3 ≤ G.degree y_c)
    (hla : leafCount G y_a = 0) (hlb : leafCount G y_b = 0) (hlc : leafCount G y_c = 0) :
    1 - (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, y_a)}))) ≤
      (penF 4 1 + penF 4 (G.degree y_a) + penF 4 (G.degree y_b) + penF 4 (G.degree y_c) +
        (if G.Adj y_a y_b then penF (G.degree y_a) (G.degree y_b) else 0) +
        (if G.Adj y_a y_c then penF (G.degree y_a) (G.degree y_c) else 0) +
        (if G.Adj y_b y_c then
            edgeRho (G.degree y_b) (G.degree y_b - if G.Adj y_a y_b then 2 else 1) 3 +
            edgeRho (G.degree y_c) (G.degree y_c - if G.Adj y_a y_c then 2 else 1) 3
          else 0) +
        (∑ t ∈ (G.neighborFinset y_a).filter (fun t => t ≠ u ∧ t ≠ y_b ∧ t ≠ y_c),
            (cExt17b840 (G.degree y_a) (G.degree t) : ℚ) / 840) +
        (∑ t ∈ (G.neighborFinset y_b).filter (fun t => t ≠ u ∧ t ≠ y_a ∧ t ≠ y_c),
            edgeRho (G.degree y_b) (G.degree y_b - if G.Adj y_a y_b then 2 else 1) (G.degree t)) +
        (∑ t ∈ (G.neighborFinset y_c).filter (fun t => t ≠ u ∧ t ≠ y_a ∧ t ≠ y_b),
            edgeRho (G.degree y_c) (G.degree y_c - if G.Adj y_a y_c then 2 else 1) (G.degree t))) - 1 / 2 := by
  have hul : G.Adj u l := (G.mem_neighborFinset u l).mp (by rw [hNu]; simp)
  have hua : G.Adj u y_a := (G.mem_neighborFinset u y_a).mp (by rw [hNu]; simp)
  have hub : G.Adj u y_b := (G.mem_neighborFinset u y_b).mp (by rw [hNu]; simp)
  have huc : G.Adj u y_c := (G.mem_neighborFinset u y_c).mp (by rw [hNu]; simp)
  set S := matchingVerts ({s(u, y_a)} : Finset (Sym2 V))
  set G' := deleteVerts G S
  have hS : S = {u, y_a} := matchingVerts_singleton u y_a
  have hM := isEdgeMatching_singleton G hua
  have heq := deltaModHarmonic_sub_card_eq G hM
  rw [Finset.card_singleton, Nat.cast_one] at heq
  have hpen := totalPenalty_sub_le_of_edgeRho G hdeg S ∅ (Finset.empty_subset _)
  simp only [Finset.sum_empty, add_zero] at hpen
  have hl_ns : l ∉ S := by rw [hS]; simp [hul.ne.symm, hl_ne.1]
  have hl_0 : G'.degree l = 0 := deleteVerts_degree_leaf_eq_zero G S hul hl1_deg (by rw [hS]; simp)
  have hI_ge : (1 : ℚ) / 2 ≤
      ((Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card : ℚ) / 2 := by
    have h1 : 1 ≤ (Finset.univ.filter (fun v : V => v ∉ S ∧ 0 < G.degree v ∧ G'.degree v = 0)).card :=
      Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl_ns, by omega, hl_0⟩⟩
    have hq : (1 : ℚ) ≤ _ := Nat.cast_le (α := ℚ).mpr h1
    linarith
  set ExtA := (G.neighborFinset y_a).filter (fun t => t ≠ u ∧ t ≠ y_b ∧ t ≠ y_c)
  -- Deleted edges decomposition.
  have hdel := sum_deleteVerts_single_edge_penF G hua
  have hNu_sum : (∑ v ∈ G.neighborFinset u, penF (G.degree u) (G.degree v)) =
      penF 4 1 + penF 4 (G.degree y_a) + penF 4 (G.degree y_b) + penF 4 (G.degree y_c) := by
    rw [hNu, Finset.sum_insert (by simp [hl_ne.1, hl_ne.2.1, hl_ne.2.2]),
        Finset.sum_insert (by simp [hy_ne.1, hy_ne.2.1]), Finset.sum_pair hy_ne.2.2, hu4, hl1_deg]
    ring
  have hNa_sum : (∑ v ∈ (G.neighborFinset y_a).erase u, penF (G.degree y_a) (G.degree v)) =
      (if G.Adj y_a y_b then penF (G.degree y_a) (G.degree y_b) else 0) +
      (if G.Adj y_a y_c then penF (G.degree y_a) (G.degree y_c) else 0) +
      ∑ t ∈ ExtA, penF (G.degree y_a) (G.degree t) := by
    set Bset : Finset V := if G.Adj y_a y_b then {y_b} else ∅
    set Cset : Finset V := if G.Adj y_a y_c then {y_c} else ∅
    have heq_set : (G.neighborFinset y_a).erase u = Bset ∪ (Cset ∪ ExtA) := by
      ext t
      simp only [Finset.mem_erase, mem_neighborFinset, Finset.mem_union, Bset, Cset, ExtA, Finset.mem_filter]
      by_cases htb : t = y_b
      · subst htb
        by_cases hab : G.Adj y_a t
        · simp [hab, hub.ne.symm]
        · have hnotC : t ∉ (if G.Adj y_a y_c then ({y_c} : Finset V) else ∅) := by split_ifs <;> simp [hy_ne.2.2]
          simp [hab, hnotC]
      · by_cases htc : t = y_c
        · subst htc
          by_cases hac : G.Adj y_a t
          · simp [hac, huc.ne.symm]
          · have hnotB : t ∉ (if G.Adj y_a y_b then ({y_b} : Finset V) else ∅) := by split_ifs <;> simp [hy_ne.2.2.symm]
            simp [hac, hnotB]
        · have h1 : t ∉ (if G.Adj y_a y_b then ({y_b} : Finset V) else ∅) := by split_ifs <;> simp [htb]
          have h2 : t ∉ (if G.Adj y_a y_c then ({y_c} : Finset V) else ∅) := by split_ifs <;> simp [htc]
          simp [h1, h2, htb, htc]; tauto
    have hd_bc : Disjoint Cset ExtA := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      have htc : t = y_c := by dsimp only [Cset] at ht1; split_ifs at ht1 <;> simp_all
      exact (Finset.mem_filter.mp ht2).2.2.2 htc
    have hd_a : Disjoint Bset (Cset ∪ ExtA) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      have htb : t = y_b := by dsimp only [Bset] at ht1; split_ifs at ht1 <;> simp_all
      rcases Finset.mem_union.mp ht2 with hC | hE
      · have htc : t = y_c := by dsimp only [Cset] at hC; split_ifs at hC <;> simp_all
        exact hy_ne.2.2 (htb.symm.trans htc)
      · exact (Finset.mem_filter.mp hE).2.2.1 htb
    rw [heq_set, Finset.sum_union hd_a, Finset.sum_union hd_bc, ← add_assoc]
    have hBs : (∑ v ∈ Bset, penF (G.degree y_a) (G.degree v)) =
        if G.Adj y_a y_b then penF (G.degree y_a) (G.degree y_b) else 0 := by
      dsimp only [Bset]; split_ifs <;> simp
    have hCs : (∑ v ∈ Cset, penF (G.degree y_a) (G.degree v)) =
        if G.Adj y_a y_c then penF (G.degree y_a) (G.degree y_c) else 0 := by
      dsimp only [Cset]; split_ifs <;> simp
    rw [hBs, hCs]
  -- Dropping vertices X_drop ⊆ {y_b, y_c} ∪ ExtA.
  have hX_sub : Finset.univ.filter (fun x : V => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x) ⊆
      insert y_b (insert y_c ExtA) := by
    intro x hx
    have hf := Finset.mem_filter.mp hx
    have hx_ns : x ∉ ({u, y_a} : Finset V) := by rw [← hS]; exact hf.2.1
    have hdegx := deleteVerts_single_edge_degree G hua hx_ns
    have hadj : G.Adj u x ∨ G.Adj y_a x := by
      by_contra h; push Not at h
      simp [h.1, h.2] at hdegx; change G'.degree x = G.degree x at hdegx; omega
    simp only [Finset.mem_insert]
    by_cases hxb : x = y_b
    · exact Or.inl hxb
    · by_cases hxc : x = y_c
      · exact Or.inr (Or.inl hxc)
      · right; right
        rcases hadj with hux | hax
        · exfalso
          have hm : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr hux
          rw [hNu] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · omega
          · exact hx_ns (by simp)
          · exact hxb rfl
          · exact hxc rfl
        · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y_a x).mpr hax,
            fun h => hx_ns (by simp [h]), hxb, hxc⟩
  have hb_not : y_b ∉ insert y_c ExtA := by
    simp only [Finset.mem_insert, ExtA, Finset.mem_filter, not_or]; exact ⟨hy_ne.2.2, fun h => h.2.2.1 rfl⟩
  have hc_not : y_c ∉ ExtA := fun h => (Finset.mem_filter.mp h).2.2.2 rfl
  have hrho_le : (∑ x ∈ Finset.univ.filter (fun x : V => x ∉ S ∧ 0 < G'.degree x ∧ G'.degree x < G.degree x),
        rhoCharge G S ∅ x) ≤
      rhoCharge G S ∅ y_b + rhoCharge G S ∅ y_c + ∑ t ∈ ExtA, rhoCharge G S ∅ t := by
    calc _ ≤ ∑ x ∈ insert y_b (insert y_c ExtA), rhoCharge G S ∅ x :=
            Finset.sum_le_sum_of_subset_of_nonneg hX_sub fun x _ _ => rhoCharge_nonneg G hdeg S ∅ x
      _ = rhoCharge G S ∅ y_b + rhoCharge G S ∅ y_c + ∑ t ∈ ExtA, rhoCharge G S ∅ t := by
            rw [Finset.sum_insert hb_not, Finset.sum_insert hc_not, add_assoc]
  -- Bound penF + rhoCharge on ExtA.
  have hExtA_sum : (∑ t ∈ ExtA, penF (G.degree y_a) (G.degree t)) + (∑ t ∈ ExtA, rhoCharge G S ∅ t) ≤
      ∑ t ∈ ExtA, (cExt17b840 (G.degree y_a) (G.degree t) : ℚ) / 840 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    have hf := Finset.mem_filter.mp ht
    have hat : G.Adj y_a t := (G.mem_neighborFinset y_a t).mp hf.1
    have ht_ns : t ∉ ({u, y_a} : Finset V) := by simp [hf.2.1, hat.ne.symm]
    have htl : t ≠ l := fun h => by
      have haNl : y_a ∈ G.neighborFinset l := (G.mem_neighborFinset l y_a).mpr (h ▸ hat.symm)
      rw [neighborFinset_of_degree_one G hul hl1_deg, Finset.mem_singleton] at haNl
      exact hua.ne.symm haNl
    have hnot_ut : ¬ G.Adj u t := fun h => by
      have hm : t ∈ G.neighborFinset u := (G.mem_neighborFinset u t).mpr h
      rw [hNu] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact htl rfl
      · exact hat.ne rfl
      · exact hf.2.2.1 rfl
      · exact hf.2.2.2 rfl
    have ht_ge2 : 2 ≤ G.degree t := by
      have h1 := degree_pos_of_adj G hat.symm
      have hne1 : G.degree t ≠ 1 := fun h => by
        have hpos : 0 < leafCount G y_a :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y_a t).mpr hat, h⟩⟩
        omega
      omega
    have ht_deg : G'.degree t = G.degree t - 1 := by
      have h := deleteVerts_single_edge_degree G hua ht_ns
      simp [hnot_ut, hat] at h; exact h
    have ht4 := hdeg t
    have ha4 := hdeg y_a
    rw [penF_eq_div840 (by omega) ha4 (by omega) ht4]
    unfold cExt17b840
    have ht_cases : G.degree t = 2 ∨ G.degree t = 3 ∨ G.degree t = 4 := by omega
    rcases ht_cases with ht2' | ht3' | ht4'
    · have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h14 t ht2') ht_ge2 ht_deg
      rw [ht2'] at hrho ⊢; simp only [↓reduceIte] at hrho ⊢; push_cast; linarith
    · have hrho := rhoCharge_noleaf_drop1_le G hdeg S (h30 t ht3') ht_ge2 ht_deg
      rw [ht3'] at hrho ⊢; simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hrho ⊢; push_cast; linarith
    · by_cases htl0 : leafCount G t = 0
      · have hrho := rhoCharge_noleaf_drop1_le G hdeg S htl0 ht_ge2 ht_deg
        rw [ht4'] at hrho ⊢; simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hrho ⊢
        push_cast; linarith
      · have htl1 : leafCount G t = 1 := by have := hl1 t; omega
        have hk2_0 : ((deleteVerts G S).neighborFinset t |>.filter (fun z => G.degree z = 2)).card ≤ 0 := by
          have hsub : ((deleteVerts G S).neighborFinset t).filter (fun z => G.degree z = 2) ⊆
              (G.neighborFinset t).filter (fun z => G.degree z = 2) := fun z hz =>
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset t z).mpr ((deleteVerts G S).mem_neighborFinset t z |>.mp (Finset.mem_filter.mp hz).1).1,
              (Finset.mem_filter.mp hz).2⟩
          have hc := Finset.card_le_card hsub
          have := hK2 t htl1; change _ ≤ deg2Count G t at hc; omega
        have hrho := rhoCharge_leaf1_drop1_le G hdeg S (hl1 t) (by omega) ht_deg hk2_0
        rw [ht4'] at hrho ⊢
        simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at hrho ⊢
        push_cast; linarith
  have hedgeRho_ne2 : ∀ {a a' b : ℕ}, a ≤ 4 → a' ≤ 4 → b ≤ 4 → b ≠ 2 →
      edgeRho a a' b = edgeRho a a' 3 := by
    intro a a' b ha ha' hb4 hb2
    unfold edgeRho
    have hdec : ∀ x x' y : Fin 5, y.1 ≠ 2 → edgeRho840 x.1 x'.1 y.1 = edgeRho840 x.1 x'.1 3 := by decide
    rw [hdec ⟨a, by omega⟩ ⟨a', by omega⟩ ⟨b, by omega⟩ hb2]
  have hrho_b : rhoCharge G S ∅ y_b =
      (if G.Adj y_b y_c then edgeRho (G.degree y_b) (G.degree y_b - if G.Adj y_a y_b then 2 else 1) 3 else 0) +
      ∑ t ∈ (G.neighborFinset y_b).filter (fun t => t ≠ u ∧ t ≠ y_a ∧ t ≠ y_c),
        edgeRho (G.degree y_b) (G.degree y_b - if G.Adj y_a y_b then 2 else 1) (G.degree t) := by
    have hb_ns : y_b ∉ ({u, y_a} : Finset V) := by simp [hub.ne.symm, hy_ne.1.symm]
    have hb_deg : G'.degree y_b = G.degree y_b - if G.Adj y_a y_b then 2 else 1 := by
      have h := deleteVerts_single_edge_degree G hua hb_ns
      by_cases hadj : G.Adj y_a y_b <;> (simp [hub, hadj] at h ⊢; omega)
    have hlt : G'.degree y_b < G.degree y_b := by split_ifs at hb_deg <;> omega
    rw [rhoCharge_eq_sum_of_leafCount_zero G S hlb hlt, hb_deg]
    set Oset : Finset V := if G.Adj y_b y_c then {y_c} else ∅
    set ExtB := (G.neighborFinset y_b).filter (fun t => t ≠ u ∧ t ≠ y_a ∧ t ≠ y_c)
    have hN'_eq : G'.neighborFinset y_b = Oset ∪ ExtB := by
      ext t
      simp only [mem_neighborFinset, Finset.mem_union, Oset, ExtB, Finset.mem_filter]
      dsimp only [G', deleteVerts]
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      by_cases htc : t = y_c
      · subst htc
        by_cases h1 : G.Adj y_b t
        · simp [h1, hub.ne.symm, hy_ne.1.symm, huc.ne.symm, hy_ne.2.1.symm]
        · simp [h1]
      · have hnotO : t ∉ (if G.Adj y_b y_c then ({y_c} : Finset V) else ∅) := by split_ifs <;> simp [htc]
        simp [hnotO, htc, hub.ne.symm, hy_ne.1.symm]
    have hd_bc : Disjoint Oset ExtB := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have htc : t = y_c := by dsimp only [Oset] at h1; split_ifs at h1 <;> simp_all
      exact (Finset.mem_filter.mp h2).2.2.2 htc
    rw [hN'_eq, Finset.sum_union hd_bc]
    congr 1; dsimp only [Oset]
    by_cases h1 : G.Adj y_b y_c
    · simp only [h1, ↓reduceIte, Finset.sum_singleton]
      exact hedgeRho_ne2 (hdeg y_b) (by have := hdeg y_b; split_ifs <;> omega) (hdeg y_c) (by omega)
    · simp [h1]
  have hrho_c : rhoCharge G S ∅ y_c =
      (if G.Adj y_b y_c then edgeRho (G.degree y_c) (G.degree y_c - if G.Adj y_a y_c then 2 else 1) 3 else 0) +
      ∑ t ∈ (G.neighborFinset y_c).filter (fun t => t ≠ u ∧ t ≠ y_a ∧ t ≠ y_b),
        edgeRho (G.degree y_c) (G.degree y_c - if G.Adj y_a y_c then 2 else 1) (G.degree t) := by
    have hc_ns : y_c ∉ ({u, y_a} : Finset V) := by simp [huc.ne.symm, hy_ne.2.1.symm]
    have hc_deg : G'.degree y_c = G.degree y_c - if G.Adj y_a y_c then 2 else 1 := by
      have h := deleteVerts_single_edge_degree G hua hc_ns
      by_cases hadj : G.Adj y_a y_c <;> (simp [huc, hadj] at h ⊢; omega)
    have hlt : G'.degree y_c < G.degree y_c := by split_ifs at hc_deg <;> omega
    rw [rhoCharge_eq_sum_of_leafCount_zero G S hlc hlt, hc_deg]
    set Oset : Finset V := if G.Adj y_b y_c then {y_b} else ∅
    set ExtC := (G.neighborFinset y_c).filter (fun t => t ≠ u ∧ t ≠ y_a ∧ t ≠ y_b)
    have hN'_eq : G'.neighborFinset y_c = Oset ∪ ExtC := by
      ext t
      simp only [mem_neighborFinset, Finset.mem_union, Oset, ExtC, Finset.mem_filter]
      dsimp only [G', deleteVerts]
      rw [hS]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      by_cases htb : t = y_b
      · subst htb
        by_cases h1 : G.Adj t y_c
        · simp [h1, h1.symm, hub.ne.symm, hy_ne.1.symm, huc.ne.symm, hy_ne.2.1.symm]
        · have h1' : ¬ G.Adj y_c t := fun h => h1 h.symm
          simp [h1, h1']
      · have hnotO : t ∉ (if G.Adj y_b y_c then ({y_b} : Finset V) else ∅) := by split_ifs <;> simp [htb]
        simp [hnotO, htb, huc.ne.symm, hy_ne.2.1.symm]
    have hd_cb : Disjoint Oset ExtC := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have htb : t = y_b := by dsimp only [Oset] at h1; split_ifs at h1 <;> simp_all
      exact (Finset.mem_filter.mp h2).2.2.2 htb
    rw [hN'_eq, Finset.sum_union hd_cb]
    congr 1; dsimp only [Oset]
    by_cases h1 : G.Adj y_b y_c
    · simp only [h1, ↓reduceIte, Finset.sum_singleton]
      exact hedgeRho_ne2 (hdeg y_c) (by have := hdeg y_c; split_ifs <;> omega) (hdeg y_b) (by omega)
    · simp [h1]
  have hbc_if :
      (if G.Adj y_b y_c then edgeRho (G.degree y_b) (G.degree y_b - if G.Adj y_a y_b then 2 else 1) 3 else 0) +
      (if G.Adj y_b y_c then edgeRho (G.degree y_c) (G.degree y_c - if G.Adj y_a y_c then 2 else 1) 3 else 0) =
      (if G.Adj y_b y_c then
        edgeRho (G.degree y_b) (G.degree y_b - if G.Adj y_a y_b then 2 else 1) 3 +
        edgeRho (G.degree y_c) (G.degree y_c - if G.Adj y_a y_c then 2 else 1) 3
      else 0) := by split_ifs <;> ring
  rw [hNu_sum, hNa_sum] at hdel
  linarith

/-- Step 1.7b: Degree-4 leaf-bearing vertex `u` with no degree-2 neighbor on any leaf-bearing
vertex and no degree-3 leaf-bearing vertex — averaging across `{u, y₀}`, `{u, y₁}`, `{u, y₂}`. -/
lemma step_phase1_7b (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (hl1 : ∀ x : V, leafCount G x ≤ 1)
    (h14 : ∀ x : V, G.degree x = 2 → leafCount G x = 0)
    (h15 : ∀ a b : V, G.Adj a b → leafCount G a = 1 → leafCount G b = 0)
    (hK2 : ∀ x : V, leafCount G x = 1 → deg2Count G x = 0)
    (h30 : ∀ x : V, G.degree x = 3 → leafCount G x = 0)
    {u : V} (hu4 : G.degree u = 4) (hlu : leafCount G u = 1) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp hlu
  have hl_mem : l ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) := by rw [hl_eq]; simp
  have hul : G.Adj u l := (G.mem_neighborFinset u l).mp (Finset.mem_filter.mp hl_mem).1
  have hl1_deg : G.degree l = 1 := (Finset.mem_filter.mp hl_mem).2
  have hrem_card : ((G.neighborFinset u).erase l).card = 3 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u l).mpr hul), card_neighborFinset_eq_degree, hu4]
  obtain ⟨y₀, y₁, y₂, h01, h02, h12, hrem_eq⟩ := exists_triple_of_card_three hrem_card
  have hNu0 : G.neighborFinset u = {l, y₀, y₁, y₂} := by
    rw [← Finset.insert_erase ((G.mem_neighborFinset u l).mpr hul), hrem_eq]
  have hNu1 : G.neighborFinset u = {l, y₁, y₀, y₂} := by
    rw [hNu0, Finset.insert_comm y₀ y₁]
  have hNu2 : G.neighborFinset u = {l, y₂, y₀, y₁} := by
    rw [hNu0]; ext t; simp; tauto
  have hy0_er : y₀ ∈ (G.neighborFinset u).erase l := by rw [hrem_eq]; simp
  have hy1_er : y₁ ∈ (G.neighborFinset u).erase l := by rw [hrem_eq]; simp
  have hy2_er : y₂ ∈ (G.neighborFinset u).erase l := by rw [hrem_eq]; simp
  have hl0 : l ≠ y₀ := (Finset.mem_erase.mp hy0_er).1.symm
  have hl1' : l ≠ y₁ := (Finset.mem_erase.mp hy1_er).1.symm
  have hl2' : l ≠ y₂ := (Finset.mem_erase.mp hy2_er).1.symm
  have hu0 : G.Adj u y₀ := (G.mem_neighborFinset u y₀).mp (Finset.mem_erase.mp hy0_er).2
  have hu1 : G.Adj u y₁ := (G.mem_neighborFinset u y₁).mp (Finset.mem_erase.mp hy1_er).2
  have hu2 : G.Adj u y₂ := (G.mem_neighborFinset u y₂).mp (Finset.mem_erase.mp hy2_er).2
  have hdeg_ge3 : ∀ y ∈ (G.neighborFinset u).erase l, 3 ≤ G.degree y := fun y hy => by
    have hyl : y ≠ l := (Finset.mem_erase.mp hy).1
    have huy : G.Adj u y := (G.mem_neighborFinset u y).mp (Finset.mem_erase.mp hy).2
    have h1 := degree_pos_of_adj G huy.symm
    have hne1 : G.degree y ≠ 1 := fun h => by
      have hm : y ∈ (G.neighborFinset u).filter (fun x => G.degree x = 1) :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, h⟩
      rw [hl_eq, Finset.mem_singleton] at hm; exact hyl hm
    have hne2 : G.degree y ≠ 2 := fun h => by
      have hpos : 0 < deg2Count G u :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u y).mpr huy, h⟩⟩
      have := hK2 u hlu; omega
    omega
  have hd0_3 : 3 ≤ G.degree y₀ := hdeg_ge3 y₀ hy0_er
  have hd1_3 : 3 ≤ G.degree y₁ := hdeg_ge3 y₁ hy1_er
  have hd2_3 : 3 ≤ G.degree y₂ := hdeg_ge3 y₂ hy2_er
  have hl0_0 : leafCount G y₀ = 0 := h15 u y₀ hu0 hlu
  have hl1_0 : leafCount G y₁ = 0 := h15 u y₁ hu1 hlu
  have hl2_0 : leafCount G y₂ = 0 := h15 u y₂ hu2 hlu
  have b0 := step_phase1_7b_edge_bound G hdeg hl1 h14 hK2 h30 hu4 hl1_deg hNu0
    ⟨hl0, hl1', hl2'⟩ ⟨h01, h02, h12⟩ hd0_3 hd1_3 hd2_3 hl0_0 hl1_0 hl2_0
  have b1 := step_phase1_7b_edge_bound G hdeg hl1 h14 hK2 h30 hu4 hl1_deg hNu1
    ⟨hl1', hl0, hl2'⟩ ⟨h01.symm, h12, h02⟩ hd1_3 hd0_3 hd2_3 hl1_0 hl0_0 hl2_0
  have b2 := step_phase1_7b_edge_bound G hdeg hl1 h14 hK2 h30 hu4 hl1_deg hNu2
    ⟨hl2', hl0, hl1'⟩ ⟨h02.symm, h12.symm, h01⟩ hd2_3 hd0_3 hd1_3 hl2_0 hl0_0 hl1_0
  -- Helper bounding the combined 3-deletion sum over Ext(y_i) for each i ∈ {0, 1, 2}.
  have hext_bound : ∀ {y_i y_j y_k : V}, G.Adj u y_i → y_j ≠ y_k → y_j ≠ u → y_k ≠ u →
      leafCount G y_i = 0 →
      (∑ t ∈ (G.neighborFinset y_i).filter (fun t => t ≠ u ∧ t ≠ y_j ∧ t ≠ y_k),
          (cExt17b840 (G.degree y_i) (G.degree t) : ℚ) / 840) +
      (∑ t ∈ (G.neighborFinset y_i).filter (fun t => t ≠ u ∧ t ≠ y_j ∧ t ≠ y_k),
          edgeRho (G.degree y_i) (G.degree y_i - if G.Adj y_j y_i then 2 else 1) (G.degree t)) +
      (∑ t ∈ (G.neighborFinset y_i).filter (fun t => t ≠ u ∧ t ≠ y_k ∧ t ≠ y_j),
          edgeRho (G.degree y_i) (G.degree y_i - if G.Adj y_k y_i then 2 else 1) (G.degree t)) ≤
      (((G.degree y_i - 1 - (if decide (G.Adj y_i y_j) then 1 else 0) -
          (if decide (G.Adj y_i y_k) then 1 else 0) : ℕ) : ℚ) *
        (maxExt17b840 (G.degree y_i) (decide (G.Adj y_i y_j)) (decide (G.Adj y_i y_k)) : ℚ)) / 840 := by
    intro y_i y_j y_k hui hjk hju hku hli
    set E := (G.neighborFinset y_i).filter (fun t => t ≠ u ∧ t ≠ y_j ∧ t ≠ y_k)
    have hswap : (G.neighborFinset y_i).filter (fun t => t ≠ u ∧ t ≠ y_k ∧ t ≠ y_j) = E := by
      ext t; simp only [E, Finset.mem_filter]; tauto
    rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcard_E : E.card = G.degree y_i - 1 - (if decide (G.Adj y_i y_j) then 1 else 0) -
        (if decide (G.Adj y_i y_k) then 1 else 0) := by
      have hE_eq : E = (((G.neighborFinset y_i).erase u).erase y_j).erase y_k := by
        ext t; simp only [E, Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hE_eq]
      have hu_in : u ∈ G.neighborFinset y_i := (G.mem_neighborFinset y_i u).mpr hui.symm
      by_cases h1 : G.Adj y_i y_j <;> by_cases h2 : G.Adj y_i y_k
      · have hj_in : y_j ∈ (G.neighborFinset y_i).erase u :=
          Finset.mem_erase.mpr ⟨hju, (G.mem_neighborFinset y_i y_j).mpr h1⟩
        have hk_in : y_k ∈ ((G.neighborFinset y_i).erase u).erase y_j :=
          Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hku, (G.mem_neighborFinset y_i y_k).mpr h2⟩⟩
        rw [Finset.card_erase_of_mem hk_in, Finset.card_erase_of_mem hj_in,
            Finset.card_erase_of_mem hu_in, card_neighborFinset_eq_degree]
        simp [h1, h2]
      · have hj_in : y_j ∈ (G.neighborFinset y_i).erase u :=
          Finset.mem_erase.mpr ⟨hju, (G.mem_neighborFinset y_i y_j).mpr h1⟩
        have hk_nin : y_k ∉ ((G.neighborFinset y_i).erase u).erase y_j := fun h =>
          h2 ((G.mem_neighborFinset y_i y_k).mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
        rw [Finset.erase_eq_of_notMem hk_nin, Finset.card_erase_of_mem hj_in,
            Finset.card_erase_of_mem hu_in, card_neighborFinset_eq_degree]
        simp [h1, h2]
      · have hj_nin : y_j ∉ (G.neighborFinset y_i).erase u := fun h =>
          h1 ((G.mem_neighborFinset y_i y_j).mp (Finset.mem_erase.mp h).2)
        have hk_in : y_k ∈ ((G.neighborFinset y_i).erase u).erase y_j := by
          rw [Finset.erase_eq_of_notMem hj_nin]
          exact Finset.mem_erase.mpr ⟨hku, (G.mem_neighborFinset y_i y_k).mpr h2⟩
        rw [Finset.card_erase_of_mem hk_in, Finset.erase_eq_of_notMem hj_nin,
            Finset.card_erase_of_mem hu_in, card_neighborFinset_eq_degree]
        simp [h1, h2]
      · have hj_nin : y_j ∉ (G.neighborFinset y_i).erase u := fun h =>
          h1 ((G.mem_neighborFinset y_i y_j).mp (Finset.mem_erase.mp h).2)
        have hk_nin : y_k ∉ ((G.neighborFinset y_i).erase u).erase y_j := fun h =>
          h2 ((G.mem_neighborFinset y_i y_k).mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
        rw [Finset.erase_eq_of_notMem hk_nin, Finset.erase_eq_of_notMem hj_nin,
            Finset.card_erase_of_mem hu_in, card_neighborFinset_eq_degree]
        simp [h1, h2]
    calc _ ≤ ∑ _t ∈ E, (maxExt17b840 (G.degree y_i) (decide (G.Adj y_i y_j)) (decide (G.Adj y_i y_k)) : ℚ) / 840 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hit : G.Adj y_i t := (G.mem_neighborFinset y_i t).mp (Finset.mem_filter.mp ht).1
            have ht2 : 2 ≤ G.degree t := by
              have h1 := degree_pos_of_adj G hit.symm
              have hne1 : G.degree t ≠ 1 := fun h => by
                have hpos : 0 < leafCount G y_i :=
                  Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y_i t).mpr hit, h⟩⟩
                omega
              omega
            have ht4 := hdeg t
            unfold edgeRho
            have h1 : (if G.Adj y_j y_i then 2 else 1) = if decide (G.Adj y_i y_j) then 2 else 1 := by
              by_cases h : G.Adj y_i y_j <;> simp [h, adj_comm]
            have h2 : (if G.Adj y_k y_i then 2 else 1) = if decide (G.Adj y_i y_k) then 2 else 1 := by
              by_cases h : G.Adj y_i y_k <;> simp [h, adj_comm]
            rw [h1, h2]
            have hi : extSum17b840 (G.degree y_i) (decide (G.Adj y_i y_j)) (decide (G.Adj y_i y_k)) (G.degree t) ≤
                maxExt17b840 (G.degree y_i) (decide (G.Adj y_i y_j)) (decide (G.Adj y_i y_k)) := by
              unfold maxExt17b840
              have hc : G.degree t = 2 ∨ G.degree t = 3 ∨ G.degree t = 4 := by omega
              rcases hc with h | h | h <;> rw [h]
              · exact le_max_left _ _
              · exact (le_max_left _ _).trans (le_max_right _ _)
              · exact (le_max_right _ _).trans (le_max_right _ _)
            have hq : (extSum17b840 (G.degree y_i) (decide (G.Adj y_i y_j)) (decide (G.Adj y_i y_k)) (G.degree t) : ℚ) ≤
                (maxExt17b840 (G.degree y_i) (decide (G.Adj y_i y_j)) (decide (G.Adj y_i y_k)) : ℚ) := by
              exact_mod_cast hi
            unfold extSum17b840 at hq
            push_cast at hq
            linarith
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard_E]; ring
  have he0 := hext_bound hu0 h12 hu1.ne.symm hu2.ne.symm hl0_0
  have he1 := hext_bound hu1 h02 hu0.ne.symm hu2.ne.symm hl1_0
  have he2 := hext_bound hu2 h01 hu0.ne.symm hu1.ne.symm hl2_0
  -- Put all non-external terms over 840 and close via 64-case kernel `decide`!
  set e01 := decide (G.Adj y₀ y₁)
  set e02 := decide (G.Adj y₀ y₂)
  set e12 := decide (G.Adj y₁ y₂)
  have hd0_4 := hdeg y₀
  have hd1_4 := hdeg y₁
  have hd2_4 := hdeg y₂
  have hdec : ∀ (b0 b1 b2 f01 f02 f12 : Bool),
      total17b840 (if b0 then 4 else 3) (if b1 then 4 else 3) (if b2 then 4 else 3) f01 f02 f12 ≤ 1260 := by
    decide
  have htot_int : total17b840 (G.degree y₀) (G.degree y₁) (G.degree y₂) e01 e02 e12 ≤ 1260 := by
    have h0c : G.degree y₀ = if decide (G.degree y₀ = 4) then 4 else 3 := by
      by_cases h : G.degree y₀ = 4 <;> simp [h]; omega
    have h1c : G.degree y₁ = if decide (G.degree y₁ = 4) then 4 else 3 := by
      by_cases h : G.degree y₁ = 4 <;> simp [h]; omega
    have h2c : G.degree y₂ = if decide (G.degree y₂ = 4) then 4 else 3 := by
      by_cases h : G.degree y₂ = 4 <;> simp [h]; omega
    rw [h0c, h1c, h2c]
    exact hdec (decide (G.degree y₀ = 4)) (decide (G.degree y₁ = 4)) (decide (G.degree y₂ = 4)) e01 e02 e12
  have htot_q : (total17b840 (G.degree y₀) (G.degree y₁) (G.degree y₂) e01 e02 e12 : ℚ) ≤ 1260 := by
    exact_mod_cast htot_int
  -- Match every rational penF / edgeRho in b0 + b1 + b2 to its integer * / 840 form!
  have hp41 : penF 4 1 = (penF840 4 1 : ℚ) / 840 := penF_eq_div840 (by omega) (by omega) (by omega) (by omega)
  have hp40 : penF 4 (G.degree y₀) = (penF840 4 (G.degree y₀) : ℚ) / 840 :=
    penF_eq_div840 (by omega) (by omega) (by omega) hd0_4
  have hp41' : penF 4 (G.degree y₁) = (penF840 4 (G.degree y₁) : ℚ) / 840 :=
    penF_eq_div840 (by omega) (by omega) (by omega) hd1_4
  have hp42 : penF 4 (G.degree y₂) = (penF840 4 (G.degree y₂) : ℚ) / 840 :=
    penF_eq_div840 (by omega) (by omega) (by omega) hd2_4
  have hp01 : penF (G.degree y₀) (G.degree y₁) = (penF840 (G.degree y₀) (G.degree y₁) : ℚ) / 840 :=
    penF_eq_div840 (by omega) hd0_4 (by omega) hd1_4
  have hp10 : penF (G.degree y₁) (G.degree y₀) = (penF840 (G.degree y₀) (G.degree y₁) : ℚ) / 840 := by
    rw [penF_symm]; exact hp01
  have hp02 : penF (G.degree y₀) (G.degree y₂) = (penF840 (G.degree y₀) (G.degree y₂) : ℚ) / 840 :=
    penF_eq_div840 (by omega) hd0_4 (by omega) hd2_4
  have hp20 : penF (G.degree y₂) (G.degree y₀) = (penF840 (G.degree y₀) (G.degree y₂) : ℚ) / 840 := by
    rw [penF_symm]; exact hp02
  have hp12 : penF (G.degree y₁) (G.degree y₂) = (penF840 (G.degree y₁) (G.degree y₂) : ℚ) / 840 :=
    penF_eq_div840 (by omega) hd1_4 (by omega) hd2_4
  have hp21 : penF (G.degree y₂) (G.degree y₁) = (penF840 (G.degree y₁) (G.degree y₂) : ℚ) / 840 := by
    rw [penF_symm]; exact hp12
  have hsum_pair01 :
      (if G.Adj y₀ y₁ then penF (G.degree y₀) (G.degree y₁) else 0) +
      (if G.Adj y₁ y₀ then penF (G.degree y₁) (G.degree y₀) else 0) +
      (if G.Adj y₀ y₁ then
        edgeRho (G.degree y₀) (G.degree y₀ - if G.Adj y₂ y₀ then 2 else 1) 3 +
        edgeRho (G.degree y₁) (G.degree y₁ - if G.Adj y₂ y₁ then 2 else 1) 3 else 0) =
      ((if e01 then 2 * penF840 (G.degree y₀) (G.degree y₁) +
          edgeRho840 (G.degree y₀) (G.degree y₀ - if e02 then 2 else 1) 3 +
          edgeRho840 (G.degree y₁) (G.degree y₁ - if e12 then 2 else 1) 3 else 0 : ℤ) : ℚ) / 840 := by
    by_cases h : G.Adj y₀ y₁
    · have h' : G.Adj y₁ y₀ := h.symm
      have he01 : e01 = true := decide_eq_true h
      have h02' : (if G.Adj y₂ y₀ then 2 else 1) = if e02 then 2 else 1 := by
        by_cases ha : G.Adj y₀ y₂ <;> simp [e02, ha, adj_comm]
      have h12' : (if G.Adj y₂ y₁ then 2 else 1) = if e12 then 2 else 1 := by
        by_cases ha : G.Adj y₁ y₂ <;> simp [e12, ha, adj_comm]
      simp only [h, h', he01, ↓reduceIte, hp01, hp10, edgeRho, h02', h12']
      push_cast; ring
    · have h' : ¬ G.Adj y₁ y₀ := fun h1 => h h1.symm
      have he01 : e01 = false := decide_eq_false h
      simp [h, h', he01]
  have hsum_pair02 :
      (if G.Adj y₀ y₂ then penF (G.degree y₀) (G.degree y₂) else 0) +
      (if G.Adj y₂ y₀ then penF (G.degree y₂) (G.degree y₀) else 0) +
      (if G.Adj y₀ y₂ then
        edgeRho (G.degree y₀) (G.degree y₀ - if G.Adj y₁ y₀ then 2 else 1) 3 +
        edgeRho (G.degree y₂) (G.degree y₂ - if G.Adj y₁ y₂ then 2 else 1) 3 else 0) =
      ((if e02 then 2 * penF840 (G.degree y₀) (G.degree y₂) +
          edgeRho840 (G.degree y₀) (G.degree y₀ - if e01 then 2 else 1) 3 +
          edgeRho840 (G.degree y₂) (G.degree y₂ - if e12 then 2 else 1) 3 else 0 : ℤ) : ℚ) / 840 := by
    by_cases h : G.Adj y₀ y₂
    · have h' : G.Adj y₂ y₀ := h.symm
      have he02 : e02 = true := decide_eq_true h
      have h01' : (if G.Adj y₁ y₀ then 2 else 1) = if e01 then 2 else 1 := by
        by_cases ha : G.Adj y₀ y₁ <;> simp [e01, ha, adj_comm]
      have h12' : (if G.Adj y₁ y₂ then 2 else 1) = if e12 then 2 else 1 := by
        by_cases ha : G.Adj y₁ y₂ <;> simp [e12, ha]
      simp only [h, h', he02, ↓reduceIte, hp02, hp20, edgeRho, h01', h12']
      push_cast; ring
    · have h' : ¬ G.Adj y₂ y₀ := fun h1 => h h1.symm
      have he02 : e02 = false := decide_eq_false h
      simp [h, h', he02]
  have hsum_pair12 :
      (if G.Adj y₁ y₂ then penF (G.degree y₁) (G.degree y₂) else 0) +
      (if G.Adj y₂ y₁ then penF (G.degree y₂) (G.degree y₁) else 0) +
      (if G.Adj y₁ y₂ then
        edgeRho (G.degree y₁) (G.degree y₁ - if G.Adj y₀ y₁ then 2 else 1) 3 +
        edgeRho (G.degree y₂) (G.degree y₂ - if G.Adj y₀ y₂ then 2 else 1) 3 else 0) =
      ((if e12 then 2 * penF840 (G.degree y₁) (G.degree y₂) +
          edgeRho840 (G.degree y₁) (G.degree y₁ - if e01 then 2 else 1) 3 +
          edgeRho840 (G.degree y₂) (G.degree y₂ - if e02 then 2 else 1) 3 else 0 : ℤ) : ℚ) / 840 := by
    by_cases h : G.Adj y₁ y₂
    · have h' : G.Adj y₂ y₁ := h.symm
      have he12 : e12 = true := decide_eq_true h
      have h01' : (if G.Adj y₀ y₁ then 2 else 1) = if e01 then 2 else 1 := by
        by_cases ha : G.Adj y₀ y₁ <;> simp [e01, ha]
      have h02' : (if G.Adj y₀ y₂ then 2 else 1) = if e02 then 2 else 1 := by
        by_cases ha : G.Adj y₀ y₂ <;> simp [e02, ha]
      simp only [h, h', he12, ↓reduceIte, hp12, hp21, edgeRho, h01', h02']
      push_cast; ring
    · have h' : ¬ G.Adj y₂ y₁ := fun h1 => h h1.symm
      have he12 : e12 = false := decide_eq_false h
      simp [h, h', he12]
  have hsym01 : decide (G.Adj y₁ y₀) = e01 := by simp [e01, adj_comm]
  have hsym02 : decide (G.Adj y₂ y₀) = e02 := by simp [e02, adj_comm]
  have hsym12 : decide (G.Adj y₂ y₁) = e12 := by simp [e12, adj_comm]
  rw [hsym01] at he1
  rw [hsym02, hsym12] at he2
  -- Expand total17b840 in htot_q and conclude at least one of the three edges works!
  unfold total17b840 at htot_q
  push_cast at htot_q hsum_pair01 hsum_pair02 hsum_pair12
  have hsum_le :
      (1 - (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, y₀)})))) +
      (1 - (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, y₁)})))) +
      (1 - (modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, y₂)})))) ≤ 0 := by
    rw [hp41, hp40, hp41', hp42] at b0 b1 b2
    linarith
  by_cases h0 : (1 : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, y₀)}))
  · exact ⟨{s(u, y₀)}, isEdgeMatching_singleton G hu0, by simp, by simpa⟩
  · by_cases h1 : (1 : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts {s(u, y₁)}))
    · exact ⟨{s(u, y₁)}, isEdgeMatching_singleton G hu1, by simp, by simpa⟩
    · exact ⟨{s(u, y₂)}, isEdgeMatching_singleton G hu2, by simp,
        by rw [Finset.card_singleton, Nat.cast_one]; linarith⟩

/-- Complete Phase 1: Every subquartic graph with at least one leaf (degree-1 vertex) admits a
nonempty matching `M₀` with `ΔH_f(M₀) ≥ |M₀|`. -/
lemma step_phase1 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v ≤ 4)
    (h1 : ∃ v : V, G.degree v = 1) :
    ∃ M₀ : Finset (Sym2 V), IsEdgeMatching G M₀ ∧ M₀.Nonempty ∧
      (M₀.card : ℚ) ≤ modHarmonic G - modHarmonic (deleteVerts G (matchingVerts M₀)) := by
  have hex_leaf : ∃ u : V, 0 < leafCount G u := by
    obtain ⟨l, hl1⟩ := h1
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hl1]; omega : 0 < (G.neighborFinset l).card)
    have hul : G.Adj u l := ((G.mem_neighborFinset l u).mp hu).symm
    exact ⟨u, Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u l).mpr hul, hl1⟩⟩⟩
  by_cases hstar : ∃ u : V, 0 < leafCount G u ∧ leafCount G u = G.degree u
  · obtain ⟨u, hpos, heq⟩ := hstar
    exact step_phase1_0 G hdeg hpos heq
  · push Not at hstar
    have hnostar : ∀ u : V, 0 < leafCount G u → leafCount G u < G.degree u := fun u hpos => by
      have hle := leafCount_le_degree G u
      have hne := hstar u hpos
      omega
    by_cases hlc3 : ∃ u : V, leafCount G u = 3
    · obtain ⟨u, hlu⟩ := hlc3
      exact step_phase1_1 G hdeg hnostar hlu
    · have hlc2 : ∀ u : V, leafCount G u ≤ 2 := fun u => by
        have hle := leafCount_le_degree G u
        have h4 := hdeg u
        by_cases hpos : 0 < leafCount G u
        · have hlt := hnostar u hpos
          have hne3 : leafCount G u ≠ 3 := fun h => hlc3 ⟨u, h⟩
          omega
        · omega
      by_cases h32 : ∃ u : V, G.degree u = 3 ∧ leafCount G u = 2
      · obtain ⟨u, hu3, hlu⟩ := h32
        exact step_phase1_2 G hdeg hlc2 hu3 hlu
      · have h31 : ∀ u : V, G.degree u = 3 → leafCount G u ≤ 1 := fun u hu3 => by
          have h2 := hlc2 u
          have hne2 : leafCount G u ≠ 2 := fun h => h32 ⟨u, hu3, h⟩
          omega
        by_cases h42 : ∃ u : V, G.degree u = 4 ∧ leafCount G u = 2
        · obtain ⟨u, hu4, hlu⟩ := h42
          exact step_phase1_3 G hdeg hlc2 h31 hu4 hlu
        · have hlc1 : ∀ u : V, leafCount G u ≤ 1 := fun u => by
            have h2 := hlc2 u
            have h4 := hdeg u
            have hle := leafCount_le_degree G u
            by_cases hpos : 0 < leafCount G u
            · have hlt := hnostar u hpos
              have hne42 : ¬ (G.degree u = 4 ∧ leafCount G u = 2) := fun h => h42 ⟨u, h⟩
              have h3 := h31 u
              omega
            · omega
          by_cases h14 : ∃ u : V, G.degree u = 2 ∧ leafCount G u = 1
          · obtain ⟨u, hu2, hlu⟩ := h14
            exact step_phase1_4 G hdeg hlc1 hu2 hlu
          · have hno14 : ∀ u : V, G.degree u = 2 → leafCount G u = 0 := fun u hu2 => by
              have h1' := hlc1 u
              have hne : leafCount G u ≠ 1 := fun h => h14 ⟨u, hu2, h⟩
              omega
            have hleaf_ge3 : ∀ u : V, leafCount G u = 1 → 3 ≤ G.degree u := fun u hlu => by
              have hlt := hnostar u (by omega)
              have hne2 : G.degree u ≠ 2 := fun h => by have := hno14 u h; omega
              omega
            by_cases h15 : ∃ u v : V, G.Adj u v ∧ leafCount G u = 1 ∧ leafCount G v = 1
            · obtain ⟨u, v, huv, hlu, hlv⟩ := h15
              exact step_phase1_5 G hdeg hlc1 huv (hleaf_ge3 u hlu) (hleaf_ge3 v hlv) hlu hlv
            · have hno15 : ∀ a b : V, G.Adj a b → leafCount G a = 1 → leafCount G b = 0 := fun a b hab hla => by
                have hb1 := hlc1 b
                have hne : leafCount G b ≠ 1 := fun h => h15 ⟨a, b, hab, hla, h⟩
                omega
              by_cases h16a : ∃ u w z : V, leafCount G u = 1 ∧ G.degree w = 2 ∧
                  G.neighborFinset w = {u, z} ∧ G.Adj u z
              · obtain ⟨u, w, z, hlu, hw2, hNw, huz⟩ := h16a
                exact step_phase1_6a G hdeg hlc1 (hleaf_ge3 u hlu) hlu hw2 hNw huz
              · push Not at h16a
                by_cases h16b : ∃ u : V, G.degree u = 3 ∧ leafCount G u = 1 ∧ 0 < deg2Count G u
                · obtain ⟨u, hu3, hlu, hk2⟩ := h16b
                  exact step_phase1_6b G hdeg hlc1 hno14 hno15 h16a hu3 hlu hk2
                · have hno16b : ∀ u : V, G.degree u = 3 → leafCount G u = 1 → deg2Count G u = 0 := fun u hu3 hlu => by
                    by_contra h; exact h16b ⟨u, hu3, hlu, Nat.pos_of_ne_zero h⟩
                  by_cases h16c : ∃ u : V, G.degree u = 4 ∧ leafCount G u = 1 ∧ 2 ≤ deg2Count G u
                  · obtain ⟨u, hu4, hlu, hk2⟩ := h16c
                    exact step_phase1_6c G hdeg hlc1 hno14 hno15 h16a hno16b hu4 hlu hk2
                  · have hno16c : ∀ u : V, G.degree u = 4 → leafCount G u = 1 → deg2Count G u ≤ 1 := fun u hu4 hlu => by
                      by_contra h; exact h16c ⟨u, hu4, hlu, by omega⟩
                    by_cases h16d : ∃ u : V, G.degree u = 4 ∧ leafCount G u = 1 ∧ deg2Count G u = 1
                    · obtain ⟨u, hu4, hlu, hk2⟩ := h16d
                      exact step_phase1_6d G hdeg hlc1 hno14 hno15 h16a hno16b hno16c hu4 hlu hk2
                    · have hK2 : ∀ u : V, leafCount G u = 1 → deg2Count G u = 0 := fun u hlu => by
                        have h3 := hleaf_ge3 u hlu
                        have h4 := hdeg u
                        have hc : G.degree u = 3 ∨ G.degree u = 4 := by omega
                        rcases hc with hu3 | hu4
                        · exact hno16b u hu3 hlu
                        · have hle := hno16c u hu4 hlu
                          have hne1 : deg2Count G u ≠ 1 := fun h => h16d ⟨u, hu4, hlu, h⟩
                          omega
                      by_cases h17a : ∃ u : V, G.degree u = 3 ∧ leafCount G u = 1
                      · obtain ⟨u, hu3, hlu⟩ := h17a
                        exact step_phase1_7a G hdeg hlc1 hno14 hno15 hK2 hu3 hlu
                      · have h30 : ∀ u : V, G.degree u = 3 → leafCount G u = 0 := fun u hu3 => by
                          have hle := hlc1 u
                          have hne1 : leafCount G u ≠ 1 := fun h => h17a ⟨u, hu3, h⟩
                          omega
                        obtain ⟨u, hpos⟩ := hex_leaf
                        have hlu : leafCount G u = 1 := by have := hlc1 u; omega
                        have hu4 : G.degree u = 4 := by
                          have h3 := hleaf_ge3 u hlu
                          have h4 := hdeg u
                          have hne3 : G.degree u ≠ 3 := fun h => by have := h30 u h; omega
                          omega
                        exact step_phase1_7b G hdeg hlc1 hno14 hno15 hK2 h30 hu4 hlu

end Phase1

/-! ### Main Theorems: Proof of Conjecture 1 (Gupta, arXiv:2606.15761v3) -/

section MainTheorems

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
  have hstep : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ v : V, H.degree v ≤ 4) → H.edgeFinset.Nonempty →
      ∃ M₀ : Finset (Sym2 V), IsEdgeMatching H M₀ ∧ M₀.Nonempty ∧
        (M₀.card : ℚ) ≤ modHarmonic H - modHarmonic (deleteVerts H (matchingVerts M₀)) := by
    intro H _ hHdeg hHne
    by_cases h1 : ∃ v : V, H.degree v = 1
    · exact step_phase1 H hHdeg h1
    · push Not at h1
      have hge2 : ∀ v : V, 0 < H.degree v → 2 ≤ H.degree v := fun v hv => by
        have := h1 v; omega
      by_cases h2 : ∃ v : V, H.degree v = 2
      · exact step_phase2 H hHdeg hge2 h2
      · push Not at h2
        have hge3 : ∀ v : V, 0 < H.degree v → 3 ≤ H.degree v := fun v hv => by
          have := hge2 v hv; have := h2 v; omega
        exact step_phase3 H hHdeg hHne hge3
  exact (saturationNumber_le_modHarmonic_of_step hstep G hdeg).trans
    (modHarmonic_le_harmonicIndex G)

/-- **Conjecture 1** (Section 5 of Gupta, arXiv:2606.15761v3), stated verbatim for connected
finite simple graphs of maximum degree at most `4`. -/
theorem connected_subquartic_saturation_le_harmonic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hconn : G.Connected)
    (hdeg : ∀ v : V, G.degree v ≤ 4) :
    (saturationNumber G : ℚ) ≤ harmonicIndex G :=
  subquartic_saturation_le_harmonic G hdeg

end MainTheorems

/-! ### Kernel-Checked Sanity Tests Confirming Definitions Against arXiv:2606.15761v3 -/

section SanityTests

lemma isMaximalEdgeMatching_of_covers_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Finset (Sym2 V)) (hM : IsEdgeMatching G M)
    (hcov : ∀ a b : V, G.Adj a b → ∃ e' ∈ M, a ∈ e' ∨ b ∈ e') :
    IsMaximalEdgeMatching G M := by
  refine ⟨hM, fun e he heM hM' => ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨e', he'M, hmem⟩ := hcov a b he
    rcases hM'.2 s(a, b) (Finset.mem_insert_self _ _) e' (Finset.mem_insert_of_mem he'M) with rfl | hdisj
    · exact heM he'M
    · rcases hmem with ha | hb
      · exact hdisj a ⟨Sym2.mem_mk_left a b, ha⟩
      · exact hdisj b ⟨Sym2.mem_mk_right a b, hb⟩

lemma one_le_saturationNumber_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    1 ≤ saturationNumber G := by
  unfold saturationNumber
  have hne : {n | ∃ M : Finset (Sym2 V), IsMaximalEdgeMatching G M ∧ M.card = n}.Nonempty := by
    obtain ⟨M, _, hmax⟩ := exists_maximal_matching_superset G ∅
      ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    exact ⟨M.card, M, hmax, rfl⟩
  refine le_csInf hne ?_
  rintro n ⟨M, hmax, rfl⟩
  by_contra hlt
  have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
  have h := hmax.2 s(u, v) huv (by rw [hM0]; exact Finset.notMem_empty _)
  rw [hM0] at h
  exact h (isEdgeMatching_singleton G huv)

lemma two_le_saturationNumber_of_no_singleton_cover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u₀ v₀ : V} (h0 : G.Adj u₀ v₀)
    (hdisj_edge : ∀ a b : V, G.Adj a b → ∃ c d : V, G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    2 ≤ saturationNumber G := by
  unfold saturationNumber
  have hne : {n | ∃ M : Finset (Sym2 V), IsMaximalEdgeMatching G M ∧ M.card = n}.Nonempty := by
    obtain ⟨M, _, hmax⟩ := exists_maximal_matching_superset G ∅
      ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
    exact ⟨M.card, M, hmax, rfl⟩
  refine le_csInf hne ?_
  rintro n ⟨M, hmax, rfl⟩
  by_contra hlt
  have hc : M.card = 0 ∨ M.card = 1 := by omega
  rcases hc with h0' | h1'
  · have hM0 : M = ∅ := Finset.card_eq_zero.mp h0'
    have h := hmax.2 s(u₀, v₀) h0 (by rw [hM0]; exact Finset.notMem_empty _)
    rw [hM0] at h
    exact h (isEdgeMatching_singleton G h0)
  · obtain ⟨e, heq⟩ := Finset.card_eq_one.mp h1'
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := hmax.1.1 s(a, b) (by rw [heq]; simp)
      obtain ⟨c, d, hcd, hac, had, hbc, hbd⟩ := hdisj_edge a b hab
      have hnin : s(c, d) ∉ M := by
        rw [heq, Finset.mem_singleton, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hac h.symm
        · exact hbc h.symm
      have h := hmax.2 s(c, d) hcd hnin
      rw [heq] at h
      exact h (isEdgeMatching_pair G hcd hab hac.symm hbc.symm had.symm hbd.symm)

/-- The path graph `P_n` on `Fin n`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun i j => inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

/-- The star graph `K_{1, n}` on `Fin (n + 1)` with center `0`. -/
def starGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj i j := (i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance (n : ℕ) : DecidableRel (starGraph n).Adj :=
  fun i j => inferInstanceAs (Decidable ((i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0)))

/-- The 5-cycle `C_5` on `Fin 5`. -/
def cycle5Graph : SimpleGraph (Fin 5) where
  Adj i j := (i.1 + 1) % 5 = j.1 ∨ (j.1 + 1) % 5 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

instance : DecidableRel cycle5Graph.Adj :=
  fun i j => inferInstanceAs (Decidable ((i.1 + 1) % 5 = j.1 ∨ (j.1 + 1) % 5 = i.1))

/-- Sanity test 1: empty graph has `μ* = 0` and `H = 0`. -/
lemma sanity_empty :
    saturationNumber (⊥ : SimpleGraph Empty) = 0 ∧
      harmonicIndex (⊥ : SimpleGraph Empty) = 0 := by
  have hE : @SimpleGraph.edgeFinset Empty ⊥ (⊥ : SimpleGraph Empty).fintypeEdgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ a _ => exact a.elim
  refine ⟨saturationNumber_eq_zero_of_edgeFinset_empty (⊥ : SimpleGraph Empty) hE, ?_⟩
  unfold harmonicIndex; rw [hE, Finset.sum_empty]

/-- Sanity test 2: edgeless graph on 3 vertices has `μ* = 0` and `H = 0`. -/
lemma sanity_edgeless3 :
    saturationNumber (⊥ : SimpleGraph (Fin 3)) = 0 ∧
      harmonicIndex (⊥ : SimpleGraph (Fin 3)) = 0 := by
  have hE : @SimpleGraph.edgeFinset (Fin 3) ⊥ (⊥ : SimpleGraph (Fin 3)).fintypeEdgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ a b => simp
  refine ⟨saturationNumber_eq_zero_of_edgeFinset_empty (⊥ : SimpleGraph (Fin 3)) hE, ?_⟩
  unfold harmonicIndex; rw [hE, Finset.sum_empty]

/-- Sanity test 3: `K_2` is sharp with `μ*(K_2) = 1` and `H(K_2) = 1`. -/
lemma sanity_K2 :
    saturationNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      harmonicIndex (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hle : saturationNumber (⊤ : SimpleGraph (Fin 2)) ≤ 1 := by
    refine Nat.sInf_le ⟨{s(0, 1)}, ?_, Finset.card_singleton _⟩
    exact isMaximalEdgeMatching_of_covers_edges _ _ (isEdgeMatching_singleton _ h01) (by decide)
  have hge : 1 ≤ saturationNumber (⊤ : SimpleGraph (Fin 2)) :=
    one_le_saturationNumber_of_adj _ h01
  have hE : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with
    | _ a b => simp only [mem_edgeFinset, Finset.mem_singleton, Sym2.eq_iff]; revert a b; decide
  have hd : ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree i = 1 := by
    intro i; rw [← card_neighborFinset_eq_degree]; revert i; decide
  refine ⟨by omega, ?_⟩
  unfold harmonicIndex; rw [hE, Finset.sum_singleton]; simp [hd]; norm_num

/-- Sanity test 4: `P_3` has `μ*(P_3) = 1` and `H(P_3) = 4/3`. -/
lemma sanity_P3 :
    saturationNumber (pathGraph 3) = 1 ∧ harmonicIndex (pathGraph 3) = 4 / 3 := by
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have hle : saturationNumber (pathGraph 3) ≤ 1 := by
    refine Nat.sInf_le ⟨{s(0, 1)}, ?_, Finset.card_singleton _⟩
    exact isMaximalEdgeMatching_of_covers_edges _ _ (isEdgeMatching_singleton _ h01) (by decide)
  have hge : 1 ≤ saturationNumber (pathGraph 3) := one_le_saturationNumber_of_adj _ h01
  have hE : (pathGraph 3).edgeFinset = {s(0, 1), s(1, 2)} := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      revert a b; decide
  have hd : ∀ i : Fin 3, (pathGraph 3).degree i = if i = 1 then 2 else 1 := by
    intro i; rw [← card_neighborFinset_eq_degree]; revert i; decide
  refine ⟨by omega, ?_⟩
  unfold harmonicIndex
  rw [hE, Finset.sum_pair (by decide)]
  simp [hd]; norm_num

/-- Sanity test 5: `P_4` has `μ*(P_4) = 1` (not `ν(P_4) = 2`, via middle edge `{1, 2}`)
and `H(P_4) = 11/6`. -/
lemma sanity_P4 :
    saturationNumber (pathGraph 4) = 1 ∧ harmonicIndex (pathGraph 4) = 11 / 6 := by
  have h12 : (pathGraph 4).Adj 1 2 := by decide
  have hle : saturationNumber (pathGraph 4) ≤ 1 := by
    refine Nat.sInf_le ⟨{s(1, 2)}, ?_, Finset.card_singleton _⟩
    exact isMaximalEdgeMatching_of_covers_edges _ _ (isEdgeMatching_singleton _ h12) (by decide)
  have hge : 1 ≤ saturationNumber (pathGraph 4) := one_le_saturationNumber_of_adj _ h12
  have hE : (pathGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      revert a b; decide
  have hd : ∀ i : Fin 4, (pathGraph 4).degree i = if i = 0 ∨ i = 3 then 1 else 2 := by
    intro i; rw [← card_neighborFinset_eq_degree]; revert i; decide
  refine ⟨by omega, ?_⟩
  unfold harmonicIndex
  rw [hE, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [hd]; norm_num

/-- Sanity test 6: `K_{1,4}` has `μ*(K_{1,4}) = 1` and `H(K_{1,4}) = 8/5`. -/
lemma sanity_K14 :
    saturationNumber (starGraph 4) = 1 ∧ harmonicIndex (starGraph 4) = 8 / 5 := by
  have h01 : (starGraph 4).Adj 0 1 := by decide
  have hle : saturationNumber (starGraph 4) ≤ 1 := by
    refine Nat.sInf_le ⟨{s(0, 1)}, ?_, Finset.card_singleton _⟩
    exact isMaximalEdgeMatching_of_covers_edges _ _ (isEdgeMatching_singleton _ h01) (by decide)
  have hge : 1 ≤ saturationNumber (starGraph 4) := one_le_saturationNumber_of_adj _ h01
  have hE : (starGraph 4).edgeFinset = {s(0, 1), s(0, 2), s(0, 3), s(0, 4)} := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      revert a b; decide
  have hd : ∀ i : Fin 5, (starGraph 4).degree i = if i = 0 then 4 else 1 := by
    intro i; rw [← card_neighborFinset_eq_degree]; revert i; decide
  refine ⟨by omega, ?_⟩
  unfold harmonicIndex
  rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [hd]; norm_num

/-- Sanity test 7: `C_5` has `μ*(C_5) = 2` and `H(C_5) = 5/2`. -/
lemma sanity_C5 :
    saturationNumber cycle5Graph = 2 ∧ harmonicIndex cycle5Graph = 5 / 2 := by
  have h01 : cycle5Graph.Adj 0 1 := by decide
  have h23 : cycle5Graph.Adj 2 3 := by decide
  have hle : saturationNumber cycle5Graph ≤ 2 := by
    refine Nat.sInf_le ⟨{s(0, 1), s(2, 3)}, ?_, by decide⟩
    exact isMaximalEdgeMatching_of_covers_edges _ _
      (isEdgeMatching_pair _ h01 h23 (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hge : 2 ≤ saturationNumber cycle5Graph :=
    two_le_saturationNumber_of_no_singleton_cover _ h01 (by decide)
  have hE : cycle5Graph.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)} := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      revert a b; decide
  have hd : ∀ i : Fin 5, cycle5Graph.degree i = 2 := by
    intro i; rw [← card_neighborFinset_eq_degree]; revert i; decide
  refine ⟨by omega, ?_⟩
  unfold harmonicIndex
  rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [hd]; norm_num

/-- Sanity test 8: `K_4` is sharp (3-regular) with `μ*(K_4) = 2` and `H(K_4) = 2`. -/
lemma sanity_K4 :
    saturationNumber (⊤ : SimpleGraph (Fin 4)) = 2 ∧
      harmonicIndex (⊤ : SimpleGraph (Fin 4)) = 2 := by
  have h01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
  have h23 : (⊤ : SimpleGraph (Fin 4)).Adj 2 3 := by decide
  have hle : saturationNumber (⊤ : SimpleGraph (Fin 4)) ≤ 2 := by
    refine Nat.sInf_le ⟨{s(0, 1), s(2, 3)}, ?_, by decide⟩
    exact isMaximalEdgeMatching_of_covers_edges _ _
      (isEdgeMatching_pair _ h01 h23 (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hge : 2 ≤ saturationNumber (⊤ : SimpleGraph (Fin 4)) :=
    two_le_saturationNumber_of_no_singleton_cover _ h01 (by decide)
  have hE : (⊤ : SimpleGraph (Fin 4)).edgeFinset =
      {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      revert a b; decide
  have hd : ∀ i : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree i = 3 := by
    intro i; rw [← card_neighborFinset_eq_degree]; revert i; decide
  refine ⟨by omega, ?_⟩
  unfold harmonicIndex
  rw [hE, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [hd]; norm_num

end SanityTests

end SubquarticHarmonicSaturation
