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
/-
Proof of Conjecture 5.5 of Yasemin Büyükçolak and Kirsti Kuenzel,
"Girth Bounds for Well-ve-Covered Graphs", arXiv:2612.08962v1 (5 Dec 2026).

Main results certified in this file:
1. `WellVeCoveredGirth8.wellVeCovered_egirth_ge_eight_iso_C9`:
   Every finite, simple, connected, well-ve-covered graph `G` with minimum degree
   `δ(G) ≥ 2` and extended girth `egirth G ≥ 8` is isomorphic to the 9-cycle `C₉`.
2. `WellVeCoveredGirth8.conjecture_5_5`:
   There is no finite, simple, connected, well-ve-covered graph `G` with
   `δ(G) ≥ 2` and `g(G) = 8`.
3. `WellVeCoveredGirth8.wellVeCovered_girth_ge_eight_eq_nine`:
   Every finite, simple, connected, well-ve-covered graph `G` with `δ(G) ≥ 2`
   and `g(G) ≥ 8` has `g(G) = 9`.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Tactic

@[expose] public section

namespace WellVeCoveredGirth8

open SimpleGraph Finset

section Definitions

variable {V : Type*}

/-- A vertex `v` ve-dominates an edge `u ~ w` if `v ∈ N[u] ∪ N[w]`, i.e., `v` is
incident to the edge or adjacent to one of its endpoints. -/
def VeDominatesEdge (G : SimpleGraph V) (v u w : V) : Prop :=
  v = u ∨ G.Adj v u ∨ v = w ∨ G.Adj v w

/-- A vertex `v` dominates a vertex `u` if `u ∈ N[v]`, i.e., `v = u` or `G.Adj v u`. -/
def DominatesVertex (G : SimpleGraph V) (v u : V) : Prop :=
  v = u ∨ G.Adj v u

/-- A set `D : Finset V` dominates a vertex `u` if some `v ∈ D` dominates `u`. -/
def SetDominatesVertex (G : SimpleGraph V) (D : Finset V) (u : V) : Prop :=
  ∃ v ∈ D, DominatesVertex G v u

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

/-- A set `D : Finset V` is a dominating set of `G` if every vertex of `G` lies in `N[D]`. -/
def IsDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ u : V, SetDominatesVertex G D u

/-- A set `D : Finset V` is a 2-packing of `G` if closed neighborhoods of distinct
vertices in `D` are pairwise disjoint. -/
def IsTwoPacking (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ∀ x : V, ¬ (DominatesVertex G u x ∧ DominatesVertex G v x)

/-- An efficient dominating set is a dominating set that is also a 2-packing. -/
def IsEfficientDom (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsDominating G D ∧ IsTwoPacking G D

/-- An edge `u ~ w` is private for `d ∈ D` if `d` is the unique vertex in `D` that
ve-dominates `u ~ w`. -/
def IsPrivateEdge (G : SimpleGraph V) (D : Finset V) (d u w : V) : Prop :=
  G.Adj u w ∧ d ∈ D ∧ VeDominatesEdge G d u w ∧
    ∀ d' ∈ D, VeDominatesEdge G d' u w → d' = d

end Definitions

/-! ### Section 1: Elementary Properties of ve-Domination and Girth ≥ 8 -/

section BasicLemmas

variable {V : Type*} {G : SimpleGraph V}

lemma veDominatesEdge_iff_dom {v u w : V} :
    VeDominatesEdge G v u w ↔ DominatesVertex G v u ∨ DominatesVertex G v w := by
  simp only [VeDominatesEdge, DominatesVertex, or_assoc]

lemma isVeDominating_iff_compl_indep {D : Finset V} :
    IsVeDominating G D ↔
      ∀ u w : V, G.Adj u w → SetDominatesVertex G D u ∨ SetDominatesVertex G D w := by
  constructor
  · intro h u w hadj
    obtain ⟨v, hvD, hve⟩ := h u w hadj
    rw [veDominatesEdge_iff_dom] at hve
    rcases hve with h1 | h2
    · exact Or.inl ⟨v, hvD, h1⟩
    · exact Or.inr ⟨v, hvD, h2⟩
  · intro h u w hadj
    rcases h u w hadj with ⟨v, hvD, h1⟩ | ⟨v, hvD, h2⟩
    · exact ⟨v, hvD, veDominatesEdge_iff_dom.mpr (Or.inl h1)⟩
    · exact ⟨v, hvD, veDominatesEdge_iff_dom.mpr (Or.inr h2)⟩

lemma isVeDominating_mono {D₁ D₂ : Finset V} (hsub : D₁ ⊆ D₂) (h : IsVeDominating G D₁) :
    IsVeDominating G D₂ := fun u w hadj =>
  let ⟨v, hv, hve⟩ := h u w hadj
  ⟨v, hsub hv, hve⟩

lemma isIndepFinset_subset {D₁ D₂ : Finset V} (hsub : D₁ ⊆ D₂) (h : IsIndepFinset G D₂) :
    IsIndepFinset G D₁ := fun u hu w hw => h u (hsub hu) w (hsub hw)

lemma isDominating_imp_isVeDominating {D : Finset V} (h : IsDominating G D) :
    IsVeDominating G D := by
  rw [isVeDominating_iff_compl_indep]
  intro u _ _
  exact Or.inl (h u)

lemma exists_min_subset_of_indep_veDom {S : Finset V}
    (hind : IsIndepFinset G S) (hve : IsVeDominating G S) :
    ∃ D ⊆ S, IsMinIndepVeDominating G D := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hmin : ∀ D' ⊂ S, ¬ IsVeDominating G D'
    · exact ⟨S, Subset.rfl, hind, hve, hmin⟩
    · push Not at hmin
      obtain ⟨D', hss, hve'⟩ := hmin
      have hlt : D'.card < n := by rw [← hcard]; exact card_lt_card hss
      obtain ⟨D, hsub, hDmin⟩ := ih D'.card hlt (isIndepFinset_subset hss.subset hind) hve' rfl
      exact ⟨D, hsub.trans hss.subset, hDmin⟩

lemma exists_maximal_indep_superset [Fintype V] [DecidableEq V]
    {U P : Finset V} (hsub : P ⊆ U) (hind : IsIndepFinset G P) :
    ∃ A : Finset V, P ⊆ A ∧ A ⊆ U ∧ IsIndepFinset G A ∧
      ∀ x ∈ U, x ∉ A → ∃ a ∈ A, G.Adj a x := by
  classical
  let cands : Finset (Finset V) :=
    U.powerset.filter (fun A => P ⊆ A ∧ IsIndepFinset G A)
  have hne : cands.Nonempty := ⟨P, mem_filter.mpr ⟨mem_powerset.mpr hsub, Subset.rfl, hind⟩⟩
  obtain ⟨A, hAmem, hAmax⟩ := cands.exists_max_image card hne
  have hAsub : A ⊆ U := mem_powerset.mp (mem_filter.mp hAmem).1
  have hPA : P ⊆ A := (mem_filter.mp hAmem).2.1
  have hAind : IsIndepFinset G A := (mem_filter.mp hAmem).2.2
  refine ⟨A, hPA, hAsub, hAind, fun x hxU hxnA => ?_⟩
  by_contra hno
  push Not at hno
  have hA'ind : IsIndepFinset G (insert x A) := by
    intro u hu w hw hadj
    rcases mem_insert.mp hu with rfl | huA <;> rcases mem_insert.mp hw with rfl | hwA
    · exact G.ne_of_adj hadj rfl
    · exact hno w hwA hadj.symm
    · exact hno u huA hadj
    · exact hAind u huA w hwA hadj
  have hA'mem : insert x A ∈ cands := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hxU hAsub), hPA.trans (subset_insert x A), hA'ind⟩
  have hle := hAmax (insert x A) hA'mem
  rw [card_insert_of_notMem hxnA] at hle
  omega

lemma exists_minIndepVeDom [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset V, IsMinIndepVeDominating G D := by
  obtain ⟨S, _, _, hSind, hSmax⟩ :=
    exists_maximal_indep_superset (G := G) (U := univ) (P := ∅) (empty_subset _) (by simp [IsIndepFinset])
  have hSdom : IsDominating G S := fun x => by
    by_cases hx : x ∈ S
    · exact ⟨x, hx, Or.inl rfl⟩
    · obtain ⟨s, hs, hadj⟩ := hSmax x (mem_univ x) hx
      exact ⟨s, hs, Or.inr hadj⟩
  obtain ⟨D, _, hD⟩ := exists_min_subset_of_indep_veDom hSind (isDominating_imp_isVeDominating hSdom)
  exact ⟨D, hD⟩

lemma isMinIndepVeDominating_iff_privateEdge [DecidableEq V] {D : Finset V}
    (hind : IsIndepFinset G D) (hve : IsVeDominating G D) :
    IsMinIndepVeDominating G D ↔ ∀ d ∈ D, ∃ u w : V, IsPrivateEdge G D d u w := by
  constructor
  · intro hmin d hd
    have hnot : ¬ IsVeDominating G (D.erase d) := hmin.2.2 (D.erase d) (erase_ssubset hd)
    unfold IsVeDominating at hnot
    push Not at hnot
    obtain ⟨u, w, hadj, hno⟩ := hnot
    obtain ⟨v, hvD, hvev⟩ := hve u w hadj
    have hvd : v = d := by
      by_contra hne
      exact hno v (mem_erase.mpr ⟨hne, hvD⟩) hvev
    subst hvd
    refine ⟨u, w, hadj, hd, hvev, fun d' hd' hved' => ?_⟩
    by_contra hne
    exact hno d' (mem_erase.mpr ⟨hne, hd'⟩) hved'
  · intro hpriv
    refine ⟨hind, hve, fun D' hss hve' => ?_⟩
    obtain ⟨d, hdD, hdnD'⟩ := exists_of_ssubset hss
    obtain ⟨u, w, hadj, _, _, huniq⟩ := hpriv d hdD
    obtain ⟨v, hvD', hvev⟩ := hve' u w hadj
    have hvd := huniq v (hss.subset hvD') hvev
    subst hvd
    exact hdnD' hvD'

lemma wellVeCovered_card_le {D S : Finset V}
    (hwvc : IsWellVeCovered G)
    (hD : IsMinIndepVeDominating G D)
    (hSind : IsIndepFinset G S)
    (hSve : IsVeDominating G S) :
    D.card ≤ S.card := by
  obtain ⟨S', hsub, hS'min⟩ := exists_min_subset_of_indep_veDom hSind hSve
  have heq := hwvc D S' hD hS'min
  rw [heq]
  exact card_le_card hsub

lemma wellVeCovered_min_of_card_eq {D S : Finset V}
    (hwvc : IsWellVeCovered G)
    (hD : IsMinIndepVeDominating G D)
    (hSind : IsIndepFinset G S)
    (hSve : IsVeDominating G S)
    (hcard : S.card = D.card) :
    IsMinIndepVeDominating G S := by
  obtain ⟨S', hsub, hS'min⟩ := exists_min_subset_of_indep_veDom hSind hSve
  have h1 : S'.card = D.card := hwvc S' D hS'min hD
  have hS'eq : S' = S := eq_of_subset_of_card_le hsub (by omega)
  rwa [← hS'eq]

lemma isEfficientDom_indep {D : Finset V} (h : IsEfficientDom G D) : IsIndepFinset G D := by
  intro u hu v hv hadj
  have hne : u ≠ v := G.ne_of_adj hadj
  exact h.2 u hu v hv hne v ⟨Or.inr hadj, Or.inl rfl⟩

lemma isEfficientDom_unique_dom {D : Finset V} (h : IsEfficientDom G D) (x : V) :
    ∃! d ∈ D, DominatesVertex G d x := by
  obtain ⟨d, hd, hdom⟩ := h.1 x
  refine ⟨d, ⟨hd, hdom⟩, fun d' ⟨hd', hdom'⟩ => ?_⟩
  by_contra hne
  exact h.2 d' hd' d hd hne x ⟨hdom', hdom⟩

lemma isEfficientDom_isMinIndepVeDom [DecidableEq V] {D : Finset V}
    (h : IsEfficientDom G D) (hdeg : ∀ v : V, ∃ u : V, G.Adj v u) :
    IsMinIndepVeDominating G D := by
  have hind := isEfficientDom_indep h
  have hve := isDominating_imp_isVeDominating h.1
  rw [isMinIndepVeDominating_iff_privateEdge hind hve]
  intro d hd
  obtain ⟨u, hadj⟩ := hdeg d
  refine ⟨d, u, hadj, hd, Or.inl rfl, fun d' hd' hve' => ?_⟩
  by_contra hne
  rw [veDominatesEdge_iff_dom] at hve'
  rcases hve' with h1 | h2
  · exact h.2 d' hd' d hd hne d ⟨h1, Or.inl rfl⟩
  · exact h.2 d' hd' d hd hne u ⟨h2, Or.inr hadj⟩

/-! #### Short-cycle exclusion helpers from `8 ≤ G.egirth` -/

lemma no_cycle_3 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c a) : False := by
  let w : G.Walk a a := .cons h1 (.cons h2 (.cons h3 .nil))
  have hab : a ≠ b := G.ne_of_adj h1
  have hbc : b ≠ c := G.ne_of_adj h2
  have hca : c ≠ a := G.ne_of_adj h3
  have hw : w.IsCircuit := {
    edges_nodup := by simp [w]; tauto
    ne_nil := by simp [w]
  }
  have hle : (8 : ℕ∞) ≤ w.length := hg.trans hw.egirth_le_length
  have hle' : 8 ≤ w.length := ENat.natCast_le_natCast.mp hle
  simp [w] at hle'

lemma no_cycle_4 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let w : G.Walk a a := .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
  have hab : a ≠ b := G.ne_of_adj h1
  have hbc : b ≠ c := G.ne_of_adj h2
  have hcd : c ≠ d := G.ne_of_adj h3
  have hda : d ≠ a := G.ne_of_adj h4
  have hw : w.IsCircuit := {
    edges_nodup := by simp [w]; tauto
    ne_nil := by simp [w]
  }
  have hle : (8 : ℕ∞) ≤ w.length := hg.trans hw.egirth_le_length
  have hle' : 8 ≤ w.length := ENat.natCast_le_natCast.mp hle
  simp [w] at hle'

lemma no_cycle_5 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c d e : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (h5 : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  let w : G.Walk a a := .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil))))
  have hab : a ≠ b := G.ne_of_adj h1
  have hbc : b ≠ c := G.ne_of_adj h2
  have hcd : c ≠ d := G.ne_of_adj h3
  have hde : d ≠ e := G.ne_of_adj h4
  have hea : e ≠ a := G.ne_of_adj h5
  have hw : w.IsCircuit := {
    edges_nodup := by simp [w]; tauto
    ne_nil := by simp [w]
  }
  have hle : (8 : ℕ∞) ≤ w.length := hg.trans hw.egirth_le_length
  have hle' : 8 ≤ w.length := ENat.natCast_le_natCast.mp hle
  simp [w] at hle'

lemma no_cycle_6 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c d e f : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (h4 : G.Adj d e) (h5 : G.Adj e f) (h6 : G.Adj f a)
    (hnd : [a, b, c, d, e, f].Nodup) : False := by
  let w : G.Walk a a :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil)))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  have hw : w.IsCircuit := {
    edges_nodup := by simp [w]; tauto
    ne_nil := by simp [w]
  }
  have hle : (8 : ℕ∞) ≤ w.length := hg.trans hw.egirth_le_length
  have hle' : 8 ≤ w.length := ENat.natCast_le_natCast.mp hle
  simp [w] at hle'

lemma no_cycle_7 (hg : (8 : ℕ∞) ≤ G.egirth) {a b c d e f g : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (h4 : G.Adj d e) (h5 : G.Adj e f) (h6 : G.Adj f g) (h7 : G.Adj g a)
    (hnd : [a, b, c, d, e, f, g].Nodup) : False := by
  let w : G.Walk a a :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 (.cons h7 .nil))))))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  have hw : w.IsCircuit := {
    edges_nodup := by simp [w]; tauto
    ne_nil := by simp [w]
  }
  have hle : (8 : ℕ∞) ≤ w.length := hg.trans hw.egirth_le_length
  have hle' : 8 ≤ w.length := ENat.natCast_le_natCast.mp hle
  simp [w] at hle'

lemma path_unique_of_len_sum_le_seven (hg : (8 : ℕ∞) ≤ G.egirth)
    {u v : V} {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length ≤ 7) : p = q := by
  by_contra hne
  obtain ⟨_, _, _, c, hc, hclen⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have h8 : (8 : ℕ∞) ≤ c.length := hg.trans hc.egirth_le_length
  have h8' : 8 ≤ c.length := ENat.natCast_le_natCast.mp h8
  omega

end BasicLemmas

/-! ### Section 2: Distance Layers and Lemma 3.1 -/

section DistanceLayers

variable {V : Type*} {G : SimpleGraph V}

/-- Layer `L_k(r) = {v : dist(r, v) = k}`. -/
noncomputable def layer [Fintype V] (G : SimpleGraph V) (r : V) (k : ℕ) : Finset V := by
  classical exact univ.filter (fun v => G.dist r v = k)

/-- Ball `B_k(r) = {v : dist(r, v) ≤ k}`. -/
noncomputable def ball [Fintype V] (G : SimpleGraph V) (r : V) (k : ℕ) : Finset V := by
  classical exact univ.filter (fun v => G.dist r v ≤ k)

lemma mem_layer [Fintype V] {r v : V} {k : ℕ} : v ∈ layer G r k ↔ G.dist r v = k := by
  classical simp [layer]

lemma mem_ball [Fintype V] {r v : V} {k : ℕ} : v ∈ ball G r k ↔ G.dist r v ≤ k := by
  classical simp [ball]

lemma dist_adj_le (hconn : G.Connected) (r : V) {u v : V} (hadj : G.Adj u v) :
    G.dist r v ≤ G.dist r u + 1 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist r u
  have hle := G.dist_le (p.concat hadj)
  simp only [Walk.length_concat, hp] at hle
  exact hle

lemma dist_eq_zero_iff_eq (hconn : G.Connected) {r v : V} :
    G.dist r v = 0 ↔ r = v :=
  (hconn r v).dist_eq_zero_iff

lemma dist_eq_one_iff_adj (hconn : G.Connected) {r v : V} :
    G.dist r v = 1 ↔ G.Adj r v := by
  have h := (hconn r v).coe_dist_eq_edist
  rw [← G.edist_eq_one_iff_adj, ← h]
  exact_mod_cast Iff.rfl

lemma shortest_walk_isPath {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    p.IsPath := by
  classical
  have hle : p.length ≤ p.bypass.length := by
    rw [hp]
    exact G.dist_le p.bypass
  have heq : p.bypass = p := p.length_le_bypass_length_iff.mp hle
  rw [← heq]
  exact p.bypass_isPath

lemma getVert_concat_length {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).getVert p.length = v := by
  induction p with
  | nil => rfl
  | cons _ q ih => exact ih h

lemma exists_parent_of_dist_succ (hconn : G.Connected) {r v : V} {k : ℕ}
    (hd : G.dist r v = k + 1) :
    ∃ p : V, G.dist r p = k ∧ G.Adj p v := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist r v
  have hlen : w.length = k + 1 := hw.trans hd
  refine ⟨w.getVert k, ?_, ?_⟩
  · have hle1 : G.dist r (w.getVert k) ≤ k := by
      have htake := G.dist_le (w.take k)
      have htl : (w.take k).length = k := by
        rw [Walk.take_length]; omega
      rwa [htl] at htake
    have hadj : G.Adj (w.getVert k) v := by
      have hstep := w.adj_getVert_succ (i := k) (by omega)
      have hend : w.getVert (k + 1) = v := by
        rw [← hlen]; exact w.getVert_length
      rwa [hend] at hstep
    have hle2 : k + 1 ≤ G.dist r (w.getVert k) + 1 := by
      rw [← hd]; exact dist_adj_le hconn r hadj
    omega
  · have hstep := w.adj_getVert_succ (i := k) (by omega)
    have hend : w.getVert (k + 1) = v := by
      rw [← hlen]; exact w.getVert_length
    rwa [hend] at hstep

/-- In a graph with `egirth ≥ 8`, every vertex at distance `k + 1 ≤ 3` from `r`
has a unique parent in layer `k`. -/
lemma unique_parent_le_three (hconn : G.Connected) (hg : (8 : ℕ∞) ≤ G.egirth)
    {r v p₁ p₂ : V} {k : ℕ} (hk : k ≤ 2)
    (hv : G.dist r v = k + 1)
    (hp₁ : G.dist r p₁ = k) (ha₁ : G.Adj p₁ v)
    (hp₂ : G.dist r p₂ = k) (ha₂ : G.Adj p₂ v) : p₁ = p₂ := by
  obtain ⟨w₁, hw₁⟩ := hconn.exists_walk_length_eq_dist r p₁
  obtain ⟨w₂, hw₂⟩ := hconn.exists_walk_length_eq_dist r p₂
  have hpath₁ : (w₁.concat ha₁).IsPath :=
    shortest_walk_isPath _ (by simp [hw₁, hp₁, hv])
  have hpath₂ : (w₂.concat ha₂).IsPath :=
    shortest_walk_isPath _ (by simp [hw₂, hp₂, hv])
  have heq := path_unique_of_len_sum_le_seven hg hpath₁ hpath₂ (by simp [hw₁, hw₂, hp₁, hp₂]; omega)
  have hv₁ : (w₁.concat ha₁).getVert k = p₁ := by
    have hklen : k = w₁.length := by omega
    rw [hklen]; exact getVert_concat_length w₁ ha₁
  have hv₂ : (w₂.concat ha₂).getVert k = p₂ := by
    have hklen : k = w₂.length := by omega
    rw [hklen]; exact getVert_concat_length w₂ ha₂
  rw [← hv₁, ← hv₂, heq]

/-- In a graph with `egirth ≥ 8`, there is no edge within layer `k` for `k ≤ 3`. -/
lemma no_edge_in_layer_le_three (hconn : G.Connected) (hg : (8 : ℕ∞) ≤ G.egirth)
    {r u v : V} {k : ℕ} (hk : k ≤ 3)
    (hu : G.dist r u = k) (hv : G.dist r v = k) : ¬ G.Adj u v := by
  intro huv
  obtain ⟨w₁, hw₁⟩ := hconn.exists_walk_length_eq_dist r u
  obtain ⟨w₂, hw₂⟩ := hconn.exists_walk_length_eq_dist r v
  have hp₁ : w₁.IsPath := shortest_walk_isPath w₁ hw₁
  have hp₂ : w₂.IsPath := shortest_walk_isPath w₂ hw₂
  have hv_not_mem : v ∉ w₁.support := by
    classical
    intro hmem
    have hdist_le : G.dist r v ≤ (w₁.takeUntil v hmem).length := G.dist_le (w₁.takeUntil v hmem)
    have hdrop : (w₁.dropUntil v hmem).length = 0 := by
      have hspec := congrArg Walk.length (Walk.take_spec w₁ hmem)
      rw [Walk.length_append] at hspec
      omega
    have hvu : v = u := Walk.eq_of_length_eq_zero hdrop
    exact G.ne_of_adj huv hvu.symm
  have hp₁' : (w₁.concat huv).IsPath := by
    rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
    exact ⟨hp₁.support_nodup, List.nodup_singleton v, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst b; exact fun hab => hv_not_mem (hab ▸ ha)⟩
  have hne : w₁.concat huv ≠ w₂ := by
    intro heq
    have := congrArg Walk.length heq
    simp [hw₁, hw₂, hu, hv] at this
  exact hne (path_unique_of_len_sum_le_seven hg hp₁' hp₂ (by simp [hw₁, hw₂, hu, hv]; omega))

/-- Every vertex at distance `k ∈ {1, 2, 3}` from `r` has a child in layer `k + 1`
when `δ(G) ≥ 2` and `egirth ≥ 8`. -/
lemma exists_child_of_dist_le_three [Fintype V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth)
    {r v : V} {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hv : G.dist r v = k) :
    ∃ c : V, G.dist r c = k + 1 ∧ G.Adj v c := by
  obtain ⟨p, hpdist, hpadj⟩ :=
    exists_parent_of_dist_succ hconn (r := r) (v := v) (k := k - 1) (by omega)
  have hdv : 2 ≤ G.degree v := hdeg.trans (G.minDegree_le_degree v)
  have hpmem : p ∈ G.neighborFinset v := (G.mem_neighborFinset v p).mpr hpadj.symm
  obtain ⟨c, hcmem, hcne⟩ : ∃ c ∈ G.neighborFinset v, c ≠ p := by
    by_contra hno
    push Not at hno
    have hsub : G.neighborFinset v ⊆ {p} := fun x hx => mem_singleton.mpr (hno x hx)
    have hle := card_le_card hsub
    simp at hle
    omega
  have hvc : G.Adj v c := (G.mem_neighborFinset v c).mp hcmem
  have hdc_le : G.dist r c ≤ k + 1 := by
    have := dist_adj_le hconn r hvc; omega
  have hdc_ge : k ≤ G.dist r c + 1 := by
    have := dist_adj_le hconn r hvc.symm; omega
  have hdc_ne_pred : G.dist r c ≠ k - 1 := by
    intro heq
    have hcp := unique_parent_le_three hconn hg (k := k - 1) (by omega) (by omega)
      heq hvc.symm hpdist hpadj
    exact hcne hcp
  have hdc_ne_same : G.dist r c ≠ k := fun heq =>
    no_edge_in_layer_le_three hconn hg hk3 hv heq hvc
  exact ⟨c, by omega, hvc⟩

/-- **Lemma 3.1 of Büyükçolak & Kuenzel (arXiv:2612.08962v1):**
If `G` is connected, well-ve-covered, `δ(G) ≥ 2`, and `egirth G ≥ 8`, then for any
root `r`, no independent set `P ⊆ L_4(r)` dominates `L_3(r)`. -/
lemma lemma_3_1 [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth)
    (r : V) (P : Finset V)
    (hPsub : P ⊆ layer G r 4) (hPind : IsIndepFinset G P)
    (hPdom : ∀ x ∈ layer G r 3, ∃ p ∈ P, G.Adj p x) : False := by
  classical
  -- Step 1: Extend P to a maximal independent set A of G - B_3(r).
  let outB3 : Finset V := univ \ ball G r 3
  have hPout : P ⊆ outB3 := by
    intro p hp
    have h4 : G.dist r p = 4 := mem_layer.mp (hPsub hp)
    exact mem_sdiff.mpr ⟨mem_univ p, by rw [mem_ball]; omega⟩
  obtain ⟨A, hPA, hAout, hAind, hAmax⟩ := exists_maximal_indep_superset hPout hPind
  have hAdist : ∀ a ∈ A, 4 ≤ G.dist r a := by
    intro a ha
    have hnot : ¬ G.dist r a ≤ 3 := by
      have := (mem_sdiff.mp (hAout ha)).2
      rwa [mem_ball] at this
    omega
  -- Step 2: {r} ∪ A is ve-dominating.
  have hrA_ve : IsVeDominating G (insert r A) := by
    rw [isVeDominating_iff_compl_indep]
    intro u w hadj
    by_cases hu : G.dist r u ≤ 1
    · left; refine ⟨r, mem_insert_self r A, ?_⟩
      by_cases hu0 : G.dist r u = 0
      · exact Or.inl ((dist_eq_zero_iff_eq hconn).mp hu0)
      · exact Or.inr ((dist_eq_one_iff_adj hconn).mp (by omega))
    · by_cases hw : G.dist r w ≤ 1
      · right; refine ⟨r, mem_insert_self r A, ?_⟩
        by_cases hw0 : G.dist r w = 0
        · exact Or.inl ((dist_eq_zero_iff_eq hconn).mp hw0)
        · exact Or.inr ((dist_eq_one_iff_adj hconn).mp (by omega))
      · by_cases hu4 : 4 ≤ G.dist r u
        · left
          by_cases huA : u ∈ A
          · exact ⟨u, mem_insert_of_mem huA, Or.inl rfl⟩
          · obtain ⟨a, haA, haadj⟩ := hAmax u (mem_sdiff.mpr ⟨mem_univ u, by rw [mem_ball]; omega⟩) huA
            exact ⟨a, mem_insert_of_mem haA, Or.inr haadj⟩
        · by_cases hw4 : 4 ≤ G.dist r w
          · right
            by_cases hwA : w ∈ A
            · exact ⟨w, mem_insert_of_mem hwA, Or.inl rfl⟩
            · obtain ⟨a, haA, haadj⟩ := hAmax w (mem_sdiff.mpr ⟨mem_univ w, by rw [mem_ball]; omega⟩) hwA
              exact ⟨a, mem_insert_of_mem haA, Or.inr haadj⟩
          · have hu23 : G.dist r u = 2 ∨ G.dist r u = 3 := by omega
            have hw23 : G.dist r w = 2 ∨ G.dist r w = 3 := by omega
            rcases hu23 with hu2 | hu3
            · rcases hw23 with hw2 | hw3
              · exact absurd hadj (no_edge_in_layer_le_three hconn hg (by omega) hu2 hw2)
              · right
                obtain ⟨p, hpP, hpw⟩ := hPdom w (mem_layer.mpr hw3)
                exact ⟨p, mem_insert_of_mem (hPA hpP), Or.inr hpw⟩
            · left
              obtain ⟨p, hpP, hpu⟩ := hPdom u (mem_layer.mpr hu3)
              exact ⟨p, mem_insert_of_mem (hPA hpP), Or.inr hpu⟩
  -- Step 3: Pick A' ⊆ A inclusion-minimal such that {r} ∪ A' is ve-dominating.
  have hexA' : ∃ A' ⊆ A, IsVeDominating G (insert r A') ∧
      ∀ A'' ⊂ A', ¬ IsVeDominating G (insert r A'') := by
    let good := A.powerset.filter (fun B => IsVeDominating G (insert r B))
    have hne : good.Nonempty := ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hrA_ve⟩⟩
    obtain ⟨A', hA'mem, hA'min⟩ := good.exists_min_image card hne
    have hA'sub : A' ⊆ A := mem_powerset.mp (mem_filter.mp hA'mem).1
    have hA've : IsVeDominating G (insert r A') := (mem_filter.mp hA'mem).2
    refine ⟨A', hA'sub, hA've, fun A'' hss hve'' => ?_⟩
    have hle := hA'min A'' (mem_filter.mpr ⟨mem_powerset.mpr (hss.subset.trans hA'sub), hve''⟩)
    have hlt := card_lt_card hss
    omega
  obtain ⟨A', hA'sub, hA've, hA'min⟩ := hexA'
  have hA'dist : ∀ a ∈ A', 4 ≤ G.dist r a := fun a ha => hAdist a (hA'sub ha)
  have hA'ind : IsIndepFinset G A' := isIndepFinset_subset hA'sub hAind
  have hrA'_ind : IsIndepFinset G (insert r A') := by
    intro u hu w hw hadj
    rcases mem_insert.mp hu with rfl | huA <;> rcases mem_insert.mp hw with rfl | hwA
    · exact G.ne_of_adj hadj rfl
    · have := hA'dist w hwA; have := (dist_eq_one_iff_adj hconn).mpr hadj; omega
    · have := hA'dist u huA; have := (dist_eq_one_iff_adj hconn).mpr hadj.symm; omega
    · exact hA'ind u huA w hwA hadj
  -- Step 4: Set T = N(r) ∪ A'. Show T is minimal independent ve-dominating.
  let Nr : Finset V := G.neighborFinset r
  let T : Finset V := Nr ∪ A'
  have hdisj : Disjoint Nr A' := by
    rw [Finset.disjoint_left]
    intro x hxNr hxA'
    have h1 : G.dist r x = 1 := (dist_eq_one_iff_adj hconn).mpr ((G.mem_neighborFinset r x).mp hxNr)
    have h4 : 4 ≤ G.dist r x := hA'dist x hxA'
    omega
  have hTind : IsIndepFinset G T := by
    intro u hu w hw hadj
    rcases mem_union.mp hu with hu1 | hu2 <;> rcases mem_union.mp hw with hw1 | hw2
    · exact no_cycle_3 hg ((G.mem_neighborFinset r u).mp hu1) hadj
        ((G.mem_neighborFinset r w).mp hw1).symm
    · have h1 : G.dist r u = 1 := (dist_eq_one_iff_adj hconn).mpr ((G.mem_neighborFinset r u).mp hu1)
      have h4 : 4 ≤ G.dist r w := hA'dist w hw2
      have := dist_adj_le hconn r hadj; omega
    · have h1 : G.dist r w = 1 := (dist_eq_one_iff_adj hconn).mpr ((G.mem_neighborFinset r w).mp hw1)
      have h4 : 4 ≤ G.dist r u := hA'dist u hu2
      have := dist_adj_le hconn r hadj.symm; omega
    · exact hA'ind u hu2 w hw2 hadj
  have hTve : IsVeDominating G T := by
    intro u w hadj
    obtain ⟨v, hv, hve⟩ := hA've u w hadj
    rcases mem_insert.mp hv with hvr | hvA'
    · subst v
      rw [veDominatesEdge_iff_dom] at hve
      rcases hve with (hru_eq | hru) | (hrw_eq | hrw)
      · subst u
        exact ⟨w, mem_union_left _ ((G.mem_neighborFinset r w).mpr hadj), Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨u, mem_union_left _ ((G.mem_neighborFinset r u).mpr hru), Or.inl rfl⟩
      · subst w
        exact ⟨u, mem_union_left _ ((G.mem_neighborFinset r u).mpr hadj.symm), Or.inl rfl⟩
      · exact ⟨w, mem_union_left _ ((G.mem_neighborFinset r w).mpr hrw), Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨v, mem_union_right _ hvA', hve⟩
  have hTmin : IsMinIndepVeDominating G T := by
    rw [isMinIndepVeDominating_iff_privateEdge hTind hTve]
    intro d hdT
    rcases mem_union.mp hdT with hdNr | hdA'
    · have hd1 : G.dist r d = 1 := (dist_eq_one_iff_adj hconn).mpr ((G.mem_neighborFinset r d).mp hdNr)
      obtain ⟨z, hz2, hdz⟩ := exists_child_of_dist_le_three hconn hdeg hg (by omega) (by omega) hd1
      refine ⟨d, z, hdz, hdT, Or.inl rfl, fun d' hd'T hve' => ?_⟩
      rcases mem_union.mp hd'T with hd'Nr | hd'A'
      · have hd'1 : G.dist r d' = 1 := (dist_eq_one_iff_adj hconn).mpr ((G.mem_neighborFinset r d').mp hd'Nr)
        rw [veDominatesEdge_iff_dom] at hve'
        rcases hve' with (rfl | hdd') | (rfl | hd'z)
        · rfl
        · exact absurd hdd' (no_edge_in_layer_le_three hconn hg (by omega) hd'1 hd1)
        · omega
        · exact unique_parent_le_three hconn hg (k := 1) (by omega) hz2 hd'1 hd'z hd1 hdz
      · have hd'4 : 4 ≤ G.dist r d' := hA'dist d' hd'A'
        rw [veDominatesEdge_iff_dom] at hve'
        rcases hve' with (rfl | hdd') | (rfl | hd'z)
        · omega
        · have := dist_adj_le hconn r hdd'.symm; omega
        · omega
        · have := dist_adj_le hconn r hd'z.symm; omega
    · have hnot : ¬ IsVeDominating G (insert r (A'.erase d)) :=
        hA'min (A'.erase d) (erase_ssubset hdA')
      unfold IsVeDominating at hnot
      push Not at hnot
      obtain ⟨t, x, htx, hno⟩ := hnot
      obtain ⟨v, hv, hvev⟩ := hA've t x htx
      have hvd : v = d := by
        by_contra hne
        rcases mem_insert.mp hv with hvr | hvA'
        · subst v; exact hno r (mem_insert_self _ _) hvev
        · exact hno v (mem_insert_of_mem (mem_erase.mpr ⟨hne, hvA'⟩)) hvev
      subst v
      by_cases hpriv : ∀ a ∈ Nr, ¬ VeDominatesEdge G a t x
      · refine ⟨t, x, htx, hdT, hvev, fun d' hd'T hve' => ?_⟩
        rcases mem_union.mp hd'T with hd'Nr | hd'A'
        · exact absurd hve' (hpriv d' hd'Nr)
        · by_contra hne
          exact hno d' (mem_insert_of_mem (mem_erase.mpr ⟨hne, hd'A'⟩)) hve'
      · push Not at hpriv
        obtain ⟨a, haNr, ha_ve⟩ := hpriv
        have ha1 : G.dist r a = 1 := (dist_eq_one_iff_adj hconn).mpr ((G.mem_neighborFinset r a).mp haNr)
        have hr_not : ¬ VeDominatesEdge G r t x := hno r (mem_insert_self _ _)
        rw [veDominatesEdge_iff_dom] at hr_not ha_ve hvev
        push Not at hr_not
        have ht_ge2 : 2 ≤ G.dist r t := by
          by_contra hlt
          have h01 : G.dist r t = 0 ∨ G.dist r t = 1 := by omega
          rcases h01 with h0 | h1
          · exact hr_not.1 (Or.inl ((dist_eq_zero_iff_eq hconn).mp h0))
          · exact hr_not.1 (Or.inr ((dist_eq_one_iff_adj hconn).mp h1))
        have hx_ge2 : 2 ≤ G.dist r x := by
          by_contra hlt
          have h01 : G.dist r x = 0 ∨ G.dist r x = 1 := by omega
          rcases h01 with h0 | h1
          · exact hr_not.2 (Or.inl ((dist_eq_zero_iff_eq hconn).mp h0))
          · exact hr_not.2 (Or.inr ((dist_eq_one_iff_adj hconn).mp h1))
        have hd4 : 4 ≤ G.dist r d := hA'dist d hdA'
        have repair : ∀ u y : V, G.Adj u y → 2 ≤ G.dist r u → 2 ≤ G.dist r y →
            DominatesVertex G a u → (DominatesVertex G d u ∨ DominatesVertex G d y) →
            (∀ q ∈ A', q ≠ d → ¬ VeDominatesEdge G q u y) →
            ∃ u' w' : V, IsPrivateEdge G T d u' w' := by
          intro u y huy hu2 hy2 hau hduy huniq
          have hu_eq2 : G.dist r u = 2 := by
            rcases hau with rfl | hau'
            · omega
            · have := dist_adj_le hconn r hau'; omega
          have hy_eq3 : G.dist r y = 3 := by
            have hy_le3 : G.dist r y ≤ 3 := by have := dist_adj_le hconn r huy; omega
            have hy_ne2 : G.dist r y ≠ 2 := fun h =>
              no_edge_in_layer_le_three hconn hg (by omega) hu_eq2 h huy
            omega
          have hdy : G.Adj d y := by
            rcases hduy with (rfl | hdu) | (rfl | hdy)
            · omega
            · have := dist_adj_le hconn r hdu.symm; omega
            · omega
            · exact hdy
          refine ⟨d, y, hdy, hdT, Or.inl rfl, fun d' hd'T hve' => ?_⟩
          rcases mem_union.mp hd'T with hd'Nr | hd'A'
          · have hd'1 : G.dist r d' = 1 :=
              (dist_eq_one_iff_adj hconn).mpr ((G.mem_neighborFinset r d').mp hd'Nr)
            rw [veDominatesEdge_iff_dom] at hve'
            rcases hve' with (rfl | h1) | (rfl | h2)
            · omega
            · have := dist_adj_le hconn r h1; omega
            · omega
            · have := dist_adj_le hconn r h2; omega
          · by_contra hne
            rw [veDominatesEdge_iff_dom] at hve'
            rcases hve' with (rfl | h1) | (rfl | h2)
            · exact hne rfl
            · exact hA'ind d' hd'A' d hdA' h1
            · have := hA'dist d' hd'A'; omega
            · exact huniq d' hd'A' hne (veDominatesEdge_iff_dom.mpr (Or.inr (Or.inr h2)))
        rcases ha_ve with hat | hax
        · exact repair t x htx ht_ge2 hx_ge2 hat hvev (fun q hq hne hveq =>
            hno q (mem_insert_of_mem (mem_erase.mpr ⟨hne, hq⟩)) hveq)
        · exact repair x t htx.symm hx_ge2 ht_ge2 hax hvev.symm (fun q hq hne hveq =>
            hno q (mem_insert_of_mem (mem_erase.mpr ⟨hne, hq⟩))
              (veDominatesEdge_iff_dom.mpr (veDominatesEdge_iff_dom.mp hveq).symm))
  -- Step 5: Compare cardinalities of minimal subset of {r} ∪ A' vs T = N(r) ∪ A'.
  have hle : T.card ≤ (insert r A').card :=
    wellVeCovered_card_le hwvc hTmin hrA'_ind hA've
  have hTcard : T.card = Nr.card + A'.card := card_union_of_disjoint hdisj
  have hNrcard : 2 ≤ Nr.card := by
    have := hdeg.trans (G.minDegree_le_degree r)
    rwa [← G.card_neighborFinset_eq_degree] at this
  have hrcard : (insert r A').card ≤ A'.card + 1 := card_insert_le r A'
  omega

end DistanceLayers

/-! ### Section 3: Efficient Dominating Sets (Prop. 3.4, Lemmas 3.5, 3.7, 3.8) -/

section EfficientDomination

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The closed neighborhood `N[D]` as a `Finset V`. -/
noncomputable def closedNbhdSet (G : SimpleGraph V) (D : Finset V) : Finset V := by
  classical exact univ.filter (fun u => SetDominatesVertex G D u)

/-- The set `Z(D) = V \ N[D]` of vertices not dominated by `D`. -/
noncomputable def undomSet (G : SimpleGraph V) (D : Finset V) : Finset V := by
  classical exact univ.filter (fun u => ¬ SetDominatesVertex G D u)

/-- Private neighbors `E_v(D) = {p ∉ D : N(p) ∩ D = {v}}` of `v ∈ D`. -/
noncomputable def privNb (G : SimpleGraph V) (D : Finset V) (v : V) : Finset V := by
  classical exact univ.filter (fun p => p ∉ D ∧ G.Adj v p ∧ ∀ d ∈ D, G.Adj d p → d = v)

/-- Active private neighbors `A_v(D) = {p ∈ E_v(D) : N(p) ∩ Z(D) ≠ ∅}`. -/
noncomputable def activePrivNb (G : SimpleGraph V) (D : Finset V) (v : V) : Finset V := by
  classical exact (privNb G D v).filter (fun p => ∃ z ∈ undomSet G D, G.Adj p z)

/-- The family `𝒟` of minimal independent ve-dominating sets maximizing `|N[D]|`. -/
def InMaxDomFamily (G : SimpleGraph V) (D : Finset V) : Prop :=
  IsMinIndepVeDominating G D ∧
    ∀ D' : Finset V, IsMinIndepVeDominating G D' →
      (closedNbhdSet G D').card ≤ (closedNbhdSet G D).card

omit [DecidableEq V] in
lemma mem_closedNbhdSet {D : Finset V} {u : V} :
    u ∈ closedNbhdSet G D ↔ SetDominatesVertex G D u := by
  classical simp [closedNbhdSet]

omit [DecidableEq V] in
lemma mem_undomSet {D : Finset V} {u : V} :
    u ∈ undomSet G D ↔ ¬ SetDominatesVertex G D u := by
  classical simp [undomSet]

lemma mem_privNb {D : Finset V} {v p : V} :
    p ∈ privNb G D v ↔ p ∉ D ∧ G.Adj v p ∧ ∀ d ∈ D, G.Adj d p → d = v := by
  classical simp [privNb]

lemma mem_activePrivNb {D : Finset V} {v p : V} :
    p ∈ activePrivNb G D v ↔ p ∈ privNb G D v ∧ ∃ z ∈ undomSet G D, G.Adj p z := by
  classical simp [activePrivNb]

omit [DecidableEq V] in
lemma undomSet_indep {D : Finset V} (hve : IsVeDominating G D) :
    IsIndepFinset G (undomSet G D) := by
  intro u hu w hw hadj
  rw [isVeDominating_iff_compl_indep] at hve
  rcases hve u w hadj with h1 | h2
  · exact (mem_undomSet.mp hu) h1
  · exact (mem_undomSet.mp hw) h2

lemma privNb_indep (hg : (8 : ℕ∞) ≤ G.egirth) {D : Finset V} {v : V} :
    IsIndepFinset G (privNb G D v) := fun _ hp _ hq hadj =>
  no_cycle_3 hg (mem_privNb.mp hp).2.1 hadj (mem_privNb.mp hq).2.1.symm

lemma privNb_nonempty {D : Finset V} (hmin : IsMinIndepVeDominating G D)
    {v : V} (hv : v ∈ D) : (privNb G D v).Nonempty := by
  obtain ⟨u, w, hadj, _, hvev, huniq⟩ :=
    (isMinIndepVeDominating_iff_privateEdge hmin.1 hmin.2.1).mp hmin v hv
  have hpriv_of_adj : ∀ x : V, G.Adj v x → (∀ d' ∈ D, DominatesVertex G d' x → d' = v) →
      x ∈ privNb G D v := by
    intro x hvx hux
    refine mem_privNb.mpr ⟨fun hxD => hmin.1 v hv x hxD hvx, hvx, fun d hd hdx =>
      hux d hd (Or.inr hdx)⟩
  rw [veDominatesEdge_iff_dom] at hvev
  rcases hvev with (rfl | hvu) | (rfl | hvw)
  · exact ⟨w, hpriv_of_adj w hadj (fun d' hd' hdom =>
      huniq d' hd' (veDominatesEdge_iff_dom.mpr (Or.inr hdom)))⟩
  · exact ⟨u, hpriv_of_adj u hvu (fun d' hd' hdom =>
      huniq d' hd' (veDominatesEdge_iff_dom.mpr (Or.inl hdom)))⟩
  · exact ⟨u, hpriv_of_adj u hadj.symm (fun d' hd' hdom =>
      huniq d' hd' (veDominatesEdge_iff_dom.mpr (Or.inl hdom)))⟩
  · exact ⟨w, hpriv_of_adj w hvw (fun d' hd' hdom =>
      huniq d' hd' (veDominatesEdge_iff_dom.mpr (Or.inr hdom)))⟩

lemma exists_inMaxDomFamily (G : SimpleGraph V) : ∃ D : Finset V, InMaxDomFamily G D := by
  classical
  let fam := univ.filter (fun D : Finset V => IsMinIndepVeDominating G D)
  obtain ⟨D₀, hD₀⟩ := exists_minIndepVeDom G
  have hne : fam.Nonempty := ⟨D₀, mem_filter.mpr ⟨mem_univ _, hD₀⟩⟩
  obtain ⟨D, hDmem, hDmax⟩ := fam.exists_max_image (fun D => (closedNbhdSet G D).card) hne
  exact ⟨D, (mem_filter.mp hDmem).2, fun D' hD' =>
    hDmax D' (mem_filter.mpr ⟨mem_univ _, hD'⟩)⟩

/-- Step 1 of Proposition 3.4: singleton private-neighbor swap preserves `𝒟` and `N[D]`,
and excludes edges from `p` to `Z(D)`. -/
lemma prop34_step1 (hwvc : IsWellVeCovered G)
    {D : Finset V} (hD : InMaxDomFamily G D) {v p : V}
    (hv : v ∈ D) (hEv : privNb G D v = {p}) :
    let D' := insert p (D.erase v)
    InMaxDomFamily G D' ∧ closedNbhdSet G D' = closedNbhdSet G D ∧
      ∀ z ∈ undomSet G D, ¬ G.Adj p z := by
  intro D'
  have hp_mem : p ∈ privNb G D v := by rw [hEv]; exact mem_singleton_self p
  obtain ⟨hpnD, hvp, hpuniq⟩ := mem_privNb.mp hp_mem
  have hD'ind : IsIndepFinset G D' := by
    intro u hu w hw hadj
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hw with rfl | hw'
    · exact G.ne_of_adj hadj rfl
    · have := hpuniq w (mem_of_mem_erase hw') hadj.symm
      exact (mem_erase.mp hw').1 this
    · have := hpuniq u (mem_of_mem_erase hu') hadj
      exact (mem_erase.mp hu').1 this
    · exact hD.1.1 u (mem_of_mem_erase hu') w (mem_of_mem_erase hw') hadj
  have hsub_dom : closedNbhdSet G D ⊆ closedNbhdSet G D' := by
    intro x hx
    rw [mem_closedNbhdSet] at hx ⊢
    obtain ⟨d, hdD, hdom⟩ := hx
    by_cases hdv : d = v
    · subst d
      rcases hdom with rfl | hvx
      · exact ⟨p, mem_insert_self _ _, Or.inr hvp.symm⟩
      · by_cases hxp : x = p
        · subst x; exact ⟨p, mem_insert_self _ _, Or.inl rfl⟩
        · by_cases hxD : x ∈ D
          · exact absurd hvx (hD.1.1 v hv x hxD)
          · have hxnEv : x ∉ privNb G D v := by rw [hEv, mem_singleton]; exact hxp
            rw [mem_privNb] at hxnEv
            push Not at hxnEv
            obtain ⟨d', hd'D, hd'x, hd'ne⟩ := hxnEv hxD hvx
            exact ⟨d', mem_insert_of_mem (mem_erase.mpr ⟨hd'ne, hd'D⟩), Or.inr hd'x⟩
    · exact ⟨d, mem_insert_of_mem (mem_erase.mpr ⟨hdv, hdD⟩), hdom⟩
  have hD've : IsVeDominating G D' := by
    rw [isVeDominating_iff_compl_indep]
    intro u w hadj
    rcases isVeDominating_iff_compl_indep.mp hD.1.2.1 u w hadj with h1 | h2
    · exact Or.inl (mem_closedNbhdSet.mp (hsub_dom (mem_closedNbhdSet.mpr h1)))
    · exact Or.inr (mem_closedNbhdSet.mp (hsub_dom (mem_closedNbhdSet.mpr h2)))
  have hD'card : D'.card = D.card := by
    have hpnEr : p ∉ D.erase v := fun h => hpnD (mem_of_mem_erase h)
    rw [card_insert_of_notMem hpnEr, card_erase_of_mem hv]
    have hpos : 0 < D.card := card_pos.mpr ⟨v, hv⟩
    omega
  have hD'min : IsMinIndepVeDominating G D' :=
    wellVeCovered_min_of_card_eq hwvc hD.1 hD'ind hD've hD'card
  have hle : (closedNbhdSet G D').card ≤ (closedNbhdSet G D).card := hD.2 D' hD'min
  have heq : closedNbhdSet G D' = closedNbhdSet G D :=
    (eq_of_subset_of_card_le hsub_dom hle).symm
  have hD'fam : InMaxDomFamily G D' := ⟨hD'min, fun E hE => by rw [heq]; exact hD.2 E hE⟩
  refine ⟨hD'fam, heq, fun z hz hpz => ?_⟩
  have hzD' : z ∈ closedNbhdSet G D' :=
    mem_closedNbhdSet.mpr ⟨p, mem_insert_self _ _, Or.inr hpz⟩
  rw [heq, mem_closedNbhdSet] at hzD'
  exact (mem_undomSet.mp hz) hzD'

/-- Helper: when swapping `d ↦ t` via Step 1 where `q ∈ E_v(D)` is adjacent to `t`,
we get `E_v(D') = E_v(D).erase q`. -/
lemma prop34_privNb_after_swap (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hDmin : IsMinIndepVeDominating G D)
    {v d t q : V} (hv : v ∈ D) (hd : d ∈ D) (hdv : d ≠ v)
    (hEd : privNb G D d = {t}) (hq : q ∈ privNb G D v) (hqt : G.Adj q t) :
    privNb G (insert t (D.erase d)) v = (privNb G D v).erase q := by
  have ht_mem : t ∈ privNb G D d := by rw [hEd]; exact mem_singleton_self t
  obtain ⟨htnD, hdt, htuniq⟩ := mem_privNb.mp ht_mem
  obtain ⟨hqnD, hvq, hquniq⟩ := mem_privNb.mp hq
  ext x
  simp only [mem_privNb, mem_erase, mem_insert]
  constructor
  · rintro ⟨hxnD', hvx, hxuniq⟩
    have hxq : x ≠ q := by
      rintro rfl
      have htv : t = v := hxuniq t (Or.inl rfl) hqt.symm
      exact htnD (htv ▸ hv)
    refine ⟨hxq, ?_, hvx, ?_⟩
    · intro hxD
      exact hDmin.1 v hv x hxD hvx
    · intro d' hd'D hd'x
      by_cases hd'd : d' = d
      · subst d'
        -- 5-cycle v - x - d - t - q - v
        have hvt : v ≠ t := fun h => htnD (h ▸ hv)
        have hxt : x ≠ t := fun h => hxnD' (Or.inl h)
        have hqd : q ≠ d := fun h => hqnD (h ▸ hd)
        exfalso
        exact no_cycle_5 hg hvx hd'x.symm hdt hqt.symm hvq.symm
          hdv.symm hvt hxt hxq hqd.symm
      · exact hxuniq d' (Or.inr ⟨hd'd, hd'D⟩) hd'x
  · rintro ⟨hxq, hxnD, hvx, hxuniq⟩
    refine ⟨?_, hvx, ?_⟩
    · rintro (rfl | ⟨_, hxD⟩)
      · exact hdv.symm (htuniq v hv hvx)
      · exact hxnD hxD
    · rintro d' (rfl | ⟨_, hd'D⟩) hd'x
      · exfalso
        exact no_cycle_4 hg hvq hqt hd'x hvx.symm
          (fun h => htnD (h ▸ hv)) hxq.symm
      · exact hxuniq d' hd'D hd'x

/-- Step 2a of Proposition 3.4: `|A_v(D)| ≠ 1` for all `D ∈ 𝒟` and `v ∈ D`. -/
lemma prop34_step2a (hwvc : IsWellVeCovered G) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hD : InMaxDomFamily G D) {v : V} (hv : v ∈ D) :
    (activePrivNb G D v).card ≠ 1 := by
  classical
  intro hcard1
  -- Choose (D, v) with D ∈ 𝒟, v ∈ D, |A_v(D)| = 1 minimizing |E_v(D)|.
  let pairs : Finset (Finset V × V) :=
    (univ ×ˢ univ).filter (fun dv =>
      InMaxDomFamily G dv.1 ∧ dv.2 ∈ dv.1 ∧ (activePrivNb G dv.1 dv.2).card = 1)
  have hne : pairs.Nonempty := ⟨(D, v), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hD, hv, hcard1⟩⟩
  obtain ⟨⟨D₀, v₀⟩, hmem₀, hmin₀⟩ := pairs.exists_min_image (fun dv => (privNb G dv.1 dv.2).card) hne
  obtain ⟨_, hD₀, hv₀, hAcard⟩ := mem_filter.mp hmem₀
  dsimp only at hD₀ hv₀ hAcard hmin₀
  obtain ⟨p, hAp⟩ := card_eq_one.mp hAcard
  have hpA : p ∈ activePrivNb G D₀ v₀ := by rw [hAp]; exact mem_singleton_self p
  obtain ⟨hpE, z, hzZ, hpz⟩ := mem_activePrivNb.mp hpA
  obtain ⟨hpnD, hv₀p, hpuniq⟩ := mem_privNb.mp hpE
  -- By Step 1, |E_{v₀}(D₀)| ≥ 2, so there exists q ∈ E_{v₀}(D₀) \ {p}.
  have hEcard_ge2 : 2 ≤ (privNb G D₀ v₀).card := by
    by_contra hlt
    have hpos : 1 ≤ (privNb G D₀ v₀).card := card_pos.mpr ⟨p, hpE⟩
    have h1 : (privNb G D₀ v₀).card = 1 := by omega
    obtain ⟨p', hp'⟩ := card_eq_one.mp h1
    have hpp' : p = p' := mem_singleton.mp (hp' ▸ hpE)
    subst p'
    have ⟨_, _, hno⟩ := prop34_step1 hwvc hD₀ hv₀ hp'
    exact hno z hzZ hpz
  obtain ⟨q, hqE, hqp⟩ : ∃ q ∈ privNb G D₀ v₀, q ≠ p := by
    by_contra hno; push Not at hno
    have hsub : privNb G D₀ v₀ ⊆ {p} := fun x hx => mem_singleton.mpr (hno x hx)
    have := card_le_card hsub; simp only [card_singleton] at this; omega
  obtain ⟨hqnD, hv₀q, hquniq⟩ := mem_privNb.mp hqE
  have hqnA : q ∉ activePrivNb G D₀ v₀ := by rw [hAp, mem_singleton]; exact hqp
  have hqnoZ : ∀ z' ∈ undomSet G D₀, ¬ G.Adj q z' := fun z' hz' hqz' =>
    hqnA (mem_activePrivNb.mpr ⟨hqE, z', hz', hqz'⟩)
  -- Claim: no d ∈ D₀ \ {v₀} with E_d = {t} has q ~ t.
  have hq_no_sing : ∀ d ∈ D₀.erase v₀, ∀ t : V, privNb G D₀ d = {t} → ¬ G.Adj q t := by
    intro d hdEr t hEd hqt
    obtain ⟨hdne, hdD⟩ := mem_erase.mp hdEr
    obtain ⟨hD'fam, hN_eq, _⟩ := prop34_step1 hwvc hD₀ hdD hEd
    let D' := insert t (D₀.erase d)
    have hv₀D' : v₀ ∈ D' := mem_insert_of_mem (mem_erase.mpr ⟨hdne.symm, hv₀⟩)
    have hEv' : privNb G D' v₀ = (privNb G D₀ v₀).erase q :=
      prop34_privNb_after_swap hg hD₀.1 hv₀ hdD hdne hEd hqE hqt
    have hZeq : undomSet G D' = undomSet G D₀ := by
      ext x; simp only [D', mem_undomSet, ← mem_closedNbhdSet, hN_eq]
    have hAv' : activePrivNb G D' v₀ = {p} := by
      ext x
      simp only [mem_activePrivNb, hEv', mem_erase, hZeq, mem_singleton]
      constructor
      · rintro ⟨⟨_, hxE⟩, z', hz', hxz'⟩
        exact mem_singleton.mp (hAp ▸ mem_activePrivNb.mpr ⟨hxE, z', hz', hxz'⟩)
      · rintro rfl
        exact ⟨⟨hqp.symm, hpE⟩, z, hzZ, hpz⟩
    have hmem' : (D', v₀) ∈ pairs :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hD'fam, hv₀D', by rw [hAv']; simp⟩
    have hle := hmin₀ (D', v₀) hmem'
    dsimp only at hle
    rw [hEv', card_erase_of_mem hqE] at hle
    omega
  -- Construct D* = (D₀ \ {v₀}) ∪ {z, q}.
  let Dstar : Finset V := insert z (insert q (D₀.erase v₀))
  have hznD : z ∉ D₀ := fun h => (mem_undomSet.mp hzZ) ⟨z, h, Or.inl rfl⟩
  have hz_noD : ∀ d ∈ D₀, ¬ G.Adj d z := fun d hd hdz =>
    (mem_undomSet.mp hzZ) ⟨d, hd, Or.inr hdz⟩
  have hzq : ¬ G.Adj z q := fun h => hqnoZ z hzZ h.symm
  have hzq_ne : z ≠ q := fun h => (mem_undomSet.mp hzZ) ⟨v₀, hv₀, Or.inr (h ▸ hv₀q)⟩
  have hDstar_ind : IsIndepFinset G Dstar := by
    intro u hu w hw hadj
    rcases mem_insert.mp hu with rfl | hu1 <;> rcases mem_insert.mp hw with rfl | hw1
    · exact G.ne_of_adj hadj rfl
    · rcases mem_insert.mp hw1 with rfl | hw2
      · exact hzq hadj
      · exact hz_noD w (mem_of_mem_erase hw2) hadj.symm
    · rcases mem_insert.mp hu1 with rfl | hu2
      · exact hzq hadj.symm
      · exact hz_noD u (mem_of_mem_erase hu2) hadj
    · rcases mem_insert.mp hu1 with rfl | hu2 <;> rcases mem_insert.mp hw1 with rfl | hw2
      · exact G.ne_of_adj hadj rfl
      · exact (mem_erase.mp hw2).1 (hquniq w (mem_of_mem_erase hw2) hadj.symm)
      · exact (mem_erase.mp hu2).1 (hquniq u (mem_of_mem_erase hu2) hadj)
      · exact hD₀.1.1 u (mem_of_mem_erase hu2) w (mem_of_mem_erase hw2) hadj
  have hDstar_ve : IsVeDominating G Dstar := by
    rw [isVeDominating_iff_compl_indep]
    intro u w hadj
    by_contra hboth
    push Not at hboth
    obtain ⟨hu_no, hw_no⟩ := hboth
    -- Every vertex not dominated by Dstar is either in Z(D₀) or in E_{v₀}(D₀) \ {p, q}.
    have hclassify : ∀ x : V, ¬ SetDominatesVertex G Dstar x →
        x ∈ undomSet G D₀ ∨ (x ∈ privNb G D₀ v₀ ∧ x ≠ p ∧ x ≠ q) := by
      intro x hxno
      by_cases hxZ : x ∈ undomSet G D₀
      · exact Or.inl hxZ
      · right
        rw [mem_undomSet, not_not] at hxZ
        obtain ⟨d, hdD, hdom⟩ := hxZ
        have hdv : d = v₀ := by
          by_contra hne
          exact hxno ⟨d, mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hdD⟩)), hdom⟩
        subst d
        rcases hdom with rfl | hvx
        · exact absurd ⟨q, mem_insert_of_mem (mem_insert_self _ _), Or.inr hv₀q.symm⟩ hxno
        · have hxp : x ≠ p := fun h => hxno ⟨z, mem_insert_self _ _, Or.inr (h ▸ hpz.symm)⟩
          have hxq : x ≠ q := fun h => hxno ⟨q, mem_insert_of_mem (mem_insert_self _ _), Or.inl h.symm⟩
          have hxnD : x ∉ D₀ := fun h => hD₀.1.1 v₀ hv₀ x h hvx
          refine ⟨mem_privNb.mpr ⟨hxnD, hvx, fun d' hd' hd'x => ?_⟩, hxp, hxq⟩
          by_contra hne
          exact hxno ⟨d', mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hd'⟩)), Or.inr hd'x⟩
    rcases hclassify u hu_no with huZ | ⟨huE, hup, _⟩ <;>
      rcases hclassify w hw_no with hwZ | ⟨hwE, hwp, _⟩
    · exact undomSet_indep hD₀.1.2.1 u huZ w hwZ hadj
    · have hwA : w ∈ activePrivNb G D₀ v₀ := mem_activePrivNb.mpr ⟨hwE, u, huZ, hadj.symm⟩
      exact hwp (mem_singleton.mp (hAp ▸ hwA))
    · have huA : u ∈ activePrivNb G D₀ v₀ := mem_activePrivNb.mpr ⟨huE, w, hwZ, hadj⟩
      exact hup (mem_singleton.mp (hAp ▸ huA))
    · exact privNb_indep hg u huE w hwE hadj
  have hDstar_min : IsMinIndepVeDominating G Dstar := by
    rw [isMinIndepVeDominating_iff_privateEdge hDstar_ind hDstar_ve]
    intro d hdS
    rcases mem_insert.mp hdS with hdz | hd1
    · -- d = z: private edge p ~ z.
      subst d
      refine ⟨p, z, hpz, hdS, Or.inr (Or.inr (Or.inl rfl)), fun d' hd'S hve' => ?_⟩
      rcases mem_insert.mp hd'S with rfl | hd'1
      · rfl
      · exfalso
        rw [veDominatesEdge_iff_dom] at hve'
        rcases mem_insert.mp hd'1 with hd'q | hd'2
        · subst d'
          rcases hve' with (rfl | hqp') | (rfl | hqz')
          · exact hqp rfl
          · exact privNb_indep hg q hqE p hpE hqp'
          · exact hzq_ne rfl
          · exact hzq hqz'.symm
        · obtain ⟨hd'ne, hd'D⟩ := mem_erase.mp hd'2
          rcases hve' with (rfl | hd'p) | (rfl | hd'z)
          · exact hpnD hd'D
          · exact hd'ne (hpuniq d' hd'D hd'p)
          · exact hznD hd'D
          · exact hz_noD d' hd'D hd'z
    · rcases mem_insert.mp hd1 with hdq | hd2
      · -- d = q: private edge v₀ ~ q.
        subst d
        refine ⟨v₀, q, hv₀q, hdS, Or.inr (Or.inr (Or.inl rfl)), fun d' hd'S hve' => ?_⟩
        rcases mem_insert.mp hd'S with hd'z | hd'1
        · subst d'
          exfalso
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hve' with (rfl | hzv) | (rfl | hzq')
          · exact hznD hv₀
          · exact hz_noD v₀ hv₀ hzv.symm
          · exact hzq_ne rfl
          · exact hzq hzq'
        · rcases mem_insert.mp hd'1 with rfl | hd'2
          · rfl
          · exfalso
            obtain ⟨hd'ne, hd'D⟩ := mem_erase.mp hd'2
            rw [veDominatesEdge_iff_dom] at hve'
            rcases hve' with (rfl | hd'v) | (rfl | hd'q)
            · exact hd'ne rfl
            · exact hD₀.1.1 d' hd'D v₀ hv₀ hd'v
            · exact hqnD hd'D
            · exact hd'ne (hquniq d' hd'D hd'q)
      · -- d ∈ D₀ \ {v₀}: find u ∈ E_d(D₀) with no neighbor in {z, q}.
        obtain ⟨hdne, hdD⟩ := mem_erase.mp hd2
        have hex_u : ∃ u ∈ privNb G D₀ d, ¬ G.Adj u z ∧ ¬ G.Adj u q := by
          by_contra hno; push Not at hno
          by_cases hcardEd : (privNb G D₀ d).card = 1
          · obtain ⟨t, hEd⟩ := card_eq_one.mp hcardEd
            have htE : t ∈ privNb G D₀ d := by rw [hEd]; exact mem_singleton_self t
            have ⟨_, _, htnoZ⟩ := prop34_step1 hwvc hD₀ hdD hEd
            by_cases htz : G.Adj t z
            · exact htnoZ z hzZ htz
            · exact hq_no_sing d hd2 t hEd (hno t htE htz).symm
          · have hpos : 1 ≤ (privNb G D₀ d).card := card_pos.mpr (privNb_nonempty hD₀.1 hdD)
            have hge2 : 2 ≤ (privNb G D₀ d).card := by omega
            obtain ⟨s, hsE, t, htE, hst⟩ := one_lt_card.mp (by omega : 1 < (privNb G D₀ d).card)
            obtain ⟨_, hds, _⟩ := mem_privNb.mp hsE
            obtain ⟨_, hdt, _⟩ := mem_privNb.mp htE
            -- Neither z nor q can have 2 neighbors in E_d (4-cycle through d).
            have hz_atmost1 : ¬ (G.Adj s z ∧ G.Adj t z) := fun ⟨h1, h2⟩ =>
              no_cycle_4 hg hds h1 h2.symm hdt.symm (fun h => hznD (h ▸ hdD)) hst
            have hq_atmost1 : ¬ (G.Adj s q ∧ G.Adj t q) := fun ⟨h1, h2⟩ =>
              no_cycle_4 hg hds h1 h2.symm hdt.symm (fun h => hqnD (h ▸ hdD)) hst
            -- So one is adjacent to q and the other to z, giving 7-cycle v₀-q-s-d-t-z-p-v₀.
            have h7 : ∀ a b : V, a ∈ privNb G D₀ d → b ∈ privNb G D₀ d → a ≠ b →
                G.Adj a q → G.Adj b z → False := by
              intro a b haE hbE hab haq hbz
              obtain ⟨hanD, hda, _⟩ := mem_privNb.mp haE
              obtain ⟨hbnD, hdb, _⟩ := mem_privNb.mp hbE
              have hnd : [v₀, q, a, d, b, z, p].Nodup := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true]
                refine ⟨⟨G.ne_of_adj hv₀q, fun h => hanD (h ▸ hv₀), hdne.symm,
                    fun h => hbnD (h ▸ hv₀), fun h => hznD (h ▸ hv₀), G.ne_of_adj hv₀p⟩,
                  ⟨G.ne_of_adj haq.symm, fun h => hqnD (h ▸ hdD),
                    fun h => hqnoZ z hzZ (h ▸ hbz), hzq_ne.symm, hqp⟩,
                  ⟨G.ne_of_adj hda.symm, hab, fun h => (mem_undomSet.mp hzZ) ⟨d, hdD, Or.inr (h ▸ hda)⟩,
                    fun h => hdne (hpuniq d hdD (h ▸ hda))⟩,
                  ⟨G.ne_of_adj hdb, fun h => hznD (h ▸ hdD), fun h => hpnD (h ▸ hdD)⟩,
                  ⟨G.ne_of_adj hbz, fun h => hdne (hpuniq d hdD (h ▸ hdb))⟩,
                  G.ne_of_adj hpz.symm⟩
              exact no_cycle_7 hg hv₀q haq.symm hda.symm hdb hbz hpz.symm hv₀p.symm hnd
            by_cases hsz : G.Adj s z <;> by_cases htz : G.Adj t z
            · exact hz_atmost1 ⟨hsz, htz⟩
            · exact h7 t s htE hsE hst.symm (hno t htE htz) hsz
            · exact h7 s t hsE htE hst (hno s hsE hsz) htz
            · exact hq_atmost1 ⟨hno s hsE hsz, hno t htE htz⟩
        obtain ⟨u, huE, huz, huq⟩ := hex_u
        obtain ⟨hunD, hdu, huuniq⟩ := mem_privNb.mp huE
        refine ⟨d, u, hdu, hdS, Or.inl rfl, fun d' hd'S hve' => ?_⟩
        rcases mem_insert.mp hd'S with hd'z | hd'1
        · subst d'
          exfalso
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hve' with (rfl | hzd) | (rfl | hzu)
          · exact hznD hdD
          · exact hz_noD d hdD hzd.symm
          · exact (mem_undomSet.mp hzZ) ⟨d, hdD, Or.inr hdu⟩
          · exact huz hzu.symm
        · rcases mem_insert.mp hd'1 with hd'q | hd'2
          · subst d'
            exfalso
            rw [veDominatesEdge_iff_dom] at hve'
            rcases hve' with (rfl | hqd) | (rfl | hqu)
            · exact hqnD hdD
            · exact hdne (hquniq d hdD hqd.symm)
            · exact hdne (hquniq d hdD hdu)
            · exact huq hqu.symm
          · obtain ⟨_, hd'D⟩ := mem_erase.mp hd'2
            rw [veDominatesEdge_iff_dom] at hve'
            rcases hve' with (rfl | hd'd) | (rfl | hd'u)
            · rfl
            · exact absurd hd'd (hD₀.1.1 d' hd'D d hdD)
            · exact absurd hd'D hunD
            · exact huuniq d' hd'D hd'u
  have hDstar_card : Dstar.card = D₀.card + 1 := by
    have hqnEr : q ∉ D₀.erase v₀ := fun h => hqnD (mem_of_mem_erase h)
    have hzn1 : z ∉ insert q (D₀.erase v₀) := by
      rw [mem_insert]; rintro (rfl | h)
      · exact hzq_ne rfl
      · exact hznD (mem_of_mem_erase h)
    rw [card_insert_of_notMem hzn1, card_insert_of_notMem hqnEr, card_erase_of_mem hv₀]
    have hpos : 0 < D₀.card := card_pos.mpr ⟨v₀, hv₀⟩
    omega
  have heq := hwvc Dstar D₀ hDstar_min hD₀.1
  omega

/-- Step 2b of Proposition 3.4: `A_v(D) = ∅` for all `D ∈ 𝒟` and `v ∈ D`. -/
lemma prop34_step2b (hwvc : IsWellVeCovered G) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hD : InMaxDomFamily G D) {v : V} (hv : v ∈ D) :
    activePrivNb G D v = ∅ := by
  classical
  by_contra hne_av
  let pairs : Finset (Finset V × V) :=
    (univ ×ˢ univ).filter (fun dv =>
      InMaxDomFamily G dv.1 ∧ dv.2 ∈ dv.1 ∧ (activePrivNb G dv.1 dv.2).Nonempty)
  have hpne : pairs.Nonempty :=
    ⟨(D, v), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hD, hv,
      nonempty_iff_ne_empty.mpr hne_av⟩⟩
  obtain ⟨⟨D₀, v₀⟩, hmem₀, hmin₀⟩ :=
    pairs.exists_min_image (fun dv => (activePrivNb G dv.1 dv.2).card) hpne
  obtain ⟨_, hD₀, hv₀, hAne⟩ := mem_filter.mp hmem₀
  dsimp only at hD₀ hv₀ hAne hmin₀
  let k := (activePrivNb G D₀ v₀).card
  have hk_ne1 : k ≠ 1 := prop34_step2a hwvc hg hD₀ hv₀
  have hk_ge2 : 2 ≤ k := by have := card_pos.mpr hAne; omega
  obtain ⟨p₁, hp₁A⟩ := hAne
  obtain ⟨hp₁E, _, _, _⟩ := mem_activePrivNb.mp hp₁A
  obtain ⟨hp₁nD, hv₀p₁, hp₁uniq⟩ := mem_privNb.mp hp₁E
  let Arest := (activePrivNb G D₀ v₀).erase p₁
  -- For each p ∈ Arest, choose z(p) ∈ Z(D₀) adjacent to p.
  have hchoose : ∀ p : V, ∃ z : V, p ∈ Arest → z ∈ undomSet G D₀ ∧ G.Adj p z := by
    intro p
    by_cases hp : p ∈ Arest
    · obtain ⟨_, z, hzZ, hpz⟩ := mem_activePrivNb.mp (mem_of_mem_erase hp)
      exact ⟨z, fun _ => ⟨hzZ, hpz⟩⟩
    · exact ⟨p, fun h => absurd h hp⟩
  choose zfun hzfun using hchoose
  have hz_memZ : ∀ p ∈ Arest, zfun p ∈ undomSet G D₀ := fun p hp => (hzfun p hp).1
  have hz_adj : ∀ p ∈ Arest, G.Adj p (zfun p) := fun p hp => (hzfun p hp).2
  have hz_inj : Set.InjOn zfun ↑Arest := by
    intro a ha b hb hab
    by_contra hne
    have haE : a ∈ privNb G D₀ v₀ := (mem_activePrivNb.mp (mem_of_mem_erase ha)).1
    have hbE : b ∈ privNb G D₀ v₀ := (mem_activePrivNb.mp (mem_of_mem_erase hb)).1
    have hva := (mem_privNb.mp haE).2.1
    have hvb := (mem_privNb.mp hbE).2.1
    have haz := hz_adj a ha
    have hbz : G.Adj b (zfun a) := hab ▸ hz_adj b hb
    have hvz : v₀ ≠ zfun a := fun h => (mem_undomSet.mp (hz_memZ a ha)) ⟨v₀, hv₀, Or.inl h⟩
    exact no_cycle_4 hg hva haz hbz.symm hvb.symm hvz hne
  let Zimg := Arest.image zfun
  let X := insert p₁ Zimg
  let Dstar := (D₀.erase v₀) ∪ X
  have hp₁_not_Zimg : p₁ ∉ Zimg := by
    intro hmem
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
    exact (mem_undomSet.mp (hz_memZ p hp)) ⟨v₀, hv₀, Or.inr hv₀p₁⟩
  have hZimg_noD : ∀ z ∈ Zimg, ∀ d ∈ D₀, z ≠ d ∧ ¬ G.Adj d z := by
    intro z hz d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    have hZ := mem_undomSet.mp (hz_memZ p hp)
    exact ⟨fun h => hZ ⟨d, hd, Or.inl h.symm⟩, fun h => hZ ⟨d, hd, Or.inr h⟩⟩
  have hdisj : Disjoint (D₀.erase v₀) X := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_insert.mp hx2 with rfl | hxZ
    · exact hp₁nD (mem_of_mem_erase hx1)
    · exact (hZimg_noD x hxZ x (mem_of_mem_erase hx1)).1 rfl
  have hXind : IsIndepFinset G X := by
    intro u hu w hw hadj
    rcases mem_insert.mp hu with hup₁ | huZ <;> rcases mem_insert.mp hw with hwp₁ | hwZ
    · subst u; subst w; exact G.ne_of_adj hadj rfl
    · subst u
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hwZ
      have hpE := (mem_activePrivNb.mp (mem_of_mem_erase hp)).1
      have hne : p₁ ≠ p := (mem_erase.mp hp).1.symm
      have hvz : v₀ ≠ zfun p := (hZimg_noD (zfun p) (mem_image_of_mem _ hp) v₀ hv₀).1.symm
      exact no_cycle_4 hg hv₀p₁ hadj (hz_adj p hp).symm (mem_privNb.mp hpE).2.1.symm hvz hne
    · subst w
      obtain ⟨p, hp, rfl⟩ := mem_image.mp huZ
      have hpE := (mem_activePrivNb.mp (mem_of_mem_erase hp)).1
      have hne : p₁ ≠ p := (mem_erase.mp hp).1.symm
      have hvz : v₀ ≠ zfun p := (hZimg_noD (zfun p) (mem_image_of_mem _ hp) v₀ hv₀).1.symm
      exact no_cycle_4 hg hv₀p₁ hadj.symm (hz_adj p hp).symm (mem_privNb.mp hpE).2.1.symm hvz hne
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp huZ
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hwZ
      exact undomSet_indep hD₀.1.2.1 (zfun p) (hz_memZ p hp) (zfun q) (hz_memZ q hq) hadj
  have hDstar_ind : IsIndepFinset G Dstar := by
    intro u hu w hw hadj
    rcases mem_union.mp hu with hu1 | hu2 <;> rcases mem_union.mp hw with hw1 | hw2
    · exact hD₀.1.1 u (mem_of_mem_erase hu1) w (mem_of_mem_erase hw1) hadj
    · rcases mem_insert.mp hw2 with hwp₁ | hwZ
      · subst w; exact (mem_erase.mp hu1).1 (hp₁uniq u (mem_of_mem_erase hu1) hadj)
      · exact (hZimg_noD w hwZ u (mem_of_mem_erase hu1)).2 hadj
    · rcases mem_insert.mp hu2 with hup₁ | huZ
      · subst u; exact (mem_erase.mp hw1).1 (hp₁uniq w (mem_of_mem_erase hw1) hadj.symm)
      · exact (hZimg_noD u huZ w (mem_of_mem_erase hw1)).2 hadj.symm
    · exact hXind u hu2 w hw2 hadj
  have hDstar_ve : IsVeDominating G Dstar := by
    rw [isVeDominating_iff_compl_indep]
    intro u w hadj
    by_contra hboth; push Not at hboth
    obtain ⟨hu_no, hw_no⟩ := hboth
    have hclass : ∀ x : V, ¬ SetDominatesVertex G Dstar x →
        x ∈ undomSet G D₀ ∨ (x ∈ privNb G D₀ v₀ ∧ x ∉ activePrivNb G D₀ v₀) := by
      intro x hxno
      by_cases hxZ : x ∈ undomSet G D₀
      · exact Or.inl hxZ
      · right
        rw [mem_undomSet, not_not] at hxZ
        obtain ⟨d, hdD, hdom⟩ := hxZ
        have hdv : d = v₀ := by
          by_contra hne
          exact hxno ⟨d, mem_union_left _ (mem_erase.mpr ⟨hne, hdD⟩), hdom⟩
        subst d
        rcases hdom with rfl | hvx
        · exact absurd ⟨p₁, mem_union_right _ (mem_insert_self _ _), Or.inr hv₀p₁.symm⟩ hxno
        · have hxnD : x ∉ D₀ := fun h => hD₀.1.1 v₀ hv₀ x h hvx
          have hxE : x ∈ privNb G D₀ v₀ := mem_privNb.mpr ⟨hxnD, hvx, fun d' hd' hd'x => by
            by_contra hne
            exact hxno ⟨d', mem_union_left _ (mem_erase.mpr ⟨hne, hd'⟩), Or.inr hd'x⟩⟩
          refine ⟨hxE, fun hxA => ?_⟩
          by_cases hxp₁ : x = p₁
          · subst x; exact hxno ⟨p₁, mem_union_right _ (mem_insert_self _ _), Or.inl rfl⟩
          · have hxR : x ∈ Arest := mem_erase.mpr ⟨hxp₁, hxA⟩
            exact hxno ⟨zfun x, mem_union_right _ (mem_insert_of_mem (mem_image_of_mem _ hxR)),
              Or.inr (hz_adj x hxR).symm⟩
    rcases hclass u hu_no with huZ | ⟨huE, hunA⟩ <;>
      rcases hclass w hw_no with hwZ | ⟨hwE, hwnA⟩
    · exact undomSet_indep hD₀.1.2.1 u huZ w hwZ hadj
    · exact hwnA (mem_activePrivNb.mpr ⟨hwE, u, huZ, hadj.symm⟩)
    · exact hunA (mem_activePrivNb.mpr ⟨huE, w, hwZ, hadj⟩)
    · exact privNb_indep hg u huE w hwE hadj
  have hDstar_min : IsMinIndepVeDominating G Dstar := by
    rw [isMinIndepVeDominating_iff_privateEdge hDstar_ind hDstar_ve]
    intro d hdS
    rcases mem_union.mp hdS with hdEr | hdX
    · -- d ∈ D₀ \ {v₀}: find u ∈ E_d(D₀) with no neighbor in X.
      obtain ⟨hdne, hdD⟩ := mem_erase.mp hdEr
      have hex_u : ∃ u ∈ privNb G D₀ d, ∀ x ∈ X, ¬ G.Adj u x := by
        by_contra hno; push Not at hno
        by_cases hcardEd : (privNb G D₀ d).card = 1
        · obtain ⟨t, hEd⟩ := card_eq_one.mp hcardEd
          have htE : t ∈ privNb G D₀ d := by rw [hEd]; exact mem_singleton_self t
          obtain ⟨hD'fam, hN_eq, htnoZ⟩ := prop34_step1 hwvc hD₀ hdD hEd
          obtain ⟨x, hxX, htx⟩ := hno t htE
          have hxp₁ : x = p₁ := by
            rcases mem_insert.mp hxX with rfl | hxZ
            · rfl
            · obtain ⟨p, hp, rfl⟩ := mem_image.mp hxZ
              exact absurd htx (htnoZ (zfun p) (hz_memZ p hp))
          subst x
          let D' := insert t (D₀.erase d)
          have hv₀D' : v₀ ∈ D' := mem_insert_of_mem (mem_erase.mpr ⟨hdne.symm, hv₀⟩)
          have hEv' : privNb G D' v₀ = (privNb G D₀ v₀).erase p₁ :=
            prop34_privNb_after_swap hg hD₀.1 hv₀ hdD hdne hEd hp₁E htx.symm
          have hZeq : undomSet G D' = undomSet G D₀ := by
            ext w; simp only [D', mem_undomSet, ← mem_closedNbhdSet, hN_eq]
          have hAv' : activePrivNb G D' v₀ = Arest := by
            ext w
            simp only [Arest, mem_activePrivNb, hEv', mem_erase, hZeq]
            tauto
          have hArest_ne : Arest.Nonempty := card_pos.mp (by
            rw [card_erase_of_mem hp₁A]; omega)
          have hmem' : (D', v₀) ∈ pairs := mem_filter.mpr
            ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hD'fam, hv₀D', hAv' ▸ hArest_ne⟩
          have hle := hmin₀ (D', v₀) hmem'
          dsimp only at hle
          rw [hAv', card_erase_of_mem hp₁A] at hle
          omega
        · -- |E_d(D₀)| ≥ 2
          have hpos : 1 ≤ (privNb G D₀ d).card := card_pos.mpr (privNb_nonempty hD₀.1 hdD)
          have hge2 : 2 ≤ (privNb G D₀ d).card := by omega
          -- No x ∈ X has 2 neighbors in E_d(D₀) (4-cycle through d).
          have hx_atmost1 : ∀ x ∈ X, ∀ s ∈ privNb G D₀ d, ∀ t ∈ privNb G D₀ d,
              G.Adj s x → G.Adj t x → s = t := by
            intro x hxX s hsE t htE hsx htx
            by_contra hst
            have hxd : x ≠ d := by
              rcases mem_insert.mp hxX with hxp₁ | hxZ
              · subst x; exact fun h => hp₁nD (h ▸ hdD)
              · exact (hZimg_noD x hxZ d hdD).1
            exact no_cycle_4 hg (mem_privNb.mp hsE).2.1 hsx htx.symm (mem_privNb.mp htE).2.1.symm
              hxd.symm hst
          -- p₁ cannot have any neighbor s ∈ E_d(D₀), else any other t ∈ E_d is adj to some z(p), giving 7-cycle.
          have hp₁_no : ∀ s ∈ privNb G D₀ d, ¬ G.Adj s p₁ := by
            intro s hsE hsp₁
            obtain ⟨t, htE, hts⟩ : ∃ t ∈ privNb G D₀ d, t ≠ s := by
              by_contra hno'; push Not at hno'
              have := card_le_card (show privNb G D₀ d ⊆ {s} from fun y hy => mem_singleton.mpr (hno' y hy))
              simp only [card_singleton] at this; omega
            obtain ⟨x, hxX, htx⟩ := hno t htE
            have hxne : x ≠ p₁ := fun h => hts (hx_atmost1 p₁ (mem_insert_self _ _) t htE s hsE (h ▸ htx) hsp₁)
            have hxZ : x ∈ Zimg := by
              rcases mem_insert.mp hxX with rfl | h
              · exact absurd rfl hxne
              · exact h
            obtain ⟨p, hpR, rfl⟩ := mem_image.mp hxZ
            have hpE := (mem_activePrivNb.mp (mem_of_mem_erase hpR)).1
            have hpp₁ : p ≠ p₁ := (mem_erase.mp hpR).1
            obtain ⟨hsnD, hds, _⟩ := mem_privNb.mp hsE
            obtain ⟨htnD, hdt, _⟩ := mem_privNb.mp htE
            obtain ⟨hpnD, hv₀p, hpuniq⟩ := mem_privNb.mp hpE
            have hzZ := hz_memZ p hpR
            have hpz := hz_adj p hpR
            have hnd : [v₀, p₁, s, d, t, zfun p, p].Nodup := by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              refine ⟨⟨G.ne_of_adj hv₀p₁, fun h => hsnD (h ▸ hv₀), hdne.symm,
                  fun h => htnD (h ▸ hv₀), (hZimg_noD _ hxZ v₀ hv₀).1.symm, G.ne_of_adj hv₀p⟩,
                ⟨G.ne_of_adj hsp₁.symm, fun h => hp₁nD (h ▸ hdD),
                  fun h => hdne (hp₁uniq d hdD (h ▸ hdt)),
                  fun h => hp₁_not_Zimg (h ▸ hxZ), hpp₁.symm⟩,
                ⟨G.ne_of_adj hds.symm, hts.symm, fun h => (mem_undomSet.mp hzZ) ⟨d, hdD, Or.inr (h ▸ hds)⟩,
                  fun h => hdne (hpuniq d hdD (h ▸ hds))⟩,
                ⟨G.ne_of_adj hdt, (hZimg_noD _ hxZ d hdD).1.symm, fun h => hpnD (h ▸ hdD)⟩,
                ⟨G.ne_of_adj htx, fun h => hdne (hpuniq d hdD (h ▸ hdt))⟩,
                G.ne_of_adj hpz.symm⟩
            exact no_cycle_7 hg hv₀p₁ hsp₁.symm hds.symm hdt htx hpz.symm hv₀p.symm hnd
          -- Hence every u ∈ E_d(D₀) has a neighbor in Zimg ⊆ Z(D₀), so A_d = E_d and |A_d| ≤ |Zimg| = k - 1!
          have hallZ : ∀ u ∈ privNb G D₀ d, ∃ z ∈ Zimg, G.Adj u z := by
            intro u huE
            obtain ⟨x, hxX, hux⟩ := hno u huE
            rcases mem_insert.mp hxX with hxp₁ | hxZ
            · subst x; exact absurd hux (hp₁_no u huE)
            · exact ⟨x, hxZ, hux⟩
          have hAd_eq : activePrivNb G D₀ d = privNb G D₀ d := by
            ext u
            simp only [mem_activePrivNb, and_iff_left_iff_imp]
            intro huE
            obtain ⟨z, hzZimg, huz⟩ := hallZ u huE
            obtain ⟨p, hpR, rfl⟩ := mem_image.mp hzZimg
            exact ⟨zfun p, hz_memZ p hpR, huz⟩
          have hchoose_z : ∀ u : V, ∃ z : V, u ∈ privNb G D₀ d → z ∈ Zimg ∧ G.Adj u z := by
            intro u
            by_cases hu : u ∈ privNb G D₀ d
            · obtain ⟨z, hz, huz⟩ := hallZ u hu; exact ⟨z, fun _ => ⟨hz, huz⟩⟩
            · exact ⟨u, fun h => absurd h hu⟩
          choose fz hfz using hchoose_z
          have hfz_inj : Set.InjOn fz ↑(privNb G D₀ d) := by
            intro s hs t ht heq
            exact hx_atmost1 (fz s) (mem_insert_of_mem (hfz s hs).1) s hs t ht
              (hfz s hs).2 (heq ▸ (hfz t ht).2)
          have hle_Zimg : (privNb G D₀ d).card ≤ Zimg.card :=
            card_le_card_of_injOn fz (fun u hu => (hfz u hu).1) hfz_inj
          have hZimg_card : Zimg.card = k - 1 := by
            rw [card_image_of_injOn hz_inj, card_erase_of_mem hp₁A]
          have hmem_d : (D₀, d) ∈ pairs := mem_filter.mpr
            ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hD₀, hdD,
              by rw [hAd_eq]; exact privNb_nonempty hD₀.1 hdD⟩
          have hmin_d := hmin₀ (D₀, d) hmem_d
          dsimp only at hmin_d
          rw [hAd_eq] at hmin_d
          omega
      obtain ⟨u, huE, hunoX⟩ := hex_u
      obtain ⟨hunD, hdu, huuniq⟩ := mem_privNb.mp huE
      refine ⟨d, u, hdu, hdS, Or.inl rfl, fun d' hd'S hve' => ?_⟩
      rcases mem_union.mp hd'S with hd'Er | hd'X
      · obtain ⟨_, hd'D⟩ := mem_erase.mp hd'Er
        rw [veDominatesEdge_iff_dom] at hve'
        rcases hve' with (rfl | h1) | (rfl | h2)
        · rfl
        · exact absurd h1 (hD₀.1.1 d' hd'D d hdD)
        · exact absurd hd'D hunD
        · exact huuniq d' hd'D h2
      · exfalso
        rw [veDominatesEdge_iff_dom] at hve'
        rcases hve' with (rfl | h1) | (rfl | h2)
        · exact (Finset.disjoint_left.mp hdisj hdEr) hd'X
        · rcases mem_insert.mp hd'X with hd'p₁ | hd'Z
          · subst d'; exact hdne (hp₁uniq d hdD h1.symm)
          · exact (hZimg_noD d' hd'Z d hdD).2 h1.symm
        · rcases mem_insert.mp hd'X with hd'p₁ | hd'Z
          · subst d'; exact hdne (hp₁uniq d hdD hdu)
          · obtain ⟨p, hpR, rfl⟩ := mem_image.mp hd'Z
            exact (mem_undomSet.mp (hz_memZ p hpR)) ⟨d, hdD, Or.inr hdu⟩
        · exact hunoX d' hd'X h2.symm
    · rcases mem_insert.mp hdX with hdp₁ | hdZ
      · -- d = p₁: private edge v₀ ~ p₁.
        subst d
        refine ⟨v₀, p₁, hv₀p₁, hdS, Or.inr (Or.inr (Or.inl rfl)), fun d' hd'S hve' => ?_⟩
        rcases mem_union.mp hd'S with hd'Er | hd'X
        · exfalso
          obtain ⟨hd'ne, hd'D⟩ := mem_erase.mp hd'Er
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hve' with (rfl | h1) | (rfl | h2)
          · exact hd'ne rfl
          · exact hD₀.1.1 d' hd'D v₀ hv₀ h1
          · exact hp₁nD hd'D
          · exact hd'ne (hp₁uniq d' hd'D h2)
        · rcases mem_insert.mp hd'X with rfl | hd'Z
          · rfl
          · exfalso
            rw [veDominatesEdge_iff_dom] at hve'
            rcases hve' with (hd'v | h1) | (hd'p | h2)
            · exact (hZimg_noD d' hd'Z v₀ hv₀).1 hd'v
            · exact (hZimg_noD d' hd'Z v₀ hv₀).2 h1.symm
            · exact hp₁_not_Zimg (hd'p ▸ hd'Z)
            · exact hXind d' (mem_insert_of_mem hd'Z) p₁ (mem_insert_self _ _) h2
      · -- d = zfun p for p ∈ Arest: private edge p ~ zfun p.
        obtain ⟨p, hpR, rfl⟩ := mem_image.mp hdZ
        have hpE := (mem_activePrivNb.mp (mem_of_mem_erase hpR)).1
        obtain ⟨hpnD, hv₀p, hpuniq⟩ := mem_privNb.mp hpE
        have hpz := hz_adj p hpR
        refine ⟨p, zfun p, hpz, hdS, Or.inr (Or.inr (Or.inl rfl)), fun d' hd'S hve' => ?_⟩
        rcases mem_union.mp hd'S with hd'Er | hd'X
        · exfalso
          obtain ⟨hd'ne, hd'D⟩ := mem_erase.mp hd'Er
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hve' with (hd'p | h1) | (hd'z | h2)
          · exact hpnD (hd'p ▸ hd'D)
          · exact hd'ne (hpuniq d' hd'D h1)
          · exact (hZimg_noD (zfun p) hdZ d' hd'D).1 hd'z.symm
          · exact (hZimg_noD (zfun p) hdZ d' hd'D).2 h2
        · rcases mem_insert.mp hd'X with hd'p₁ | hd'Z
          · subst d'
            exfalso
            rw [veDominatesEdge_iff_dom] at hve'
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact (mem_erase.mp hpR).1 h1.symm
            · exact privNb_indep hg p₁ hp₁E p hpE h1
            · exact hp₁_not_Zimg (h2 ▸ hdZ)
            · exact hXind p₁ (mem_insert_self _ _) (zfun p) (mem_insert_of_mem hdZ) h2
          · obtain ⟨q, hqR, rfl⟩ := mem_image.mp hd'Z
            by_contra hne
            have hqp : q ≠ p := fun h => hne (by rw [h])
            rw [veDominatesEdge_iff_dom] at hve'
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact (mem_undomSet.mp (hz_memZ q hqR)) ⟨v₀, hv₀, Or.inr (h1 ▸ hv₀p)⟩
            · have hqE := (mem_activePrivNb.mp (mem_of_mem_erase hqR)).1
              have hvz : v₀ ≠ zfun q := (hZimg_noD (zfun q) hd'Z v₀ hv₀).1.symm
              exact no_cycle_4 hg hv₀p h1.symm (hz_adj q hqR).symm (mem_privNb.mp hqE).2.1.symm hvz hqp.symm
            · exact hne h2
            · exact hXind (zfun q) (mem_insert_of_mem hd'Z) (zfun p) (mem_insert_of_mem hdZ) h2
  have hDstar_card : Dstar.card = D₀.card + k - 1 := by
    rw [card_union_of_disjoint hdisj, card_insert_of_notMem hp₁_not_Zimg,
      card_image_of_injOn hz_inj, card_erase_of_mem hp₁A, card_erase_of_mem hv₀]
    have hpos : 0 < D₀.card := card_pos.mpr ⟨v₀, hv₀⟩
    omega
  have heq := hwvc Dstar D₀ hDstar_min hD₀.1
  omega

/-- **Proposition 3.4 of Büyükçolak & Kuenzel (arXiv:2612.08962v1):**
If `G` is well-ve-covered, has no isolated vertices, and `egirth G ≥ 8`, then
some minimal independent ve-dominating set of `G` is a dominating set. -/
lemma prop_3_4 (hwvc : IsWellVeCovered G) (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u)
    (hg : (8 : ℕ∞) ≤ G.egirth) :
    ∃ D : Finset V, IsMinIndepVeDominating G D ∧ IsDominating G D := by
  classical
  obtain ⟨D, hD⟩ := exists_inMaxDomFamily G
  refine ⟨D, hD.1, fun z => ?_⟩
  by_contra hzn
  have hzZ : z ∈ undomSet G D := mem_undomSet.mpr hzn
  obtain ⟨q, hzq⟩ := hnoiso z
  have hqnZ : q ∉ undomSet G D := fun hqZ => undomSet_indep hD.1.2.1 z hzZ q hqZ hzq
  have hqnD : q ∉ D := fun hqD => hzn ⟨q, hqD, Or.inr hzq.symm⟩
  let U : Finset V := D.filter (fun d => G.Adj d q)
  have hU_nonempty : U.Nonempty := by
    rw [mem_undomSet, not_not] at hqnZ
    obtain ⟨d, hdD, hdom⟩ := hqnZ
    rcases hdom with rfl | hdq
    · exact absurd hdD hqnD
    · exact ⟨d, mem_filter.mpr ⟨hdD, hdq⟩⟩
  have hU_ge2 : 2 ≤ U.card := by
    by_contra hlt
    have h1 : U.card = 1 := by have := card_pos.mpr hU_nonempty; omega
    obtain ⟨v, hUv⟩ := card_eq_one.mp h1
    have hvU : v ∈ U := by rw [hUv]; exact mem_singleton_self v
    obtain ⟨hvD, hvq⟩ := mem_filter.mp hvU
    have hqE : q ∈ privNb G D v := mem_privNb.mpr ⟨hqnD, hvq, fun d hd hdq =>
      mem_singleton.mp (hUv ▸ mem_filter.mpr ⟨hd, hdq⟩)⟩
    have hqA : q ∈ activePrivNb G D v := mem_activePrivNb.mpr ⟨hqE, z, hzZ, hzq.symm⟩
    rw [prop34_step2b hwvc hg hD hvD] at hqA
    exact notMem_empty q hqA
  -- D'' = (D \ U) ∪ {q} is independent ve-dominating of size |D| - |U| + 1 < |D|.
  let D2 : Finset V := insert q (D \ U)
  have hD2_ind : IsIndepFinset G D2 := by
    intro u hu w hw hadj
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hw with rfl | hw'
    · exact G.ne_of_adj hadj rfl
    · exact (mem_sdiff.mp hw').2 (mem_filter.mpr ⟨(mem_sdiff.mp hw').1, hadj.symm⟩)
    · exact (mem_sdiff.mp hu').2 (mem_filter.mpr ⟨(mem_sdiff.mp hu').1, hadj⟩)
    · exact hD.1.1 u (mem_sdiff.mp hu').1 w (mem_sdiff.mp hw').1 hadj
  have hD2_ve : IsVeDominating G D2 := by
    rw [isVeDominating_iff_compl_indep]
    intro u w hadj
    by_contra hboth; push Not at hboth
    obtain ⟨hu_no, hw_no⟩ := hboth
    have hclass : ∀ x : V, ¬ SetDominatesVertex G D2 x →
        x ∈ undomSet G D ∨ ∃ d ∈ U, x ∈ privNb G D d := by
      intro x hxno
      by_cases hxZ : x ∈ undomSet G D
      · exact Or.inl hxZ
      · right
        rw [mem_undomSet, not_not] at hxZ
        obtain ⟨d, hdD, hdom⟩ := hxZ
        have hdU : d ∈ U := by
          by_contra hdnU
          exact hxno ⟨d, mem_insert_of_mem (mem_sdiff.mpr ⟨hdD, hdnU⟩), hdom⟩
        rcases hdom with rfl | hdx
        · exact absurd ⟨q, mem_insert_self _ _, Or.inr (mem_filter.mp hdU).2.symm⟩ hxno
        · have hxq : x ≠ q := fun h => hxno ⟨q, mem_insert_self _ _, Or.inl h.symm⟩
          have hxnD : x ∉ D := fun h => hD.1.1 d hdD x h hdx
          refine ⟨d, hdU, mem_privNb.mpr ⟨hxnD, hdx, fun d' hd' hd'x => ?_⟩⟩
          by_contra hne
          by_cases hd'U : d' ∈ U
          · exact no_cycle_4 hg (mem_filter.mp hdU).2 (mem_filter.mp hd'U).2.symm hd'x hdx.symm
              (Ne.symm hne) hxq.symm
          · exact hxno ⟨d', mem_insert_of_mem (mem_sdiff.mpr ⟨hd', hd'U⟩), Or.inr hd'x⟩
    rcases hclass u hu_no with huZ | ⟨d, hdU, huE⟩ <;>
      rcases hclass w hw_no with hwZ | ⟨e, heU, hwE⟩
    · exact undomSet_indep hD.1.2.1 u huZ w hwZ hadj
    · have hwA : w ∈ activePrivNb G D e := mem_activePrivNb.mpr ⟨hwE, u, huZ, hadj.symm⟩
      rw [prop34_step2b hwvc hg hD (mem_filter.mp heU).1] at hwA
      exact notMem_empty w hwA
    · have huA : u ∈ activePrivNb G D d := mem_activePrivNb.mpr ⟨huE, w, hwZ, hadj⟩
      rw [prop34_step2b hwvc hg hD (mem_filter.mp hdU).1] at huA
      exact notMem_empty u huA
    · by_cases hde : d = e
      · subst e; exact privNb_indep hg u huE w hwE hadj
      · obtain ⟨hdD, hdq⟩ := mem_filter.mp hdU
        obtain ⟨heD, heq⟩ := mem_filter.mp heU
        obtain ⟨hunD, hdu, _⟩ := mem_privNb.mp huE
        obtain ⟨hwnD, hew, _⟩ := mem_privNb.mp hwE
        have huq : u ≠ q := fun h => hu_no ⟨q, mem_insert_self _ _, Or.inl h.symm⟩
        have hwq : w ≠ q := fun h => hw_no ⟨q, mem_insert_self _ _, Or.inl h.symm⟩
        exact no_cycle_5 hg hdu hadj hew.symm heq hdq.symm
          (fun h => hwnD (h ▸ hdD)) hde (fun h => hunD (h ▸ heD)) huq hwq
  have hle := wellVeCovered_card_le hwvc hD.1 hD2_ind hD2_ve
  have hUsub : U ⊆ D := filter_subset _ D
  have hqnSdiff : q ∉ D \ U := fun h => hqnD (mem_sdiff.mp h).1
  rw [card_insert_of_notMem hqnSdiff, card_sdiff_of_subset hUsub] at hle
  have hUle : U.card ≤ D.card := card_le_card hUsub
  omega

omit [Fintype V] in
/-- **Lemma 3.5 of Büyükçolak & Kuenzel (arXiv:2612.08962v1):**
If `G` is well-ve-covered with `egirth G ≥ 8`, then every independent dominating set
having the same cardinality as a minimal independent ve-dominating set is efficient. -/
lemma lemma_3_5 (hwvc : IsWellVeCovered G) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D₀ D : Finset V} (hD₀ : IsMinIndepVeDominating G D₀)
    (hDind : IsIndepFinset G D) (hDdom : IsDominating G D) (hcard : D.card = D₀.card) :
    IsEfficientDom G D := by
  classical
  refine ⟨hDdom, fun u hu v hv hne x ⟨hux, hvx⟩ => ?_⟩
  -- Since D is independent, x ∉ D, so x has ≥ 2 neighbors in D.
  have hxnD : x ∉ D := by
    intro hxD
    rcases hux with rfl | hux'
    · rcases hvx with rfl | hvx'
      · exact hne rfl
      · exact hDind v hv u hu hvx'
    · exact hDind u hu x hxD hux'
  let U : Finset V := D.filter (fun d => G.Adj d x)
  have huU : u ∈ U := mem_filter.mpr ⟨hu, hux.resolve_left (fun h => hxnD (h ▸ hu))⟩
  have hvU : v ∈ U := mem_filter.mpr ⟨hv, hvx.resolve_left (fun h => hxnD (h ▸ hv))⟩
  have hU_ge2 : 2 ≤ U.card := one_lt_card.mpr ⟨u, huU, v, hvU, hne⟩
  let D' : Finset V := insert x (D \ U)
  have hD'ind : IsIndepFinset G D' := by
    intro a ha b hb hadj
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact G.ne_of_adj hadj rfl
    · exact (mem_sdiff.mp hb').2 (mem_filter.mpr ⟨(mem_sdiff.mp hb').1, hadj.symm⟩)
    · exact (mem_sdiff.mp ha').2 (mem_filter.mpr ⟨(mem_sdiff.mp ha').1, hadj⟩)
    · exact hDind a (mem_sdiff.mp ha').1 b (mem_sdiff.mp hb').1 hadj
  have hD've : IsVeDominating G D' := by
    rw [isVeDominating_iff_compl_indep]
    intro a b hadj
    by_contra hboth; push Not at hboth
    obtain ⟨ha_no, hb_no⟩ := hboth
    have hnb : ∀ y : V, ¬ SetDominatesVertex G D' y → ∃ d ∈ U, G.Adj d y ∧ y ≠ x := by
      intro y hyno
      obtain ⟨d, hdD, hdom⟩ := hDdom y
      have hdU : d ∈ U := by
        by_contra hdnU
        exact hyno ⟨d, mem_insert_of_mem (mem_sdiff.mpr ⟨hdD, hdnU⟩), hdom⟩
      rcases hdom with rfl | hdy
      · exact absurd ⟨x, mem_insert_self _ _, Or.inr (mem_filter.mp hdU).2.symm⟩ hyno
      · exact ⟨d, hdU, hdy, fun h => hyno ⟨x, mem_insert_self _ _, Or.inl h.symm⟩⟩
    obtain ⟨d₁, hd₁U, hd₁a, hax⟩ := hnb a ha_no
    obtain ⟨d₂, hd₂U, hd₂b, hbx⟩ := hnb b hb_no
    by_cases h12 : d₁ = d₂
    · subst d₂; exact no_cycle_3 hg hd₁a hadj hd₂b.symm
    · have hanD : a ∉ D := fun h => hDind d₁ (mem_filter.mp hd₁U).1 a h hd₁a
      have hbnD : b ∉ D := fun h => hDind d₂ (mem_filter.mp hd₂U).1 b h hd₂b
      exact no_cycle_5 hg hd₁a hadj hd₂b.symm (mem_filter.mp hd₂U).2 (mem_filter.mp hd₁U).2.symm
        (fun h => hbnD (h ▸ (mem_filter.mp hd₁U).1)) h12
        (fun h => hanD (h ▸ (mem_filter.mp hd₂U).1)) hax hbx
  have hle := wellVeCovered_card_le hwvc hD₀ hD'ind hD've
  have hUsub : U ⊆ D := filter_subset _ D
  have hxnSdiff : x ∉ D \ U := fun h => hxnD (mem_sdiff.mp h).1
  rw [card_insert_of_notMem hxnSdiff, card_sdiff_of_subset hUsub] at hle
  have hUle : U.card ≤ D.card := card_le_card hUsub
  omega

/-- **Corollary 3.6:** Every well-ve-covered graph without isolated vertices and
with `egirth G ≥ 8` admits an efficient dominating set `D` (which is itself a minimal
independent ve-dominating set). -/
lemma corollary_3_6 (hwvc : IsWellVeCovered G) (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u)
    (hg : (8 : ℕ∞) ≤ G.egirth) :
    ∃ D : Finset V, IsEfficientDom G D ∧ IsMinIndepVeDominating G D := by
  obtain ⟨D, hDmin, hDdom⟩ := prop_3_4 hwvc hnoiso hg
  exact ⟨D, lemma_3_5 hwvc hg hDmin hDmin.1 hDdom rfl, hDmin⟩

omit [Fintype V] [DecidableEq V] in
/-- **Lemma 3.7 (part 1):** Each block `N(h)` of an efficient dominating set is independent. -/
lemma lemma_3_7_block_indep (hg : (8 : ℕ∞) ≤ G.egirth) {h u v : V}
    (hu : G.Adj h u) (hv : G.Adj h v) : ¬ G.Adj u v := fun huv =>
  no_cycle_3 hg hu huv hv.symm

omit [Fintype V] in
/-- **Lemma 3.7 (part 2):** Between any two distinct blocks `N(h₁)` and `N(h₂)` of an
efficient dominating set `D`, there is at most one edge. -/
lemma lemma_3_7_at_most_one_edge (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hD : IsEfficientDom G D)
    {h₁ h₂ u₁ u₂ v₁ v₂ : V} (hh₁ : h₁ ∈ D) (hh₂ : h₂ ∈ D) (hne : h₁ ≠ h₂)
    (hu₁ : G.Adj h₁ u₁) (hu₂ : G.Adj h₁ u₂) (hv₁ : G.Adj h₂ v₁) (hv₂ : G.Adj h₂ v₂)
    (he₁ : G.Adj u₁ v₁) (he₂ : G.Adj u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hdisj : ∀ a b : V, G.Adj h₁ a → G.Adj h₂ b → a ≠ b ∧ a ≠ h₂ ∧ b ≠ h₁ := by
    intro a b ha hb
    refine ⟨fun h => hD.2 h₁ hh₁ h₂ hh₂ hne a ⟨Or.inr ha, Or.inr (h ▸ hb)⟩,
      fun h => hD.2 h₁ hh₁ h₂ hh₂ hne h₂ ⟨Or.inr (h ▸ ha), Or.inl rfl⟩,
      fun h => hD.2 h₁ hh₁ h₂ hh₂ hne h₁ ⟨Or.inl rfl, Or.inr (h ▸ hb)⟩⟩
  by_cases hu : u₁ = u₂
  · subst u₂
    refine ⟨rfl, ?_⟩
    by_contra hv
    exact no_cycle_4 hg he₁ hv₁.symm hv₂ he₂.symm (hdisj u₁ v₁ hu₁ hv₁).2.1 hv
  · exfalso
    by_cases hv : v₁ = v₂
    · subst v₂
      exact no_cycle_4 hg hu₁ he₁ he₂.symm hu₂.symm (hdisj u₁ v₁ hu₁ hv₁).2.2.symm hu
    · have hnd : [h₁, u₁, v₁, h₂, v₂, u₂].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨⟨G.ne_of_adj hu₁, (hdisj u₁ v₁ hu₁ hv₁).2.2.symm, hne,
            (hdisj u₂ v₂ hu₂ hv₂).2.2.symm, G.ne_of_adj hu₂⟩,
          ⟨G.ne_of_adj he₁, (hdisj u₁ v₁ hu₁ hv₁).2.1, (hdisj u₁ v₂ hu₁ hv₂).1, hu⟩,
          ⟨G.ne_of_adj hv₁.symm, hv, (hdisj u₂ v₁ hu₂ hv₁).1.symm⟩,
          ⟨G.ne_of_adj hv₂, (hdisj u₂ v₂ hu₂ hv₂).2.1.symm⟩,
          G.ne_of_adj he₂.symm⟩
      exact no_cycle_6 hg hu₁ he₁ hv₁.symm hv₂ he₂.symm hu₂.symm hnd

/-- **Lemma 3.8 of Büyükçolak & Kuenzel (arXiv:2612.08962v1):**
Every efficient dominating set of a well-ve-covered graph `G` with `δ(G) ≥ 2` and
`egirth G ≥ 8` contains a vertex of degree `2`. -/
lemma lemma_3_8 [DecidableRel G.Adj]
    (hwvc : IsWellVeCovered G) (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hD : IsEfficientDom G D) (hDne : D.Nonempty) :
    ∃ r ∈ D, G.degree r = 2 := by
  classical
  have hnoiso : ∀ v : V, ∃ u : V, G.Adj v u := fun v => by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      have := hdeg.trans (G.minDegree_le_degree v); omega
    obtain ⟨u, hu⟩ := card_pos.mp hpos
    exact ⟨u, (G.mem_neighborFinset v u).mp hu⟩
  have hDmin : IsMinIndepVeDominating G D := isEfficientDom_isMinIndepVeDom hD hnoiso
  by_contra hno2
  push Not at hno2
  have hge3 : ∀ d ∈ D, 3 ≤ G.degree d := fun d hd => by
    have h2 := hdeg.trans (G.minDegree_le_degree d)
    have hne := hno2 d hd
    omega
  -- Helper: every non-center vertex u ∈ N(d) has a neighbor outside D (since deg u ≥ 2).
  have hex_H_nb : ∀ d ∈ D, ∀ u : V, G.Adj d u →
      ∃ e ∈ D, e ≠ d ∧ ∃ x : V, G.Adj e x ∧ G.Adj u x := by
    intro d hd u hdu
    have hdu_deg : 2 ≤ (G.neighborFinset u).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg.trans (G.minDegree_le_degree u)
    obtain ⟨x, hxmem, hxd⟩ : ∃ x ∈ G.neighborFinset u, x ≠ d := by
      by_contra hno'; push Not at hno'
      have := card_le_card (show G.neighborFinset u ⊆ {d} from fun y hy => mem_singleton.mpr (hno' y hy))
      simp only [card_singleton] at this; omega
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hxmem
    have hxnD : x ∉ D := fun hxD => hxd (by
      by_contra hne
      exact hD.2 d hd x hxD (Ne.symm hne) u ⟨Or.inr hdu, Or.inr hux.symm⟩)
    obtain ⟨e, heD, hed_dom⟩ := hD.1 x
    have hex : G.Adj e x := hed_dom.resolve_left (fun h => hxnD (h ▸ heD))
    have hed : e ≠ d := fun h => lemma_3_7_block_indep hg hdu (h ▸ hex) hux
    exact ⟨e, heD, hed, x, hex, hux⟩
  -- Pick d ∈ D, two distinct neighbors a, b ∈ N(d), and H-edges a~x (x ∈ N(e)), b~y (y ∈ N(f)).
  obtain ⟨d, hdD⟩ := hDne
  have hd_card : 3 ≤ (G.neighborFinset d).card := by rw [G.card_neighborFinset_eq_degree]; exact hge3 d hdD
  obtain ⟨a, hamem, b, hbmem, hab⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset d).card)
  have hda : G.Adj d a := (G.mem_neighborFinset d a).mp hamem
  have hdb : G.Adj d b := (G.mem_neighborFinset d b).mp hbmem
  obtain ⟨e, heD, hed, x, hex, hax⟩ := hex_H_nb d hdD a hda
  obtain ⟨f, hfD, hfd, y, hfy, hby⟩ := hex_H_nb d hdD b hdb
  have hef : e ≠ f := fun h => by
    subst f
    exact hab (lemma_3_7_at_most_one_edge hg hD hdD heD hed.symm hda hdb hex hfy hax hby).1
  -- Choose z ∈ N(e) \ {x} and w ∈ N(f) \ {y} with ¬ G.Adj z w and ve-dominating any C_e-C_f edge.
  have hex_zw : ∃ z w : V, G.Adj e z ∧ z ≠ x ∧ G.Adj f w ∧ w ≠ y ∧ ¬ G.Adj z w ∧
      (∀ u₁ v₁ : V, G.Adj e u₁ → G.Adj f v₁ → G.Adj u₁ v₁ → u₁ = z ∨ v₁ = w) := by
    have he_card : 3 ≤ (G.neighborFinset e).card := by rw [G.card_neighborFinset_eq_degree]; exact hge3 e heD
    have hf_card : 3 ≤ (G.neighborFinset f).card := by rw [G.card_neighborFinset_eq_degree]; exact hge3 f hfD
    by_cases hcross : ∃ z₀ w₀ : V, G.Adj e z₀ ∧ G.Adj f w₀ ∧ G.Adj z₀ w₀
    · obtain ⟨z₀, w₀, hez₀, hfw₀, hz₀w₀⟩ := hcross
      have hz₀x : z₀ ≠ x := by
        intro hz₀x; subst z₀
        by_cases hw₀y : w₀ = y
        · subst w₀
          exact no_cycle_5 hg hda hax hz₀w₀ hby.symm hdb.symm
            (fun h => hD.2 d hdD e heD hed.symm d ⟨Or.inl rfl, Or.inr (h ▸ hex)⟩)
            (fun h => hD.2 d hdD f hfD hfd.symm d ⟨Or.inl rfl, Or.inr (h ▸ hfy)⟩)
            (fun h => hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h ▸ hfy)⟩)
            hab
            (fun h => hD.2 d hdD e heD hed.symm b ⟨Or.inr hdb, Or.inr (h ▸ hex)⟩)
        · have hnd : [d, a, x, w₀, f, y, b].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            refine ⟨⟨G.ne_of_adj hda, fun h => hD.2 d hdD e heD hed.symm d ⟨Or.inl rfl, Or.inr (h ▸ hex)⟩,
                fun h => hD.2 d hdD f hfD hfd.symm d ⟨Or.inl rfl, Or.inr (h ▸ hfw₀)⟩, hfd.symm,
                fun h => hD.2 d hdD f hfD hfd.symm d ⟨Or.inl rfl, Or.inr (h ▸ hfy)⟩, G.ne_of_adj hdb⟩,
              ⟨G.ne_of_adj hax, fun h => hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h ▸ hfw₀)⟩,
                fun h => hD.2 d hdD f hfD hfd.symm f ⟨Or.inr (h ▸ hda), Or.inl rfl⟩,
                fun h => hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h ▸ hfy)⟩, hab⟩,
              ⟨G.ne_of_adj hz₀w₀, fun h => hD.2 e heD f hfD hef f ⟨Or.inr (h ▸ hex), Or.inl rfl⟩,
                fun h => hD.2 e heD f hfD hef x ⟨Or.inr hex, Or.inr (h ▸ hfy)⟩,
                fun h => hD.2 d hdD e heD hed.symm b ⟨Or.inr hdb, Or.inr (h ▸ hex)⟩⟩,
              ⟨G.ne_of_adj hfw₀.symm, hw₀y, fun h => hD.2 d hdD f hfD hfd.symm b ⟨Or.inr hdb, Or.inr (h ▸ hfw₀)⟩⟩,
              ⟨G.ne_of_adj hfy, fun h => hD.2 d hdD f hfD hfd.symm f ⟨Or.inr (h ▸ hdb), Or.inl rfl⟩⟩,
              G.ne_of_adj hby.symm⟩
          exact no_cycle_7 hg hda hax hz₀w₀ hfw₀.symm hfy hby.symm hdb.symm hnd
      -- Pick w ∈ N(f) \ {y, w₀} (possible since deg f ≥ 3).
      obtain ⟨w, hwmem, hwy, hww₀⟩ : ∃ w ∈ G.neighborFinset f, w ≠ y ∧ w ≠ w₀ := by
        by_contra hno'; push Not at hno'
        have hsub : G.neighborFinset f ⊆ {y, w₀} := fun t ht => by
          rw [mem_insert, mem_singleton]; by_cases hty : t = y
          · exact Or.inl hty
          · exact Or.inr (hno' t ht hty)
        have hle := card_le_card hsub
        have h2 : ({y, w₀} : Finset V).card ≤ 2 := card_le_two
        omega
      have hfw : G.Adj f w := (G.mem_neighborFinset f w).mp hwmem
      have hnot_adj : ¬ G.Adj z₀ w := fun h => hww₀
        (lemma_3_7_at_most_one_edge hg hD heD hfD hef hez₀ hez₀ hfw₀ hfw hz₀w₀ h).2.symm
      refine ⟨z₀, w, hez₀, hz₀x, hfw, hwy, hnot_adj, fun u₁ v₁ hu₁ hv₁ huv => Or.inl ?_⟩
      exact (lemma_3_7_at_most_one_edge hg hD heD hfD hef hu₁ hez₀ hv₁ hfw₀ huv hz₀w₀).1
    · push Not at hcross
      obtain ⟨z, hzmem, hzx⟩ : ∃ z ∈ G.neighborFinset e, z ≠ x := by
        by_contra hno'; push Not at hno'
        have := card_le_card (show G.neighborFinset e ⊆ {x} from fun t ht => mem_singleton.mpr (hno' t ht))
        simp only [card_singleton] at this; omega
      obtain ⟨w, hwmem, hwy⟩ : ∃ w ∈ G.neighborFinset f, w ≠ y := by
        by_contra hno'; push Not at hno'
        have := card_le_card (show G.neighborFinset f ⊆ {y} from fun t ht => mem_singleton.mpr (hno' t ht))
        simp only [card_singleton] at this; omega
      have hez := (G.mem_neighborFinset e z).mp hzmem
      have hfw := (G.mem_neighborFinset f w).mp hwmem
      exact ⟨z, w, hez, hzx, hfw, hwy, hcross z w hez hfw, fun u₁ v₁ hu₁ hv₁ huv => absurd huv (hcross u₁ v₁ hu₁ hv₁)⟩
  obtain ⟨z, w, hez, hzx, hfw, hwy, hzw_not, hcross_cov⟩ := hex_zw
  -- Set T = {a, b, z, w}, S = (D \ {d, e, f}) ∪ T.
  let R : Finset V := {d, e, f}
  let T : Finset V := {a, b, z, w}
  let S : Finset V := (D \ R) ∪ T
  -- Basic non-membership and non-adjacency among {a, b, z, w}.
  have hblock_nD : ∀ c ∈ D, ∀ u : V, G.Adj c u → u ∉ D := fun c hc u hcu huD =>
    isEfficientDom_indep hD c hc u huD hcu
  have huniq_center : ∀ c ∈ D, ∀ u : V, G.Adj c u → ∀ c' ∈ D, G.Adj c' u → c' = c :=
    fun c hc u hcu c' hc' hc'u => by
      by_contra hne
      exact hD.2 c' hc' c hc hne u ⟨Or.inr hc'u, Or.inr hcu⟩
  have hT_no_Dminus : ∀ t ∈ T, ∀ h ∈ D \ R, t ≠ h ∧ ¬ G.Adj h t := by
    intro t ht h hh
    obtain ⟨hhD, hhnR⟩ := mem_sdiff.mp hh
    have hhd : h ≠ d := fun heq => hhnR (by simp [R, heq])
    have hhe : h ≠ e := fun heq => hhnR (by simp [R, heq])
    have hhf : h ≠ f := fun heq => hhnR (by simp [R, heq])
    simp only [T, mem_insert, mem_singleton] at ht
    rcases ht with hta | htb | htz | htw
    · subst t; exact ⟨fun eq => hblock_nD d hdD a hda (eq ▸ hhD), fun adj => hhd (huniq_center d hdD a hda h hhD adj)⟩
    · subst t; exact ⟨fun eq => hblock_nD d hdD b hdb (eq ▸ hhD), fun adj => hhd (huniq_center d hdD b hdb h hhD adj)⟩
    · subst t; exact ⟨fun eq => hblock_nD e heD z hez (eq ▸ hhD), fun adj => hhe (huniq_center e heD z hez h hhD adj)⟩
    · subst t; exact ⟨fun eq => hblock_nD f hfD w hfw (eq ▸ hhD), fun adj => hhf (huniq_center f hfD w hfw h hhD adj)⟩
  have haz_not : ¬ G.Adj a z := fun h => hzx
    (lemma_3_7_at_most_one_edge hg hD hdD heD hed.symm hda hda hex hez hax h).2.symm
  have hbz_not : ¬ G.Adj b z := fun h => hab
    (lemma_3_7_at_most_one_edge hg hD hdD heD hed.symm hda hdb hex hez hax h).1
  have haw_not : ¬ G.Adj a w := fun h => hab
    (lemma_3_7_at_most_one_edge hg hD hdD hfD hfd.symm hda hdb hfw hfy h hby).1
  have hbw_not : ¬ G.Adj b w := fun h => hwy
    (lemma_3_7_at_most_one_edge hg hD hdD hfD hfd.symm hdb hdb hfy hfw hby h).2.symm
  have hab_not : ¬ G.Adj a b := lemma_3_7_block_indep hg hda hdb
  have hTind : IsIndepFinset G T := by
    intro u hu v hv hadj
    simp only [T, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals first
      | exact G.ne_of_adj hadj rfl
      | exact hab_not hadj | exact hab_not hadj.symm
      | exact haz_not hadj | exact haz_not hadj.symm
      | exact haw_not hadj | exact haw_not hadj.symm
      | exact hbz_not hadj | exact hbz_not hadj.symm
      | exact hbw_not hadj | exact hbw_not hadj.symm
      | exact hzw_not hadj | exact hzw_not hadj.symm
  have hSind : IsIndepFinset G S := by
    intro u hu v hv hadj
    rcases mem_union.mp hu with hu1 | hu2 <;> rcases mem_union.mp hv with hv1 | hv2
    · exact isEfficientDom_indep hD u (mem_sdiff.mp hu1).1 v (mem_sdiff.mp hv1).1 hadj
    · exact (hT_no_Dminus v hv2 u hu1).2 hadj
    · exact (hT_no_Dminus u hu2 v hv1).2 hadj.symm
    · exact hTind u hu2 v hv2 hadj
  have hSve : IsVeDominating G S := by
    rw [isVeDominating_iff_compl_indep]
    intro u v hadj
    by_contra hboth; push Not at hboth
    obtain ⟨hu_no, hv_no⟩ := hboth
    have hclass : ∀ q : V, ¬ SetDominatesVertex G S q →
        (G.Adj d q ∧ q ≠ a ∧ q ≠ b) ∨ (G.Adj e q ∧ q ≠ x ∧ q ≠ z) ∨ (G.Adj f q ∧ q ≠ y ∧ q ≠ w) := by
      intro q hqno
      obtain ⟨c, hcD, hdom⟩ := hD.1 q
      have hcR : c ∈ R := by
        by_contra hcnR
        exact hqno ⟨c, mem_union_left _ (mem_sdiff.mpr ⟨hcD, hcnR⟩), hdom⟩
      simp only [R, mem_insert, mem_singleton] at hcR
      rcases hcR with rfl | rfl | rfl
      · rcases hdom with rfl | hcq
        · exact absurd ⟨a, mem_union_right _ (by simp [T]), Or.inr hda.symm⟩ hqno
        · refine Or.inl ⟨hcq, fun h => hqno ⟨a, mem_union_right _ (by simp [T]), Or.inl h.symm⟩,
            fun h => hqno ⟨b, mem_union_right _ (by simp [T]), Or.inl h.symm⟩⟩
      · rcases hdom with rfl | hcq
        · exact absurd ⟨z, mem_union_right _ (by simp [T]), Or.inr hez.symm⟩ hqno
        · refine Or.inr (Or.inl ⟨hcq,
            fun h => hqno ⟨a, mem_union_right _ (by simp [T]), Or.inr (h ▸ hax)⟩,
            fun h => hqno ⟨z, mem_union_right _ (by simp [T]), Or.inl h.symm⟩⟩)
      · rcases hdom with rfl | hcq
        · exact absurd ⟨w, mem_union_right _ (by simp [T]), Or.inr hfw.symm⟩ hqno
        · refine Or.inr (Or.inr ⟨hcq,
            fun h => hqno ⟨b, mem_union_right _ (by simp [T]), Or.inr (h ▸ hby)⟩,
            fun h => hqno ⟨w, mem_union_right _ (by simp [T]), Or.inl h.symm⟩⟩)
    rcases hclass u hu_no with ⟨hdu, hua, hub⟩ | ⟨heu, hux, huz⟩ | ⟨hfu, huy, huw⟩ <;>
      rcases hclass v hv_no with ⟨hdv, hva, hvb⟩ | ⟨hev, hvx, hvz⟩ | ⟨hfv, hvy, hvw⟩
    · exact lemma_3_7_block_indep hg hdu hdv hadj
    · exact hua (lemma_3_7_at_most_one_edge hg hD hdD heD hed.symm hdu hda hev hex hadj hax).1
    · exact hub (lemma_3_7_at_most_one_edge hg hD hdD hfD hfd.symm hdu hdb hfv hfy hadj hby).1
    · exact hva (lemma_3_7_at_most_one_edge hg hD hdD heD hed.symm hdv hda heu hex hadj.symm hax).1
    · exact lemma_3_7_block_indep hg heu hev hadj
    · rcases hcross_cov u v heu hfv hadj with rfl | rfl
      · exact huz rfl
      · exact hvw rfl
    · exact hvb (lemma_3_7_at_most_one_edge hg hD hdD hfD hfd.symm hdv hdb hfu hfy hadj.symm hby).1
    · rcases hcross_cov v u hev hfu hadj.symm with rfl | rfl
      · exact hvz rfl
      · exact huw rfl
    · exact lemma_3_7_block_indep hg hfu hfv hadj
  -- Show S is minimal by exhibiting private edges for z, w, a, b, and every h ∈ D \ R.
  have hxw_not : ¬ G.Adj x w := fun h => by
    have hnd : [d, a, x, w, f, y, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨G.ne_of_adj hda, fun h' => hD.2 d hdD e heD hed.symm d ⟨Or.inl rfl, Or.inr (h' ▸ hex)⟩,
          fun h' => hD.2 d hdD f hfD hfd.symm d ⟨Or.inl rfl, Or.inr (h' ▸ hfw)⟩, hfd.symm,
          fun h' => hD.2 d hdD f hfD hfd.symm d ⟨Or.inl rfl, Or.inr (h' ▸ hfy)⟩, G.ne_of_adj hdb⟩,
        ⟨G.ne_of_adj hax, fun h' => hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h' ▸ hfw)⟩,
          fun h' => hD.2 d hdD f hfD hfd.symm f ⟨Or.inr (h' ▸ hda), Or.inl rfl⟩,
          fun h' => hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h' ▸ hfy)⟩, hab⟩,
        ⟨G.ne_of_adj h, fun h' => hD.2 e heD f hfD hef f ⟨Or.inr (h' ▸ hex), Or.inl rfl⟩,
          fun h' => hD.2 e heD f hfD hef x ⟨Or.inr hex, Or.inr (h' ▸ hfy)⟩,
          fun h' => hD.2 d hdD e heD hed.symm b ⟨Or.inr hdb, Or.inr (h' ▸ hex)⟩⟩,
        ⟨G.ne_of_adj hfw.symm, hwy, fun h' => hD.2 d hdD f hfD hfd.symm b ⟨Or.inr hdb, Or.inr (h' ▸ hfw)⟩⟩,
        ⟨G.ne_of_adj hfy, fun h' => hD.2 d hdD f hfD hfd.symm f ⟨Or.inr (h' ▸ hdb), Or.inl rfl⟩⟩,
        G.ne_of_adj hby.symm⟩
    exact no_cycle_7 hg hda hax h hfw.symm hfy hby.symm hdb.symm hnd
  have hyz_not : ¬ G.Adj y z := fun h => by
    have hnd : [d, b, y, z, e, x, a].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨G.ne_of_adj hdb, fun h' => hD.2 d hdD f hfD hfd.symm d ⟨Or.inl rfl, Or.inr (h' ▸ hfy)⟩,
          fun h' => hD.2 d hdD e heD hed.symm d ⟨Or.inl rfl, Or.inr (h' ▸ hez)⟩, hed.symm,
          fun h' => hD.2 d hdD e heD hed.symm d ⟨Or.inl rfl, Or.inr (h' ▸ hex)⟩, G.ne_of_adj hda⟩,
        ⟨G.ne_of_adj hby, fun h' => hD.2 d hdD e heD hed.symm b ⟨Or.inr hdb, Or.inr (h' ▸ hez)⟩,
          fun h' => hD.2 d hdD e heD hed.symm e ⟨Or.inr (h' ▸ hdb), Or.inl rfl⟩,
          fun h' => hD.2 d hdD e heD hed.symm b ⟨Or.inr hdb, Or.inr (h' ▸ hex)⟩, hab.symm⟩,
        ⟨G.ne_of_adj h, fun h' => hD.2 e heD f hfD hef e ⟨Or.inl rfl, Or.inr (h' ▸ hfy)⟩,
          fun h' => hD.2 e heD f hfD hef x ⟨Or.inr hex, Or.inr (h' ▸ hfy)⟩,
          fun h' => hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h' ▸ hfy)⟩⟩,
        ⟨G.ne_of_adj hez.symm, hzx, fun h' => hD.2 d hdD e heD hed.symm a ⟨Or.inr hda, Or.inr (h' ▸ hez)⟩⟩,
        ⟨G.ne_of_adj hex, fun h' => hD.2 d hdD e heD hed.symm e ⟨Or.inr (h' ▸ hda), Or.inl rfl⟩⟩,
        G.ne_of_adj hax.symm⟩
    exact no_cycle_7 hg hdb hby h hez.symm hex hax.symm hda.symm hnd
  have hSmin : IsMinIndepVeDominating G S := by
    rw [isMinIndepVeDominating_iff_privateEdge hSind hSve]
    intro s hsS
    rcases mem_union.mp hsS with hsDR | hsT
    · -- s = h ∈ D \ R: at most 2 vertices of N(h) have a neighbor in T, while |N(h)| ≥ 3.
      obtain ⟨hhD, hhnR⟩ := mem_sdiff.mp hsDR
      have hhd : s ≠ d := fun eq => hhnR (by simp [R, eq])
      have hhe : s ≠ e := fun eq => hhnR (by simp [R, eq])
      have hhf : s ≠ f := fun eq => hhnR (by simp [R, eq])
      -- Neither {a, z} nor {b, w} can both have neighbors in N(s).
      have haz_nb : ¬ (∃ u₁ u₂ : V, G.Adj s u₁ ∧ G.Adj s u₂ ∧ G.Adj a u₁ ∧ G.Adj z u₂) := by
        rintro ⟨u₁, u₂, hsu₁, hsu₂, hau₁, hzu₂⟩
        by_cases hu12 : u₁ = u₂
        · subst u₂
          exact no_cycle_5 hg hax hex.symm hez hzu₂ hau₁.symm
            (fun h => hD.2 d hdD e heD hed.symm e ⟨Or.inr (h ▸ hda), Or.inl rfl⟩)
            (fun h => hD.2 d hdD e heD hed.symm a ⟨Or.inr hda, Or.inr (h ▸ hez)⟩)
            hzx.symm
            (fun h => hD.2 e heD s hhD hhe.symm x ⟨Or.inr hex, Or.inr (h ▸ hsu₁)⟩)
            (fun h => hD.2 e heD s hhD hhe.symm e ⟨Or.inl rfl, Or.inr (h ▸ hsu₁)⟩)
        · have hnd : [a, x, e, z, u₂, s, u₁].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            refine ⟨⟨G.ne_of_adj hax,
                fun h => hD.2 d hdD e heD hed.symm e ⟨Or.inr (h ▸ hda), Or.inl rfl⟩,
                fun h => hD.2 d hdD e heD hed.symm a ⟨Or.inr hda, Or.inr (h ▸ hez)⟩,
                fun h => hD.2 d hdD s hhD hhd.symm a ⟨Or.inr hda, Or.inr (h ▸ hsu₂)⟩,
                fun h => hD.2 d hdD s hhD hhd.symm s ⟨Or.inr (h ▸ hda), Or.inl rfl⟩,
                G.ne_of_adj hau₁⟩,
              ⟨G.ne_of_adj hex.symm, hzx.symm,
                fun h => hD.2 e heD s hhD hhe.symm x ⟨Or.inr hex, Or.inr (h ▸ hsu₂)⟩,
                fun h => hD.2 e heD s hhD hhe.symm s ⟨Or.inr (h ▸ hex), Or.inl rfl⟩,
                fun h => hD.2 e heD s hhD hhe.symm x ⟨Or.inr hex, Or.inr (h ▸ hsu₁)⟩⟩,
              ⟨G.ne_of_adj hez,
                fun h => hD.2 e heD s hhD hhe.symm e ⟨Or.inl rfl, Or.inr (h ▸ hsu₂)⟩,
                hhe.symm,
                fun h => hD.2 e heD s hhD hhe.symm e ⟨Or.inl rfl, Or.inr (h ▸ hsu₁)⟩⟩,
              ⟨G.ne_of_adj hzu₂,
                fun h => hD.2 e heD s hhD hhe.symm s ⟨Or.inr (h ▸ hez), Or.inl rfl⟩,
                fun h => hD.2 e heD s hhD hhe.symm z ⟨Or.inr hez, Or.inr (h ▸ hsu₁)⟩⟩,
              ⟨G.ne_of_adj hsu₂.symm, Ne.symm hu12⟩,
              G.ne_of_adj hsu₁⟩
          exact no_cycle_7 hg hax hex.symm hez hzu₂ hsu₂.symm hsu₁ hau₁.symm hnd
      have hbw_nb : ¬ (∃ u₁ u₂ : V, G.Adj s u₁ ∧ G.Adj s u₂ ∧ G.Adj b u₁ ∧ G.Adj w u₂) := by
        rintro ⟨u₁, u₂, hsu₁, hsu₂, hbu₁, hwu₂⟩
        by_cases hu12 : u₁ = u₂
        · subst u₂
          exact no_cycle_5 hg hby hfy.symm hfw hwu₂ hbu₁.symm
            (fun h => hD.2 d hdD f hfD hfd.symm f ⟨Or.inr (h ▸ hdb), Or.inl rfl⟩)
            (fun h => hD.2 d hdD f hfD hfd.symm b ⟨Or.inr hdb, Or.inr (h ▸ hfw)⟩)
            hwy.symm
            (fun h => hD.2 f hfD s hhD hhf.symm y ⟨Or.inr hfy, Or.inr (h ▸ hsu₁)⟩)
            (fun h => hD.2 f hfD s hhD hhf.symm f ⟨Or.inl rfl, Or.inr (h ▸ hsu₁)⟩)
        · have hnd : [b, y, f, w, u₂, s, u₁].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            refine ⟨⟨G.ne_of_adj hby,
                fun h => hD.2 d hdD f hfD hfd.symm f ⟨Or.inr (h ▸ hdb), Or.inl rfl⟩,
                fun h => hD.2 d hdD f hfD hfd.symm b ⟨Or.inr hdb, Or.inr (h ▸ hfw)⟩,
                fun h => hD.2 d hdD s hhD hhd.symm b ⟨Or.inr hdb, Or.inr (h ▸ hsu₂)⟩,
                fun h => hD.2 d hdD s hhD hhd.symm s ⟨Or.inr (h ▸ hdb), Or.inl rfl⟩,
                G.ne_of_adj hbu₁⟩,
              ⟨G.ne_of_adj hfy.symm, hwy.symm,
                fun h => hD.2 f hfD s hhD hhf.symm y ⟨Or.inr hfy, Or.inr (h ▸ hsu₂)⟩,
                fun h => hD.2 f hfD s hhD hhf.symm s ⟨Or.inr (h ▸ hfy), Or.inl rfl⟩,
                fun h => hD.2 f hfD s hhD hhf.symm y ⟨Or.inr hfy, Or.inr (h ▸ hsu₁)⟩⟩,
              ⟨G.ne_of_adj hfw,
                fun h => hD.2 f hfD s hhD hhf.symm f ⟨Or.inl rfl, Or.inr (h ▸ hsu₂)⟩,
                hhf.symm,
                fun h => hD.2 f hfD s hhD hhf.symm f ⟨Or.inl rfl, Or.inr (h ▸ hsu₁)⟩⟩,
              ⟨G.ne_of_adj hwu₂,
                fun h => hD.2 f hfD s hhD hhf.symm s ⟨Or.inr (h ▸ hfw), Or.inl rfl⟩,
                fun h => hD.2 f hfD s hhD hhf.symm w ⟨Or.inr hfw, Or.inr (h ▸ hsu₁)⟩⟩,
              ⟨G.ne_of_adj hsu₂.symm, Ne.symm hu12⟩,
              G.ne_of_adj hsu₁⟩
          exact no_cycle_7 hg hby hfy.symm hfw hwu₂ hsu₂.symm hsu₁ hbu₁.symm hnd
      -- Count vertices of N(s) adjacent to T: at most 2, so some u ∈ N(s) has no neighbor in T.
      have hex_u : ∃ u ∈ G.neighborFinset s, ∀ t ∈ T, ¬ G.Adj t u := by
        let hit := (G.neighborFinset s).filter (fun u => ∃ t ∈ T, G.Adj t u)
        have hhit_le2 : hit.card ≤ 2 := by
          by_contra hgt
          have hge3_hit : 3 ≤ hit.card := by omega
          obtain ⟨u₁, hu₁, rest₁, hrest₁, hu₁n⟩ : ∃ u₁ ∈ hit, ∃ rest₁ : Finset V,
              rest₁ = hit.erase u₁ ∧ 2 ≤ rest₁.card := by
            obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < hit.card)
            exact ⟨u₁, hu₁, hit.erase u₁, rfl, by rw [card_erase_of_mem hu₁]; omega⟩
          obtain ⟨u₂, hu₂, u₃, hu₃, hu23⟩ := one_lt_card.mp (by omega : 1 < rest₁.card)
          rw [hrest₁] at hu₂ hu₃
          have hu12 : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
          have hu13 : u₁ ≠ u₃ := (mem_erase.mp hu₃).1.symm
          have hu₂m := mem_of_mem_erase hu₂
          have hu₃m := mem_of_mem_erase hu₃
          obtain ⟨hs₁, t₁, ht₁, htu₁⟩ := mem_filter.mp hu₁
          obtain ⟨hs₂, t₂, ht₂, htu₂⟩ := mem_filter.mp hu₂m
          obtain ⟨hs₃, t₃, ht₃, htu₃⟩ := mem_filter.mp hu₃m
          have ha₁ := (G.mem_neighborFinset s u₁).mp hs₁
          have ha₂ := (G.mem_neighborFinset s u₂).mp hs₂
          have ha₃ := (G.mem_neighborFinset s u₃).mp hs₃
          -- Assign each t_i to its center in {d, e, f}; by Lemma 3.7 at most one hit per center,
          -- so the 3 hits come from {d, e, f} = all three!
          have hcenter : ∀ x y : V, ∀ tx ty : V, x ≠ y → G.Adj s x → G.Adj s y →
              tx ∈ T → ty ∈ T → G.Adj tx x → G.Adj ty y →
              ((tx = a ∨ tx = b) → ¬ (ty = a ∨ ty = b)) ∧
              (tx = z → ty ≠ z) ∧ (tx = w → ty ≠ w) := by
            intro x y tx ty hxy hsx hsy _ _ htx hty
            refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
            · have hdx : G.Adj d tx := by rcases h1 with rfl | rfl <;> assumption
              have hdy : G.Adj d ty := by rcases h2 with rfl | rfl <;> assumption
              exact hxy (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hdx hdy hsx hsy htx hty).2
            · subst tx; subst ty
              exact hxy (lemma_3_7_at_most_one_edge hg hD heD hhD hhe.symm hez hez hsx hsy htx hty).2
            · subst tx; subst ty
              exact hxy (lemma_3_7_at_most_one_edge hg hD hfD hhD hhf.symm hfw hfw hsx hsy htx hty).2
          have hc12 := hcenter u₁ u₂ t₁ t₂ hu12 ha₁ ha₂ ht₁ ht₂ htu₁ htu₂
          have hc13 := hcenter u₁ u₃ t₁ t₃ hu13 ha₁ ha₃ ht₁ ht₃ htu₁ htu₃
          have hc23 := hcenter u₂ u₃ t₂ t₃ hu23 ha₂ ha₃ ht₂ ht₃ htu₂ htu₃
          simp only [T, mem_insert, mem_singleton] at ht₁ ht₂ ht₃
          rcases ht₁ with rfl | rfl | rfl | rfl <;>
            rcases ht₂ with rfl | rfl | rfl | rfl <;>
            rcases ht₃ with rfl | rfl | rfl | rfl
          all_goals first
            | exact absurd (Or.inl rfl) (hc12.1 (Or.inl rfl))
            | exact absurd (Or.inr rfl) (hc12.1 (Or.inl rfl))
            | exact absurd (Or.inl rfl) (hc12.1 (Or.inr rfl))
            | exact absurd (Or.inr rfl) (hc12.1 (Or.inr rfl))
            | exact absurd (Or.inl rfl) (hc13.1 (Or.inl rfl))
            | exact absurd (Or.inr rfl) (hc13.1 (Or.inl rfl))
            | exact absurd (Or.inl rfl) (hc13.1 (Or.inr rfl))
            | exact absurd (Or.inr rfl) (hc13.1 (Or.inr rfl))
            | exact absurd (Or.inl rfl) (hc23.1 (Or.inl rfl))
            | exact absurd (Or.inr rfl) (hc23.1 (Or.inl rfl))
            | exact absurd (Or.inl rfl) (hc23.1 (Or.inr rfl))
            | exact absurd (Or.inr rfl) (hc23.1 (Or.inr rfl))
            | exact hc12.2.1 rfl rfl | exact hc13.2.1 rfl rfl | exact hc23.2.1 rfl rfl
            | exact hc12.2.2 rfl rfl | exact hc13.2.2 rfl rfl | exact hc23.2.2 rfl rfl
            | exact haz_nb ⟨u₁, u₂, ha₁, ha₂, htu₁, htu₂⟩
            | exact haz_nb ⟨u₁, u₃, ha₁, ha₃, htu₁, htu₃⟩
            | exact haz_nb ⟨u₂, u₁, ha₂, ha₁, htu₂, htu₁⟩
            | exact haz_nb ⟨u₂, u₃, ha₂, ha₃, htu₂, htu₃⟩
            | exact haz_nb ⟨u₃, u₁, ha₃, ha₁, htu₃, htu₁⟩
            | exact haz_nb ⟨u₃, u₂, ha₃, ha₂, htu₃, htu₂⟩
            | exact hbw_nb ⟨u₁, u₂, ha₁, ha₂, htu₁, htu₂⟩
            | exact hbw_nb ⟨u₁, u₃, ha₁, ha₃, htu₁, htu₃⟩
            | exact hbw_nb ⟨u₂, u₁, ha₂, ha₁, htu₂, htu₁⟩
            | exact hbw_nb ⟨u₂, u₃, ha₂, ha₃, htu₂, htu₃⟩
            | exact hbw_nb ⟨u₃, u₁, ha₃, ha₁, htu₃, htu₁⟩
            | exact hbw_nb ⟨u₃, u₂, ha₃, ha₂, htu₃, htu₂⟩
        have hs_ge3 : 3 ≤ (G.neighborFinset s).card := by
          rw [G.card_neighborFinset_eq_degree]; exact hge3 s hhD
        have hss : hit ⊂ G.neighborFinset s := Finset.ssubset_iff_subset_ne.mpr
          ⟨filter_subset _ _, fun h => by rw [h] at hhit_le2; omega⟩
        obtain ⟨u, huNs, hunHit⟩ := exists_of_ssubset hss
        refine ⟨u, huNs, fun t ht htu => hunHit (mem_filter.mpr ⟨huNs, t, ht, htu⟩)⟩
      obtain ⟨u, huNs, hunoT⟩ := hex_u
      have hsu : G.Adj s u := (G.mem_neighborFinset s u).mp huNs
      refine ⟨s, u, hsu, hsS, Or.inl rfl, fun d' hd'S hve' => ?_⟩
      rcases mem_union.mp hd'S with hd'DR | hd'T
      · obtain ⟨hd'D, _⟩ := mem_sdiff.mp hd'DR
        rw [veDominatesEdge_iff_dom] at hve'
        rcases hve' with (hd's | h1) | (hd'u | h2)
        · exact hd's
        · exact absurd h1 (isEfficientDom_indep hD d' hd'D s hhD)
        · subst d'; exact absurd hd'D (hblock_nD s hhD u hsu)
        · exact huniq_center s hhD u hsu d' hd'D h2
      · exfalso
        rw [veDominatesEdge_iff_dom] at hve'
        rcases hve' with (hd's | h1) | (hd'u | h2)
        · subst d'; exact (hT_no_Dminus s hd'T s hsDR).1 rfl
        · exact (hT_no_Dminus d' hd'T s hsDR).2 h1.symm
        · subst d'
          simp only [T, mem_insert, mem_singleton] at hd'T
          rcases hd'T with hua | hub | huz | huw
          · subst u; exact hhd (huniq_center d hdD a hda s hhD hsu)
          · subst u; exact hhd (huniq_center d hdD b hdb s hhD hsu)
          · subst u; exact hhe (huniq_center e heD z hez s hhD hsu)
          · subst u; exact hhf (huniq_center f hfD w hfw s hhD hsu)
        · exact hunoT d' hd'T h2
    · -- s ∈ T = {a, b, z, w}: private edges ax, by, ez, fw.
      simp only [T, mem_insert, mem_singleton] at hsT
      rcases hsT with hsa | hsb | hsz | hsw
      · -- a: private edge a ~ x
        subst s
        refine ⟨a, x, hax, hsS, Or.inl rfl, fun d' hd'S hve' => ?_⟩
        rcases mem_union.mp hd'S with hd'DR | hd'T
        · exfalso
          obtain ⟨hd'D, hd'nR⟩ := mem_sdiff.mp hd'DR
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hve' with (hd'a | h1) | (hd'x | h2)
          · subst d'; exact hblock_nD d hdD a hda hd'D
          · exact hd'nR (by simp [R, huniq_center d hdD a hda d' hd'D h1])
          · subst d'; exact hblock_nD e heD x hex hd'D
          · exact hd'nR (by simp [R, huniq_center e heD x hex d' hd'D h2])
        · simp only [T, mem_insert, mem_singleton] at hd'T
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hd'T with hd'a | hd'b | hd'z | hd'w
          · exact hd'a
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hab h1.symm
            · exact hab_not h1.symm
            · exact hD.2 d hdD e heD hed.symm b ⟨Or.inr hdb, Or.inr (h2 ▸ hex)⟩
            · exact hab (lemma_3_7_at_most_one_edge hg hD hdD heD hed.symm hda hdb hex hex hax h2).1
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hD.2 d hdD e heD hed.symm a ⟨Or.inr hda, Or.inr (h1 ▸ hez)⟩
            · exact haz_not h1.symm
            · exact hzx h2
            · exact lemma_3_7_block_indep hg hez hex h2
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h1 ▸ hfw)⟩
            · exact haw_not h1.symm
            · exact hD.2 e heD f hfD hef x ⟨Or.inr hex, Or.inr (h2 ▸ hfw)⟩
            · exact hxw_not h2.symm
      · -- b: private edge b ~ y
        subst s
        refine ⟨b, y, hby, hsS, Or.inl rfl, fun d' hd'S hve' => ?_⟩
        rcases mem_union.mp hd'S with hd'DR | hd'T
        · exfalso
          obtain ⟨hd'D, hd'nR⟩ := mem_sdiff.mp hd'DR
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hve' with (hd'b | h1) | (hd'y | h2)
          · subst d'; exact hblock_nD d hdD b hdb hd'D
          · exact hd'nR (by simp [R, huniq_center d hdD b hdb d' hd'D h1])
          · subst d'; exact hblock_nD f hfD y hfy hd'D
          · exact hd'nR (by simp [R, huniq_center f hfD y hfy d' hd'D h2])
        · simp only [T, mem_insert, mem_singleton] at hd'T
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hd'T with hd'a | hd'b | hd'z | hd'w
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hab h1
            · exact hab_not h1
            · exact hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h2 ▸ hfy)⟩
            · exact hab (lemma_3_7_at_most_one_edge hg hD hdD hfD hfd.symm hda hdb hfy hfy h2 hby).1
          · exact hd'b
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hD.2 d hdD e heD hed.symm b ⟨Or.inr hdb, Or.inr (h1 ▸ hez)⟩
            · exact hbz_not h1.symm
            · exact hD.2 e heD f hfD hef y ⟨Or.inr (h2 ▸ hez), Or.inr hfy⟩
            · exact hyz_not h2.symm
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hD.2 d hdD f hfD hfd.symm b ⟨Or.inr hdb, Or.inr (h1 ▸ hfw)⟩
            · exact hbw_not h1.symm
            · exact hwy h2
            · exact lemma_3_7_block_indep hg hfw hfy h2
      · -- z: private edge e ~ z
        subst s
        refine ⟨e, z, hez, hsS, Or.inr (Or.inr (Or.inl rfl)), fun d' hd'S hve' => ?_⟩
        rcases mem_union.mp hd'S with hd'DR | hd'T
        · exfalso
          obtain ⟨hd'D, hd'nR⟩ := mem_sdiff.mp hd'DR
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hve' with (hd'e | h1) | (hd'z | h2)
          · subst d'; exact hd'nR (by simp [R])
          · exact isEfficientDom_indep hD d' hd'D e heD h1
          · subst d'; exact hblock_nD e heD z hez hd'D
          · exact hd'nR (by simp [R, huniq_center e heD z hez d' hd'D h2])
        · simp only [T, mem_insert, mem_singleton] at hd'T
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hd'T with hd'a | hd'b | hd'z | hd'w
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hblock_nD d hdD a hda (h1 ▸ heD)
            · exact hed (huniq_center d hdD a hda e heD h1.symm)
            · exact hD.2 d hdD e heD hed.symm a ⟨Or.inr hda, Or.inr (h2 ▸ hez)⟩
            · exact haz_not h2
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hblock_nD d hdD b hdb (h1 ▸ heD)
            · exact hed (huniq_center d hdD b hdb e heD h1.symm)
            · exact hD.2 d hdD e heD hed.symm b ⟨Or.inr hdb, Or.inr (h2 ▸ hez)⟩
            · exact hbz_not h2
          · exact hd'z
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hblock_nD f hfD w hfw (h1 ▸ heD)
            · exact hef (huniq_center f hfD w hfw e heD h1.symm)
            · exact hD.2 e heD f hfD hef z ⟨Or.inr hez, Or.inr (h2 ▸ hfw)⟩
            · exact hzw_not h2.symm
      · -- w: private edge f ~ w
        subst s
        refine ⟨f, w, hfw, hsS, Or.inr (Or.inr (Or.inl rfl)), fun d' hd'S hve' => ?_⟩
        rcases mem_union.mp hd'S with hd'DR | hd'T
        · exfalso
          obtain ⟨hd'D, hd'nR⟩ := mem_sdiff.mp hd'DR
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hve' with (hd'f | h1) | (hd'w | h2)
          · subst d'; exact hd'nR (by simp [R])
          · exact isEfficientDom_indep hD d' hd'D f hfD h1
          · subst d'; exact hblock_nD f hfD w hfw hd'D
          · exact hd'nR (by simp [R, huniq_center f hfD w hfw d' hd'D h2])
        · simp only [T, mem_insert, mem_singleton] at hd'T
          rw [veDominatesEdge_iff_dom] at hve'
          rcases hd'T with hd'a | hd'b | hd'z | hd'w
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hblock_nD d hdD a hda (h1 ▸ hfD)
            · exact hfd (huniq_center d hdD a hda f hfD h1.symm)
            · exact hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h2 ▸ hfw)⟩
            · exact haw_not h2
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hblock_nD d hdD b hdb (h1 ▸ hfD)
            · exact hfd (huniq_center d hdD b hdb f hfD h1.symm)
            · exact hD.2 d hdD f hfD hfd.symm b ⟨Or.inr hdb, Or.inr (h2 ▸ hfw)⟩
            · exact hbw_not h2
          · subst d'; exfalso
            rcases hve' with (h1 | h1) | (h2 | h2)
            · exact hblock_nD e heD z hez (h1 ▸ hfD)
            · exact hef.symm (huniq_center e heD z hez f hfD h1.symm)
            · exact hD.2 e heD f hfD hef w ⟨Or.inr (h2 ▸ hez), Or.inr hfw⟩
            · exact hzw_not h2
          · exact hd'w
  -- Count |S| = |D| - 3 + 4 = |D| + 1, contradicting hwvc!
  have hRsub : R ⊆ D := by
    intro q hq; simp only [R, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hRcard : R.card = 3 := by
    have h1 : d ∉ ({e, f} : Finset V) := by simp [hed.symm, hfd.symm]
    have h2 : e ∉ ({f} : Finset V) := by simp [hef]
    simp [R, card_insert_of_notMem h1, card_insert_of_notMem h2]
  have hTcard : T.card = 4 := by
    have haz : a ≠ z := fun h => hD.2 d hdD e heD hed.symm a ⟨Or.inr hda, Or.inr (h ▸ hez)⟩
    have haw : a ≠ w := fun h => hD.2 d hdD f hfD hfd.symm a ⟨Or.inr hda, Or.inr (h ▸ hfw)⟩
    have hbz : b ≠ z := fun h => hD.2 d hdD e heD hed.symm b ⟨Or.inr hdb, Or.inr (h ▸ hez)⟩
    have hbw : b ≠ w := fun h => hD.2 d hdD f hfD hfd.symm b ⟨Or.inr hdb, Or.inr (h ▸ hfw)⟩
    have hzw : z ≠ w := fun h => hD.2 e heD f hfD hef z ⟨Or.inr hez, Or.inr (h ▸ hfw)⟩
    have h1 : a ∉ ({b, z, w} : Finset V) := by simp [hab, haz, haw]
    have h2 : b ∉ ({z, w} : Finset V) := by simp [hbz, hbw]
    have h3 : z ∉ ({w} : Finset V) := by simp [hzw]
    simp [T, card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3]
  have hdisjST : Disjoint (D \ R) T := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (hT_no_Dminus q hq2 q hq1).1 rfl
  have hScard : S.card = D.card + 1 := by
    rw [card_union_of_disjoint hdisjST, card_sdiff_of_subset hRsub, hRcard, hTcard]
    have hD3 : 3 ≤ D.card := by rw [← hRcard]; exact card_le_card hRsub
    omega
  have heq := hwvc S D hSmin hDmin
  omega

end EfficientDomination

/-! ### Section 4: Existence of a 9-Cycle with Two Degree-2 Centers (Girth-8 Matching & Lemma 4.2) -/

section NineCycleExistence

/-- A simple path (nodup list) with respect to a relation `R` inside a finite vertex set `U`. -/
private def IsRPath {V : Type*} (U : Finset V) (R : V → V → Prop) (L : List V) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∈ U) ∧ ∀ i : ℕ, (hi : i + 1 < L.length) → R L[i] L[i + 1]

/-- Any finite nonempty graph (given by a symmetric irreflexive relation `R` on `U`) in which
every vertex has at least two `R`-neighbors in `U` contains a simple cycle of length `≥ 3`. -/
private lemma exists_cycle_of_min_deg_two {V : Type*} [DecidableEq V]
    {U : Finset V} {R : V → V → Prop}
    (hU : U.Nonempty) (hirr : ∀ x, ¬ R x x)
    (hdeg2 : ∀ u ∈ U, ∃ v₁ ∈ U, ∃ v₂ ∈ U, v₁ ≠ v₂ ∧ R u v₁ ∧ R u v₂) :
    ∃ C : List V, 3 ≤ C.length ∧ C.Nodup ∧ (∀ x ∈ C, x ∈ U) ∧
      ∀ i : ℕ, (hi : i < C.length) →
        R C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
  classical
  have hlen_le : ∀ L : List V, IsRPath U R L → L.length ≤ U.card := by
    intro L ⟨hnd, hmem, _⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact card_le_card (fun x hx => hmem x (List.mem_toFinset.mp hx))
  let lens : Finset ℕ := (Finset.range (U.card + 1)).filter (fun k => ∃ L : List V, IsRPath U R L ∧ L.length = k)
  obtain ⟨u₀, hu₀⟩ := hU
  have h1_mem : 1 ∈ lens := by
    refine mem_filter.mpr ⟨Finset.mem_range.mpr (by have := card_pos.mpr ⟨u₀, hu₀⟩; omega),
      [u₀], ⟨List.nodup_singleton u₀, by simp [hu₀], fun i hi => by simp at hi⟩, rfl⟩
  let m := lens.max' ⟨1, h1_mem⟩
  have hm_mem : m ∈ lens := Finset.max'_mem lens ⟨1, h1_mem⟩
  have hm_ge1 : 1 ≤ m := Finset.le_max' lens 1 h1_mem
  obtain ⟨_, L, hLpath, hLlen⟩ := mem_filter.mp hm_mem
  obtain ⟨hLnd, hLmem, hLadj⟩ := hLpath
  -- Any R-neighbor in U of the last vertex of L must already lie in L (by maximality of m).
  have hlast_mem : L[m - 1]'(by omega) ∈ U := hLmem _ (List.getElem_mem _)
  have hnb_in_L : ∀ x ∈ U, R (L[m - 1]'(by omega)) x → x ∈ L := by
    intro x hxU hRx
    by_contra hxnL
    let L' := L ++ [x]
    have hL'path : IsRPath U R L' := by
      refine ⟨List.nodup_append.mpr ⟨hLnd, List.nodup_singleton x, fun a ha b hb hab => ?_⟩,
        fun y hy => by
          rcases List.mem_append.mp hy with hyL | hyx
          · exact hLmem y hyL
          · exact (List.mem_singleton.mp hyx) ▸ hxU,
        fun i hi => ?_⟩
      · exact hxnL (List.mem_singleton.mp hb ▸ hab ▸ ha)
      · have hL'len : L'.length = m + 1 := by simp [L', hLlen]
        by_cases hilt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
          exact hLadj i hilt
        · have hi_eq : i = m - 1 := by omega
          have hi1_eq : i + 1 = L.length := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [hi1_eq, Nat.sub_self, List.getElem_cons_zero]
          simpa [hi_eq] using hRx
    have hL'len : L'.length = m + 1 := by simp [L', hLlen]
    have hleU : m + 1 ≤ U.card := hL'len ▸ hlen_le L' hL'path
    have hm1_mem : m + 1 ∈ lens := mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), L', hL'path, hL'len⟩
    have := Finset.le_max' lens (m + 1) hm1_mem
    omega
  -- Therefore m ≥ 3 (actually m ≥ 2 suffices to form L[m - 2], and in fact m ≥ 3 since L[m-1] has 2 distinct neighbors in L).
  obtain ⟨v₁, hv₁U, v₂, hv₂U, hv12, hRv₁, hRv₂⟩ := hdeg2 _ hlast_mem
  have hv₁L : v₁ ∈ L := hnb_in_L v₁ hv₁U hRv₁
  have hv₂L : v₂ ∈ L := hnb_in_L v₂ hv₂U hRv₂
  obtain ⟨j₁, hj₁lt, hj₁eq⟩ := List.mem_iff_getElem.mp hv₁L
  obtain ⟨j₂, hj₂lt, hj₂eq⟩ := List.mem_iff_getElem.mp hv₂L
  have hj₁ne : j₁ ≠ m - 1 := fun h => hirr _ (by simpa [← hj₁eq, h] using hRv₁)
  have hj₂ne : j₂ ≠ m - 1 := fun h => hirr _ (by simpa [← hj₂eq, h] using hRv₂)
  have hj12 : j₁ ≠ j₂ := fun h => hv12 (by subst h; rw [← hj₁eq, ← hj₂eq])
  -- Pick j ∈ {j₁, j₂} with j + 2 < m (since j₁, j₂ < m - 1 and j₁ ≠ j₂, the smaller one has j ≤ m - 3!).
  have hex_j : ∃ j : ℕ, ∃ hjlt : j < L.length, j + 2 < m ∧ R (L[m - 1]'(by omega)) L[j] := by
    by_cases hlt : j₁ < j₂
    · exact ⟨j₁, hj₁lt, by omega, hj₁eq.symm ▸ hRv₁⟩
    · exact ⟨j₂, hj₂lt, by omega, hj₂eq.symm ▸ hRv₂⟩
  obtain ⟨j, hjlt, hj2lt, hRlast_j⟩ := hex_j
  let C := L.drop j
  have hClen : C.length = m - j := by simp [C, hLlen]
  refine ⟨C, by omega, hLnd.sublist (List.drop_sublist j L),
    fun x hx => hLmem x (List.mem_of_mem_drop hx), fun i hi => ?_⟩
  by_cases hi1 : i + 1 < C.length
  · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi1
    simp only [hmod, C, List.getElem_drop]
    have hidx : j + i + 1 < L.length := by omega
    simpa [Nat.add_assoc] using hLadj (j + i) hidx
  · have hi_eq : i + 1 = C.length := by omega
    have hmod : (i + 1) % C.length = 0 := by rw [hi_eq, Nat.mod_self]
    simp only [hmod, C, List.getElem_drop, Nat.add_zero]
    have hji : j + i = m - 1 := by omega
    simpa [hji] using hRlast_j

section Transversal

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Two distinct blocks `w₁, w₂ ∈ U` are adjacent in the quotient graph `Q_U` if there is an edge
between `Y w₁` and `Y w₂`. -/
private def BlockAdj (G : SimpleGraph V) (U : Finset V) (Y : V → Finset V) (w₁ w₂ : V) : Prop :=
  w₁ ∈ U ∧ w₂ ∈ U ∧ w₁ ≠ w₂ ∧ ∃ y₁ ∈ Y w₁, ∃ y₂ ∈ Y w₂, G.Adj y₁ y₂

/-- A block `w ∈ U` has an isolated child in `F_U` if some `y ∈ Y w` has no neighbor in `Y_U`. -/
private def HasIsoChild (G : SimpleGraph V) (U : Finset V) (Y : V → Finset V) (w : V) : Prop :=
  ∃ y ∈ Y w, ∀ w' ∈ U, ∀ y' ∈ Y w', ¬ G.Adj y y'

/-- A block `w ∈ U` has degree `≥ 2` in `Q_U`. -/
private def HasDegGe2 (G : SimpleGraph V) (U : Finset V) (Y : V → Finset V) (w : V) : Prop :=
  ∃ w₁ ∈ U, ∃ w₂ ∈ U, w₁ ≠ w₂ ∧ BlockAdj G U Y w w₁ ∧ BlockAdj G U Y w w₂

/-- **Simplified Lemma 4.2 (independent child transversal):**
If `F_U` (induced on `⋃_{w ∈ U} Y w`) is a matching on pairwise disjoint independent blocks `Y w`,
and every `w ∈ U` either has an isolated child in `F_U` or has degree `≥ 2` in the quotient
graph `Q_U`, then there is an independent transversal picking one child `f w ∈ Y w` per `w ∈ U`. -/
private lemma indep_transversal_of_iso_or_deg2
    {Y : V → Finset V}
    (n : ℕ) :
    ∀ U : Finset V, U.card ≤ n →
      (∀ w₁ ∈ U, ∀ w₂ ∈ U, w₁ ≠ w₂ → Disjoint (Y w₁) (Y w₂)) →
      (∀ w ∈ U, IsIndepFinset G (Y w)) →
      (∀ w₁ ∈ U, ∀ w₂ ∈ U, ∀ w₃ ∈ U, ∀ y ∈ Y w₁, ∀ y₂ ∈ Y w₂, ∀ y₃ ∈ Y w₃,
        G.Adj y y₂ → G.Adj y y₃ → y₂ = y₃) →
      (∀ w ∈ U, HasIsoChild G U Y w ∨ HasDegGe2 G U Y w) →
      ∃ f : V → V, (∀ w ∈ U, f w ∈ Y w) ∧
        (∀ w₁ ∈ U, ∀ w₂ ∈ U, ¬ G.Adj (f w₁) (f w₂)) := by
  classical
  induction n with
  | zero =>
    intro U hcard _ _ _ _
    have hU : U = ∅ := card_eq_zero.mp (by omega)
    exact ⟨id, fun w hw => absurd hw (by simp [hU]), fun w₁ hw₁ => absurd hw₁ (by simp [hU])⟩
  | succ n ih =>
    intro U hcard hdisj hind hmatch hcond
    by_cases hUempty : U = ∅
    · exact ⟨id, fun w hw => absurd hw (by simp [hUempty]), fun w₁ hw₁ => absurd hw₁ (by simp [hUempty])⟩
    have hUne : U.Nonempty := nonempty_iff_ne_empty.mpr hUempty
    -- Helper: if w ∈ U has a BlockAdj neighbor u ∈ U \ U', then w has an isolated child in U'.
    have hiso_from_removed : ∀ (U' : Finset V), U' ⊆ U → ∀ w ∈ U', ∀ u ∈ U, u ∉ U' →
        BlockAdj G U Y w u → HasIsoChild G U' Y w := by
      intro U' hU'sub w hwU' u huU hunU' ⟨_, _, hwu, y, hyY, yu, hyuY, hyyu⟩
      refine ⟨y, hyY, fun w' hw'U' y' hy'Y hyy' => ?_⟩
      have heq : y' = yu := hmatch w (hU'sub hwU') w' (hU'sub hw'U') u huU y hyY y' hy'Y yu hyuY hyy' hyyu
      have hw'ne : w' ≠ u := fun h => hunU' (h ▸ hw'U')
      exact Finset.disjoint_left.mp (hdisj w' (hU'sub hw'U') u huU hw'ne) hy'Y (heq ▸ hyuY)
    by_cases hex_iso : ∃ u ∈ U, HasIsoChild G U Y u
    · -- Case 1: some u ∈ U has an isolated child y₀ ∈ Y u. Remove u and apply IH.
      obtain ⟨u, huU, y₀, hy₀Y, hy₀iso⟩ := hex_iso
      let U' := U.erase u
      have hU'sub : U' ⊆ U := erase_subset u U
      have hU'card : U'.card ≤ n := by rw [card_erase_of_mem huU]; omega
      have hU'cond : ∀ w ∈ U', HasIsoChild G U' Y w ∨ HasDegGe2 G U' Y w := by
        intro w hwU'
        have hwU := hU'sub hwU'
        rcases hcond w hwU with ⟨y, hyY, hyiso⟩ | ⟨w₁, hw₁U, w₂, hw₂U, h12, hba1, hba2⟩
        · exact Or.inl ⟨y, hyY, fun w' hw' => hyiso w' (hU'sub hw')⟩
        · by_cases h1u : w₁ = u
          · subst w₁; exact Or.inl (hiso_from_removed U' hU'sub w hwU' u huU (notMem_erase u U) hba1)
          · by_cases h2u : w₂ = u
            · subst w₂; exact Or.inl (hiso_from_removed U' hU'sub w hwU' u huU (notMem_erase u U) hba2)
            · refine Or.inr ⟨w₁, mem_erase.mpr ⟨h1u, hw₁U⟩, w₂, mem_erase.mpr ⟨h2u, hw₂U⟩, h12,
                ⟨hwU', mem_erase.mpr ⟨h1u, hw₁U⟩, hba1.2.2⟩,
                ⟨hwU', mem_erase.mpr ⟨h2u, hw₂U⟩, hba2.2.2⟩⟩
      obtain ⟨f', hf'mem, hf'ind⟩ := ih U' hU'card
        (fun w₁ hw₁ w₂ hw₂ => hdisj w₁ (hU'sub hw₁) w₂ (hU'sub hw₂))
        (fun w hw => hind w (hU'sub hw))
        (fun w₁ hw₁ w₂ hw₂ w₃ hw₃ => hmatch w₁ (hU'sub hw₁) w₂ (hU'sub hw₂) w₃ (hU'sub hw₃))
        hU'cond
      refine ⟨fun w => if w = u then y₀ else f' w, fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ hadj => ?_⟩
      · by_cases hwu : w = u
        · subst w; simpa using hy₀Y
        · simpa [hwu] using hf'mem w (mem_erase.mpr ⟨hwu, hw⟩)
      · by_cases h1u : w₁ = u <;> by_cases h2u : w₂ = u
        · subst w₁; subst w₂; simp only [ite_true] at hadj; exact G.ne_of_adj hadj rfl
        · subst w₁; simp only [h2u, ↓reduceIte] at hadj
          exact hy₀iso w₂ hw₂ (f' w₂) (hf'mem w₂ (mem_erase.mpr ⟨h2u, hw₂⟩)) hadj
        · subst w₂; simp only [h1u, ↓reduceIte] at hadj
          exact hy₀iso w₁ hw₁ (f' w₁) (hf'mem w₁ (mem_erase.mpr ⟨h1u, hw₁⟩)) hadj.symm
        · simp only [h1u, h2u, ↓reduceIte] at hadj
          exact hf'ind w₁ (mem_erase.mpr ⟨h1u, hw₁⟩) w₂ (mem_erase.mpr ⟨h2u, hw₂⟩) hadj
    · -- Case 2: no u ∈ U has an isolated child, so every u ∈ U has deg ≥ 2 in Q_U. Find a cycle C!
      push Not at hex_iso
      have hall2 : ∀ u ∈ U, ∃ w₁ ∈ U, ∃ w₂ ∈ U, w₁ ≠ w₂ ∧ BlockAdj G U Y u w₁ ∧ BlockAdj G U Y u w₂ :=
        fun u hu => (hcond u hu).resolve_left (hex_iso u hu)
      obtain ⟨C, hC3, hCnd, hCmem, hCadj⟩ :=
        exists_cycle_of_min_deg_two hUne (fun x h => h.2.2.1 rfl) hall2
      -- For each index i < C.length, pick the edge cL i ~ cR i between Y C[i] and Y C[(i+1)%len].
      have hchoose_edge : ∀ i : Fin C.length,
          ∃ p : V × V, p.1 ∈ Y C[i.val] ∧ p.2 ∈ Y (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∧ G.Adj p.1 p.2 := by
        intro i
        obtain ⟨_, _, _, y₁, hy₁, y₂, hy₂, hadj⟩ := hCadj i.val i.isLt
        exact ⟨(y₁, y₂), hy₁, hy₂, hadj⟩
      choose cPair hcPair using hchoose_edge
      let cL : Fin C.length → V := fun i => (cPair i).1
      let cR : Fin C.length → V := fun i => (cPair i).2
      have hcL_mem : ∀ i : Fin C.length, cL i ∈ Y C[i.val] := fun i => (hcPair i).1
      have hcR_mem : ∀ i : Fin C.length, cR i ∈ Y (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))) := fun i => (hcPair i).2.1
      have hc_adj : ∀ i : Fin C.length, G.Adj (cL i) (cR i) := fun i => (hcPair i).2.2
      -- For each w ∈ C.toFinset, find its unique index idx w : Fin C.length.
      let Cset : Finset V := C.toFinset
      have hCset_sub : Cset ⊆ U := fun x hx => hCmem x (List.mem_toFinset.mp hx)
      have hCset_ne : Cset.Nonempty := ⟨C[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      let U' : Finset V := U \ Cset
      have hU'sub : U' ⊆ U := sdiff_subset
      have hU'card : U'.card ≤ n := by
        rw [card_sdiff_of_subset hCset_sub]
        have := card_pos.mpr hCset_ne
        omega
      -- Every w ∈ U' satisfies HasIsoChild U' or HasDegGe2 U'.
      have hU'cond : ∀ w ∈ U', HasIsoChild G U' Y w ∨ HasDegGe2 G U' Y w := by
        intro w hwU'
        have hwU := hU'sub hwU'
        obtain ⟨w₁, hw₁U, w₂, hw₂U, h12, hba1, hba2⟩ := hall2 w hwU
        by_cases h1C : w₁ ∈ Cset
        · exact Or.inl (hiso_from_removed U' hU'sub w hwU' w₁ hw₁U (fun h => (mem_sdiff.mp h).2 h1C) hba1)
        · by_cases h2C : w₂ ∈ Cset
          · exact Or.inl (hiso_from_removed U' hU'sub w hwU' w₂ hw₂U (fun h => (mem_sdiff.mp h).2 h2C) hba2)
          · refine Or.inr ⟨w₁, mem_sdiff.mpr ⟨hw₁U, h1C⟩, w₂, mem_sdiff.mpr ⟨hw₂U, h2C⟩, h12,
              ⟨hwU', mem_sdiff.mpr ⟨hw₁U, h1C⟩, hba1.2.2⟩,
              ⟨hwU', mem_sdiff.mpr ⟨hw₂U, h2C⟩, hba2.2.2⟩⟩
      obtain ⟨f', hf'mem, hf'ind⟩ := ih U' hU'card
        (fun w₁ hw₁ w₂ hw₂ => hdisj w₁ (hU'sub hw₁) w₂ (hU'sub hw₂))
        (fun w hw => hind w (hU'sub hw))
        (fun w₁ hw₁ w₂ hw₂ w₃ hw₃ => hmatch w₁ (hU'sub hw₁) w₂ (hU'sub hw₂) w₃ (hU'sub hw₃))
        hU'cond
      -- Define f on Cset via cL (index of w in C), and on U' via f'.
      have hchoose_idx : ∀ w : V, ∃ i : Fin C.length, w ∈ Cset → C[i.val] = w := by
        intro w
        by_cases hw : w ∈ Cset
        · obtain ⟨i, hilt, hieq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
          exact ⟨⟨i, hilt⟩, fun _ => hieq⟩
        · exact ⟨⟨0, by omega⟩, fun h => absurd h hw⟩
      choose cIdx hcIdx using hchoose_idx
      -- Independence among cL i (i : Fin C.length).
      have hcL_ind : ∀ i j : Fin C.length, ¬ G.Adj (cL i) (cL j) := by
        intro i j hadj
        have hmod_i : (i.val + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        have hmod_j : (j.val + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        have heq1 : cL j = cR i :=
          hmatch C[i.val] (hCmem _ (List.getElem_mem _))
            C[j.val] (hCmem _ (List.getElem_mem _))
            C[(i.val + 1) % C.length] (hCmem _ (List.getElem_mem _))
            (cL i) (hcL_mem i) (cL j) (hcL_mem j) (cR i) (hcR_mem i) hadj (hc_adj i)
        have hCjeq : C[j.val] = C[(i.val + 1) % C.length] := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hdisj _ (hCmem _ (List.getElem_mem _)) _ (hCmem _ (List.getElem_mem _)) hne)
            (hcL_mem j) (heq1 ▸ hcR_mem i)
        have hj_eq : j.val = (i.val + 1) % C.length :=
          (List.Nodup.getElem_inj_iff hCnd).mp hCjeq
        have heq2 : cL i = cR j :=
          hmatch C[j.val] (hCmem _ (List.getElem_mem _))
            C[i.val] (hCmem _ (List.getElem_mem _))
            C[(j.val + 1) % C.length] (hCmem _ (List.getElem_mem _))
            (cL j) (hcL_mem j) (cL i) (hcL_mem i) (cR j) (hcR_mem j) hadj.symm (hc_adj j)
        have hCieq : C[i.val] = C[(j.val + 1) % C.length] := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hdisj _ (hCmem _ (List.getElem_mem _)) _ (hCmem _ (List.getElem_mem _)) hne)
            (hcL_mem i) (heq2 ▸ hcR_mem j)
        have hi_eq : i.val = (j.val + 1) % C.length :=
          (List.Nodup.getElem_inj_iff hCnd).mp hCieq
        have hmod2 : ((i.val + 1) % C.length + 1) % C.length = (i.val + 2) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hj_eq, hmod2] at hi_eq
        have hlt1 : i.val < C.length := i.isLt
        by_cases hcase : i.val + 2 < C.length
        · rw [Nat.mod_eq_of_lt hcase] at hi_eq; omega
        · have hsub : (i.val + 2) % C.length = i.val + 2 - C.length := by
            have := Nat.mod_eq_sub_mod (by omega : C.length ≤ i.val + 2)
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hi_eq; omega
      -- No edge between cL i and any y' ∈ Y w' for w' ∈ U'.
      have hcL_no_U' : ∀ i : Fin C.length, ∀ w' ∈ U', ∀ y' ∈ Y w', ¬ G.Adj (cL i) y' := by
        intro i w' hw' y' hy' hadj
        have hmodlt : (i.val + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        have heq : y' = cR i :=
          hmatch C[i.val] (hCmem _ (List.getElem_mem _))
            w' (hU'sub hw')
            C[(i.val + 1) % C.length] (hCmem _ (List.getElem_mem _))
            (cL i) (hcL_mem i) y' hy' (cR i) (hcR_mem i) hadj (hc_adj i)
        have hw'ne : w' ≠ C[(i.val + 1) % C.length] := fun h =>
          (mem_sdiff.mp hw').2 (h ▸ List.mem_toFinset.mpr (List.getElem_mem _))
        exact Finset.disjoint_left.mp
          (hdisj w' (hU'sub hw') _ (hCmem _ (List.getElem_mem _)) hw'ne)
          hy' (heq ▸ hcR_mem i)
      refine ⟨fun w => if w ∈ Cset then cL (cIdx w) else f' w, fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ hadj => ?_⟩
      · by_cases hwC : w ∈ Cset
        · simp only [hwC, ↓reduceIte]
          have hmem := hcL_mem (cIdx w)
          rwa [hcIdx w hwC] at hmem
        · simp only [hwC, ↓reduceIte]
          exact hf'mem w (mem_sdiff.mpr ⟨hw, hwC⟩)
      · by_cases h1C : w₁ ∈ Cset <;> by_cases h2C : w₂ ∈ Cset
        · simp only [h1C, h2C, ↓reduceIte] at hadj
          exact hcL_ind (cIdx w₁) (cIdx w₂) hadj
        · simp only [h1C, h2C, ↓reduceIte] at hadj
          exact hcL_no_U' (cIdx w₁) w₂ (mem_sdiff.mpr ⟨hw₂, h2C⟩) (f' w₂)
            (hf'mem w₂ (mem_sdiff.mpr ⟨hw₂, h2C⟩)) hadj
        · simp only [h1C, h2C, ↓reduceIte] at hadj
          exact hcL_no_U' (cIdx w₂) w₁ (mem_sdiff.mpr ⟨hw₁, h1C⟩) (f' w₁)
            (hf'mem w₁ (mem_sdiff.mpr ⟨hw₁, h1C⟩)) hadj.symm
        · simp only [h1C, h2C, ↓reduceIte] at hadj
          exact hf'ind w₁ (mem_sdiff.mpr ⟨hw₁, h1C⟩) w₂ (mem_sdiff.mpr ⟨hw₂, h2C⟩) hadj

end Transversal

/-- **Girth-8 Matching Lemma + Lemma 4.2:**
In a connected well-ve-covered graph `G` with `δ(G) ≥ 2` and `egirth G ≥ 8`, rooting an
efficient dominating set `D` at a degree-2 center `r ∈ D` produces a 9-cycle
`d - a - x - e - p - q - f - y - b' - d` with `d, e, f ∈ D` and `deg(d) = deg(e) = 2`. -/
lemma exists_nine_cycle_two_deg_two {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hD : IsEfficientDom G D) (hDmin : IsMinIndepVeDominating G D)
    {r b c : V} (hrD : r ∈ D) (hdeg_r : G.degree r = 2)
    (hrb : G.Adj r b) (hrc : G.Adj r c) (hbc : b ≠ c) :
    ∃ d a x e p q f y b' : V,
      d ∈ D ∧ e ∈ D ∧ f ∈ D ∧
      G.degree d = 2 ∧ G.degree e = 2 ∧
      [d, a, x, e, p, q, f, y, b'].Nodup ∧
      G.Adj d a ∧ G.Adj a x ∧ G.Adj x e ∧ G.Adj e p ∧
      G.Adj p q ∧ G.Adj q f ∧ G.Adj f y ∧ G.Adj y b' ∧ G.Adj b' d := by
  classical
  -- N(r) = {b, c}.
  have hNr : G.neighborFinset r = {b, c} := by
    have hsub : ({b, c} : Finset V) ⊆ G.neighborFinset r := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    have hcard : ({b, c} : Finset V).card = (G.neighborFinset r).card := by
      rw [card_pair hbc, G.card_neighborFinset_eq_degree, hdeg_r]
    exact (eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm
  have hL1_bc : ∀ u : V, G.dist r u = 1 → u = b ∨ u = c := by
    intro u hu1
    have hru : G.Adj r u := (dist_eq_one_iff_adj hconn).mp hu1
    have hmem : u ∈ ({b, c} : Finset V) := hNr ▸ (G.mem_neighborFinset r u).mpr hru
    simpa [mem_insert, mem_singleton] using hmem
  have hdist_b : G.dist r b = 1 := (dist_eq_one_iff_adj hconn).mpr hrb
  have hdist_c : G.dist r c = 1 := (dist_eq_one_iff_adj hconn).mpr hrc
  -- Define W = D ∩ L_3(r), P₀ = D ∩ L_4(r), and Y w = N(w) ∩ L_4(r).
  let W : Finset V := D.filter (fun w => G.dist r w = 3)
  let P₀ : Finset V := D.filter (fun p => G.dist r p = 4)
  let Y : V → Finset V := fun w => (G.neighborFinset w).filter (fun y => G.dist r y = 4)
  have hmemY : ∀ w y : V, y ∈ Y w ↔ G.Adj w y ∧ G.dist r y = 4 := by
    intro w y; simp [Y, G.mem_neighborFinset]
  -- Helper: unique center and non-membership in D for neighbors of centers.
  have hblock_nD : ∀ h ∈ D, ∀ u : V, G.Adj h u → u ∉ D := fun h hh u hhu huD =>
    isEfficientDom_indep hD h hh u huD hhu
  have huniq_center : ∀ h ∈ D, ∀ u : V, G.Adj h u → ∀ h' ∈ D, G.Adj h' u → h' = h :=
    fun h hh u hhu h' hh' hh'u => by
      by_contra hne; exact hD.2 h' hh' h hh hne u ⟨Or.inr hh'u, Or.inr hhu⟩
  -- For any w ∈ W, w has a unique parent z ∈ L_2(r) and ancestor a ∈ L_1(r) = {b, c}.
  have hparent_anc : ∀ w ∈ W, ∃ z a : V, G.dist r z = 2 ∧ G.Adj z w ∧
      G.dist r a = 1 ∧ G.Adj a z ∧ G.Adj r a := by
    intro w hwW
    have hw3 : G.dist r w = 3 := (mem_filter.mp hwW).2
    obtain ⟨z, hz2, hzw⟩ := exists_parent_of_dist_succ hconn (r := r) (v := w) (k := 2) hw3
    obtain ⟨a, ha1, haz⟩ := exists_parent_of_dist_succ hconn (r := r) (v := z) (k := 1) hz2
    exact ⟨z, a, hz2, hzw, ha1, haz, (dist_eq_one_iff_adj hconn).mp ha1⟩
  -- No edge between Y w₁ and Y w₂ when w₁, w₂ ∈ W share the same L_1 ancestor a ∈ {b, c}.
  have hno_edge_same_branch : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ z₁ z₂ a : V,
      G.dist r z₁ = 2 → G.Adj z₁ w₁ → G.dist r z₂ = 2 → G.Adj z₂ w₂ →
      G.dist r a = 1 → G.Adj a z₁ → G.Adj a z₂ →
      ∀ y₁ ∈ Y w₁, ∀ y₂ ∈ Y w₂, ¬ G.Adj y₁ y₂ := by
    intro w₁ hw₁W w₂ hw₂W z₁ z₂ a hz₁2 hz₁w₁ hz₂2 hz₂w₂ ha1 haz₁ haz₂ y₁ hy₁ y₂ hy₂ hadj
    have hw₁3 : G.dist r w₁ = 3 := (mem_filter.mp hw₁W).2
    have hw₂3 : G.dist r w₂ = 3 := (mem_filter.mp hw₂W).2
    obtain ⟨hw₁y₁, hy₁4⟩ := (hmemY w₁ y₁).mp hy₁
    obtain ⟨hw₂y₂, hy₂4⟩ := (hmemY w₂ y₂).mp hy₂
    by_cases hw12 : w₁ = w₂
    · subst w₂; exact no_cycle_3 hg hw₁y₁ hadj hw₂y₂.symm
    · by_cases hz12 : z₁ = z₂
      · subst z₂
        exact no_cycle_5 hg hz₁w₁ hw₁y₁ hadj hw₂y₂.symm hz₂w₂.symm
          (by intro h; have := congrArg (G.dist r) h; omega)
          (by intro h; have := congrArg (G.dist r) h; omega)
          (by intro h; have := congrArg (G.dist r) h; omega)
          hw12
          (by intro h; have := congrArg (G.dist r) h; omega)
      · have hnd : [a, z₁, w₁, y₁, y₂, w₂, z₂].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega⟩,
            ⟨by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega, hz12⟩,
            ⟨by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega,
              hw12, by intro h; have := congrArg (G.dist r) h; omega⟩,
            ⟨G.ne_of_adj hadj, by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega⟩,
            ⟨by intro h; have := congrArg (G.dist r) h; omega,
              by intro h; have := congrArg (G.dist r) h; omega⟩,
            by intro h; have := congrArg (G.dist r) h; omega⟩
        exact no_cycle_7 hg haz₁ hz₁w₁ hw₁y₁ hadj hw₂y₂.symm hz₂w₂.symm haz₂.symm hnd
  -- Pairwise disjointness and independence of Y w (w ∈ W).
  have hY_disj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → Disjoint (Y w₁) (Y w₂) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne (huniq_center w₂ (mem_filter.mp hw₂).1 y ((hmemY w₂ y).mp hy₂).1
      w₁ (mem_filter.mp hw₁).1 ((hmemY w₁ y).mp hy₁).1)
  have hY_ind : ∀ w ∈ W, IsIndepFinset G (Y w) := fun w _ y₁ hy₁ y₂ hy₂ hadj =>
    no_cycle_3 hg ((hmemY w y₁).mp hy₁).1 hadj ((hmemY w y₂).mp hy₂).1.symm
  -- KEY NEW GIRTH-8 MATCHING LEMMA: F_W is a matching!
  have hFW_match : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ w₃ ∈ W,
      ∀ y ∈ Y w₁, ∀ y'₁ ∈ Y w₂, ∀ y'₂ ∈ Y w₃,
      G.Adj y y'₁ → G.Adj y y'₂ → y'₁ = y'₂ := by
    intro w₁ hw₁W w₂ hw₂W w₃ hw₃W y hyY y'₁ hy'₁Y y'₂ hy'₂Y hyy'₁ hyy'₂
    by_contra hyne
    have hw₁D : w₁ ∈ D := (mem_filter.mp hw₁W).1
    have hw₂D : w₂ ∈ D := (mem_filter.mp hw₂W).1
    have hw₃D : w₃ ∈ D := (mem_filter.mp hw₃W).1
    have hw₁3 : G.dist r w₁ = 3 := (mem_filter.mp hw₁W).2
    have hw₂3 : G.dist r w₂ = 3 := (mem_filter.mp hw₂W).2
    have hw₃3 : G.dist r w₃ = 3 := (mem_filter.mp hw₃W).2
    obtain ⟨hw₁y, hy4⟩ := (hmemY w₁ y).mp hyY
    obtain ⟨hw₂y'₁, hy'₁4⟩ := (hmemY w₂ y'₁).mp hy'₁Y
    obtain ⟨hw₃y'₂, hy'₂4⟩ := (hmemY w₃ y'₂).mp hy'₂Y
    obtain ⟨z₁, u₁, hz₁2, hz₁w₁, hu₁1, hu₁z₁, hru₁⟩ := hparent_anc w₁ hw₁W
    obtain ⟨z₂, u₂, hz₂2, hz₂w₂, hu₂1, hu₂z₂, hru₂⟩ := hparent_anc w₂ hw₂W
    obtain ⟨z₃, u₃, hz₃2, hz₃w₃, hu₃1, hu₃z₃, hru₃⟩ := hparent_anc w₃ hw₃W
    have hu12 : u₁ ≠ u₂ := fun h => by
      subst u₂; exact hno_edge_same_branch w₁ hw₁W w₂ hw₂W z₁ z₂ u₁ hz₁2 hz₁w₁ hz₂2 hz₂w₂
        hu₁1 hu₁z₁ hu₂z₂ y hyY y'₁ hy'₁Y hyy'₁
    have hu13 : u₁ ≠ u₃ := fun h => by
      subst u₃; exact hno_edge_same_branch w₁ hw₁W w₃ hw₃W z₁ z₃ u₁ hz₁2 hz₁w₁ hz₃2 hz₃w₃
        hu₁1 hu₁z₁ hu₃z₃ y hyY y'₂ hy'₂Y hyy'₂
    have hu23 : u₂ = u₃ := by
      rcases hL1_bc u₁ hu₁1 with rfl | rfl <;>
        rcases hL1_bc u₂ hu₂1 with rfl | rfl <;>
        rcases hL1_bc u₃ hu₃1 with rfl | rfl <;> first | rfl | exact absurd rfl hu12 | exact absurd rfl hu13
    subst u₃
    have hL1_u12 : ∀ x : V, G.Adj r x → x = u₁ ∨ x = u₂ := by
      intro x hrx
      have hx1 := (dist_eq_one_iff_adj hconn).mpr hrx
      rcases hL1_bc u₁ hu₁1 with h1 | h1 <;> rcases hL1_bc u₂ hu₂1 with h2 | h2
      · exact absurd (h1.trans h2.symm) hu12
      · rcases hL1_bc x hx1 with rfl | rfl; exact Or.inl h1.symm; exact Or.inr h2.symm
      · rcases hL1_bc x hx1 with rfl | rfl; exact Or.inr h2.symm; exact Or.inl h1.symm
      · exact absurd (h1.trans h2.symm) hu12
    have hw23 : w₂ ≠ w₃ := fun h => by
      subst w₃
      exact no_cycle_4 hg hyy'₁ hw₂y'₁.symm hw₃y'₂ hyy'₂.symm
        (by intro h'; have := congrArg (G.dist r) h'; omega) hyne
    have hz12 : z₁ ≠ z₂ := fun h => hu12
      (unique_parent_le_three hconn hg (k := 1) (by omega) hz₁2 hu₁1 hu₁z₁ hu₂1 (h ▸ hu₂z₂))
    have hz13 : z₁ ≠ z₃ := fun h => hu12
      (unique_parent_le_three hconn hg (k := 1) (by omega) hz₁2 hu₁1 hu₁z₁ hu₂1 (h ▸ hu₃z₃))
    have hw12 : w₁ ≠ w₂ := fun h => hz12
      (unique_parent_le_three hconn hg (k := 2) (by omega) hw₁3 hz₁2 hz₁w₁ hz₂2 (h ▸ hz₂w₂))
    have hw13 : w₁ ≠ w₃ := fun h => hz13
      (unique_parent_le_three hconn hg (k := 2) (by omega) hw₁3 hz₁2 hz₁w₁ hz₃2 (h ▸ hz₃w₃))
    -- Construct S_GOD = (D \ {r, w₁, w₂, w₃}) ∪ {z₁, z₂, y'₂} of size |D| - 1!
    let R : Finset V := {r, w₁, w₂, w₃}
    let T : Finset V := {z₁, z₂, y'₂}
    let S : Finset V := (D \ R) ∪ T
    have hT_no_Dminus : ∀ t ∈ T, ∀ h ∈ D \ R, t ≠ h ∧ ¬ G.Adj h t := by
      intro t ht h hh
      obtain ⟨hhD, hhnR⟩ := mem_sdiff.mp hh
      have hhw₁ : h ≠ w₁ := fun eq => hhnR (by simp [R, eq])
      have hhw₂ : h ≠ w₂ := fun eq => hhnR (by simp [R, eq])
      have hhw₃ : h ≠ w₃ := fun eq => hhnR (by simp [R, eq])
      simp only [T, mem_insert, mem_singleton] at ht
      rcases ht with h1 | h2 | h3
      · subst t; exact ⟨fun eq => hblock_nD w₁ hw₁D z₁ hz₁w₁.symm (eq ▸ hhD),
          fun adj => hhw₁ (huniq_center w₁ hw₁D z₁ hz₁w₁.symm h hhD adj)⟩
      · subst t; exact ⟨fun eq => hblock_nD w₂ hw₂D z₂ hz₂w₂.symm (eq ▸ hhD),
          fun adj => hhw₂ (huniq_center w₂ hw₂D z₂ hz₂w₂.symm h hhD adj)⟩
      · subst t; exact ⟨fun eq => hblock_nD w₃ hw₃D y'₂ hw₃y'₂ (eq ▸ hhD),
          fun adj => hhw₃ (huniq_center w₃ hw₃D y'₂ hw₃y'₂ h hhD adj)⟩
    have hTind : IsIndepFinset G T := by
      intro x hx q hq hadj
      simp only [T, mem_insert, mem_singleton] at hx hq
      rcases hx with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact G.ne_of_adj hadj rfl
      · exact no_edge_in_layer_le_three hconn hg (by omega) hz₁2 hz₂2 hadj
      · have := dist_adj_le hconn r hadj; omega
      · exact no_edge_in_layer_le_three hconn hg (by omega) hz₂2 hz₁2 hadj
      · exact G.ne_of_adj hadj rfl
      · have := dist_adj_le hconn r hadj; omega
      · have := dist_adj_le hconn r hadj.symm; omega
      · have := dist_adj_le hconn r hadj.symm; omega
      · exact G.ne_of_adj hadj rfl
    have hSind : IsIndepFinset G S := by
      intro x hx q hq hadj
      rcases mem_union.mp hx with hx1 | hx2 <;> rcases mem_union.mp hq with hq1 | hq2
      · exact isEfficientDom_indep hD x (mem_sdiff.mp hx1).1 q (mem_sdiff.mp hq1).1 hadj
      · exact (hT_no_Dminus q hq2 x hx1).2 hadj
      · exact (hT_no_Dminus x hx2 q hq1).2 hadj.symm
      · exact hTind x hx2 q hq2 hadj
    have hSve : IsVeDominating G S := by
      rw [isVeDominating_iff_compl_indep]
      intro p q hadj
      by_contra hboth; push Not at hboth
      obtain ⟨hp_no, hq_no⟩ := hboth
      -- Classify any vertex x not dominated by S.
      have hclass : ∀ x : V, ¬ SetDominatesVertex G S x →
          x = r ∨ (x ∈ Y w₁ ∧ x ≠ y) ∨ x ∈ Y w₂ ∨ (G.Adj w₃ x ∧ (G.dist r x = 2 ∨ x ∈ Y w₃)) := by
        intro x hxno
        obtain ⟨h, hhD, hdom⟩ := hD.1 x
        have hhR : h ∈ R := by
          by_contra hhnR
          exact hxno ⟨h, mem_union_left _ (mem_sdiff.mpr ⟨hhD, hhnR⟩), hdom⟩
        simp only [R, mem_insert, mem_singleton] at hhR
        rcases hhR with rfl | h_eq | h_eq | h_eq
        · rcases hdom with rfl | hrx
          · exact Or.inl rfl
          · exfalso
            rcases hL1_u12 x hrx with rfl | rfl
            · exact hxno ⟨z₁, mem_union_right _ (by simp [T]), Or.inr hu₁z₁.symm⟩
            · exact hxno ⟨z₂, mem_union_right _ (by simp [T]), Or.inr hu₂z₂.symm⟩
        · rw [h_eq] at hdom
          rcases hdom with rfl | hw₁x
          · exact absurd ⟨z₁, mem_union_right _ (by simp [T]), Or.inr hz₁w₁⟩ hxno
          · have hxz₁ : x ≠ z₁ := fun h => hxno ⟨z₁, mem_union_right _ (by simp [T]), Or.inl h.symm⟩
            have hxy : x ≠ y := fun h => hxno ⟨y'₂, mem_union_right _ (by simp [T]), Or.inr (h ▸ hyy'₂.symm)⟩
            have hx4 : G.dist r x = 4 := by
              have hle := dist_adj_le hconn r hw₁x
              have hge := dist_adj_le hconn r hw₁x.symm
              have hne2 : G.dist r x ≠ 2 := fun h2 => hxz₁
                (unique_parent_le_three hconn hg (k := 2) (by omega) hw₁3 h2 hw₁x.symm hz₁2 hz₁w₁)
              have hne3 : G.dist r x ≠ 3 := fun h3 =>
                no_edge_in_layer_le_three hconn hg (by omega) hw₁3 h3 hw₁x
              omega
            exact Or.inr (Or.inl ⟨(hmemY w₁ x).mpr ⟨hw₁x, hx4⟩, hxy⟩)
        · rw [h_eq] at hdom
          rcases hdom with rfl | hw₂x
          · exact absurd ⟨z₂, mem_union_right _ (by simp [T]), Or.inr hz₂w₂⟩ hxno
          · have hxz₂ : x ≠ z₂ := fun h => hxno ⟨z₂, mem_union_right _ (by simp [T]), Or.inl h.symm⟩
            have hx4 : G.dist r x = 4 := by
              have hle := dist_adj_le hconn r hw₂x
              have hge := dist_adj_le hconn r hw₂x.symm
              have hne2 : G.dist r x ≠ 2 := fun h2 => hxz₂
                (unique_parent_le_three hconn hg (k := 2) (by omega) hw₂3 h2 hw₂x.symm hz₂2 hz₂w₂)
              have hne3 : G.dist r x ≠ 3 := fun h3 =>
                no_edge_in_layer_le_three hconn hg (by omega) hw₂3 h3 hw₂x
              omega
            exact Or.inr (Or.inr (Or.inl ((hmemY w₂ x).mpr ⟨hw₂x, hx4⟩)))
        · rw [h_eq] at hdom
          rcases hdom with rfl | hw₃x
          · exact absurd ⟨y'₂, mem_union_right _ (by simp [T]), Or.inr hw₃y'₂.symm⟩ hxno
          · have hx24 : G.dist r x = 2 ∨ G.dist r x = 4 := by
              have hle := dist_adj_le hconn r hw₃x
              have hge := dist_adj_le hconn r hw₃x.symm
              have hne3 : G.dist r x ≠ 3 := fun h3 =>
                no_edge_in_layer_le_three hconn hg (by omega) hw₃3 h3 hw₃x
              omega
            refine Or.inr (Or.inr (Or.inr ⟨hw₃x, ?_⟩))
            rcases hx24 with h2 | h4
            · exact Or.inl h2
            · exact Or.inr ((hmemY w₃ x).mpr ⟨hw₃x, h4⟩)
      -- Neither endpoint can be r (since every neighbor of r is dominated by S).
      have hpr_ne : p ≠ r := by
        rintro rfl
        rcases hL1_u12 q hadj with rfl | rfl
        · exact hq_no ⟨z₁, mem_union_right _ (by simp [T]), Or.inr hu₁z₁.symm⟩
        · exact hq_no ⟨z₂, mem_union_right _ (by simp [T]), Or.inr hu₂z₂.symm⟩
      have hqr_ne : q ≠ r := by
        rintro rfl
        rcases hL1_u12 p hadj.symm with rfl | rfl
        · exact hp_no ⟨z₁, mem_union_right _ (by simp [T]), Or.inr hu₁z₁.symm⟩
        · exact hp_no ⟨z₂, mem_union_right _ (by simp [T]), Or.inr hu₂z₂.symm⟩
      rcases (hclass p hp_no).resolve_left hpr_ne with ⟨hpY₁, hpy⟩ | hpY₂ | ⟨hw₃p, hp24⟩ <;>
        rcases (hclass q hq_no).resolve_left hqr_ne with ⟨hqY₁, hqy⟩ | hqY₂ | ⟨hw₃q, hq24⟩
      · exact hY_ind w₁ hw₁W p hpY₁ q hqY₁ hadj
      · exact hpy (lemma_3_7_at_most_one_edge hg hD hw₁D hw₂D hw12
          ((hmemY w₁ p).mp hpY₁).1 hw₁y ((hmemY w₂ q).mp hqY₂).1 hw₂y'₁ hadj hyy'₁).1
      · exact hpy (lemma_3_7_at_most_one_edge hg hD hw₁D hw₃D hw13
          ((hmemY w₁ p).mp hpY₁).1 hw₁y hw₃q hw₃y'₂ hadj hyy'₂).1
      · exact hqy (lemma_3_7_at_most_one_edge hg hD hw₁D hw₂D hw12
          ((hmemY w₁ q).mp hqY₁).1 hw₁y ((hmemY w₂ p).mp hpY₂).1 hw₂y'₁ hadj.symm hyy'₁).1
      · exact hY_ind w₂ hw₂W p hpY₂ q hqY₂ hadj
      · rcases hq24 with hq2 | hqY₃
        · have hp4 := ((hmemY w₂ p).mp hpY₂).2
          have := dist_adj_le hconn r hadj.symm; omega
        · exact hno_edge_same_branch w₂ hw₂W w₃ hw₃W z₂ z₃ u₂ hz₂2 hz₂w₂ hz₃2 hz₃w₃
            hu₂1 hu₂z₂ hu₃z₃ p hpY₂ q hqY₃ hadj
      · exact hqy (lemma_3_7_at_most_one_edge hg hD hw₁D hw₃D hw13
          ((hmemY w₁ q).mp hqY₁).1 hw₁y hw₃p hw₃y'₂ hadj.symm hyy'₂).1
      · rcases hp24 with hp2 | hpY₃
        · have hq4 := ((hmemY w₂ q).mp hqY₂).2
          have := dist_adj_le hconn r hadj; omega
        · exact hno_edge_same_branch w₂ hw₂W w₃ hw₃W z₂ z₃ u₂ hz₂2 hz₂w₂ hz₃2 hz₃w₃
            hu₂1 hu₂z₂ hu₃z₃ q hqY₂ p hpY₃ hadj.symm
      · exact lemma_3_7_block_indep hg hw₃p hw₃q hadj
    -- Cardinality: |S| = |D| - 4 + 3 = |D| - 1 < |D|, contradicting wellVeCovered_card_le!
    have hRsub : R ⊆ D := by
      intro x hx; simp only [R, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hRcard : R.card = 4 := by
      have hrw₁ : r ≠ w₁ := fun h => by have := congrArg (G.dist r) h; simp [hw₁3] at this
      have hrw₂ : r ≠ w₂ := fun h => by have := congrArg (G.dist r) h; simp [hw₂3] at this
      have hrw₃ : r ≠ w₃ := fun h => by have := congrArg (G.dist r) h; simp [hw₃3] at this
      have h1 : r ∉ ({w₁, w₂, w₃} : Finset V) := by simp [hrw₁, hrw₂, hrw₃]
      have h2 : w₁ ∉ ({w₂, w₃} : Finset V) := by simp [hw12, hw13]
      have h3 : w₂ ∉ ({w₃} : Finset V) := by simp [hw23]
      simp [R, card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3]
    have hTcard : T.card ≤ 3 := by
      calc T.card ≤ ({z₂, y'₂} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1
        _ = 3 := rfl
    have hdisjST : Disjoint (D \ R) T := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; exact (hT_no_Dminus x hx2 x hx1).1 rfl
    have hScard : S.card ≤ D.card - 1 := by
      rw [card_union_of_disjoint hdisjST, card_sdiff_of_subset hRsub, hRcard]
      have hD4 : 4 ≤ D.card := by rw [← hRcard]; exact card_le_card hRsub
      omega
    have hle := wellVeCovered_card_le hwvc hDmin hSind hSve
    have hD4 : 4 ≤ D.card := by rw [← hRcard]; exact card_le_card hRsub
    omega
  -- W cannot have an independent child transversal (else P₀ ∪ T contradicts Lemma 3.1!).
  have hno_transversal : ¬ (∃ f : V → V, (∀ w ∈ W, f w ∈ Y w) ∧
      ∀ w₁ ∈ W, ∀ w₂ ∈ W, ¬ G.Adj (f w₁) (f w₂)) := by
    rintro ⟨f, hfmem, hfind⟩
    let P : Finset V := P₀ ∪ W.image f
    have hPsub : P ⊆ layer G r 4 := by
      intro x hx
      rw [mem_layer]
      rcases mem_union.mp hx with hxP₀ | hxImg
      · exact (mem_filter.mp hxP₀).2
      · obtain ⟨w, hwW, rfl⟩ := mem_image.mp hxImg
        exact ((hmemY w (f w)).mp (hfmem w hwW)).2
    have hPind : IsIndepFinset G P := by
      intro u hu v hv hadj
      rcases mem_union.mp hu with huP | huI <;> rcases mem_union.mp hv with hvP | hvI
      · exact isEfficientDom_indep hD u (mem_filter.mp huP).1 v (mem_filter.mp hvP).1 hadj
      · obtain ⟨w, hwW, rfl⟩ := mem_image.mp hvI
        have hwu : u = w := huniq_center w (mem_filter.mp hwW).1 (f w) ((hmemY w (f w)).mp (hfmem w hwW)).1
          u (mem_filter.mp huP).1 hadj
        have hu4 : G.dist r u = 4 := (mem_filter.mp huP).2
        have hw3 : G.dist r w = 3 := (mem_filter.mp hwW).2
        subst hwu; omega
      · obtain ⟨w, hwW, rfl⟩ := mem_image.mp huI
        have hwu : v = w := huniq_center w (mem_filter.mp hwW).1 (f w) ((hmemY w (f w)).mp (hfmem w hwW)).1
          v (mem_filter.mp hvP).1 hadj.symm
        have hv4 : G.dist r v = 4 := (mem_filter.mp hvP).2
        have hw3 : G.dist r w = 3 := (mem_filter.mp hwW).2
        subst hwu; omega
      · obtain ⟨w₁, hw₁W, rfl⟩ := mem_image.mp huI
        obtain ⟨w₂, hw₂W, rfl⟩ := mem_image.mp hvI
        exact hfind w₁ hw₁W w₂ hw₂W hadj
    have hPdom : ∀ x ∈ layer G r 3, ∃ p ∈ P, G.Adj p x := by
      intro x hx3
      have hx_dist : G.dist r x = 3 := mem_layer.mp hx3
      obtain ⟨h, hhD, hdom⟩ := hD.1 x
      rcases hdom with rfl | hhx
      · have hxW : h ∈ W := mem_filter.mpr ⟨hhD, hx_dist⟩
        exact ⟨f h, mem_union_right _ (mem_image_of_mem f hxW), ((hmemY h (f h)).mp (hfmem h hxW)).1.symm⟩
      · -- h ∈ D is adjacent to x ∈ L_3(r); since h ≠ r and D is 2-packing, h cannot be in L_2(r) (else dist(r, h) = 2 contradicts 2-packing with r!).
        have hh_ge3 : 3 ≤ G.dist r h := by
          by_contra hlt
          have h012 : G.dist r h = 0 ∨ G.dist r h = 1 ∨ G.dist r h = 2 := by omega
          rcases h012 with h0 | h1 | h2
          · have hhr := (dist_eq_zero_iff_eq hconn).mp h0
            subst h; have := dist_adj_le hconn r hhx; omega
          · have hrh := (dist_eq_one_iff_adj hconn).mp h1
            exact isEfficientDom_indep hD r hrD h hhD hrh
          · obtain ⟨a, ha1, hah⟩ := exists_parent_of_dist_succ hconn (r := r) (v := h) (k := 1) h2
            have hra := (dist_eq_one_iff_adj hconn).mp ha1
            have hne : r ≠ h := fun eq => by rw [eq, G.dist_self] at h2; omega
            exact hD.2 r hrD h hhD hne a ⟨Or.inr hra, Or.inr hah.symm⟩
        have hh_le4 : G.dist r h ≤ 4 := by have := dist_adj_le hconn r hhx.symm; omega
        have hh_ne3 : G.dist r h ≠ 3 := fun h3 =>
          no_edge_in_layer_le_three hconn hg (by omega) h3 hx_dist hhx
        have hh4 : G.dist r h = 4 := by omega
        exact ⟨h, mem_union_left _ (mem_filter.mpr ⟨hhD, hh4⟩), hhx⟩
    exact lemma_3_1 hconn hwvc hdeg hg r P hPsub hPind hPdom
  -- By simplified Lemma 4.2, some e ∈ W has ¬ HasIsoChild W Y e ∧ ¬ HasDegGe2 W Y e!
  have hex_e : ∃ e ∈ W, ¬ HasIsoChild G W Y e ∧ ¬ HasDegGe2 G W Y e := by
    by_contra hall; push Not at hall
    have hcond : ∀ w ∈ W, HasIsoChild G W Y w ∨ HasDegGe2 G W Y w := fun w hw => by
      by_cases h1 : HasIsoChild G W Y w
      · exact Or.inl h1
      · exact Or.inr (hall w hw h1)
    exact hno_transversal (indep_transversal_of_iso_or_deg2 W.card W le_rfl hY_disj hY_ind hFW_match hcond)
  obtain ⟨e, heW, he_noiso, he_nodeg2⟩ := hex_e
  have heD : e ∈ D := (mem_filter.mp heW).1
  have he3 : G.dist r e = 3 := (mem_filter.mp heW).2
  -- e has a child p ∈ Y e (by exists_child_of_dist_le_three).
  obtain ⟨p, hp4, hep⟩ := exists_child_of_dist_le_three hconn hdeg hg (by omega) (by omega) he3
  have hpYe : p ∈ Y e := (hmemY e p).mpr ⟨hep, hp4⟩
  -- Since ¬ HasIsoChild W Y e, p has a neighbor q ∈ Y f for some f ∈ W (with f ≠ e).
  have hnot_iso_p : ¬ (∀ w' ∈ W, ∀ y' ∈ Y w', ¬ G.Adj p y') := fun h => he_noiso ⟨p, hpYe, h⟩
  push Not at hnot_iso_p
  obtain ⟨f, hfW, q, hqYf, hpq⟩ := hnot_iso_p
  have hfD : f ∈ D := (mem_filter.mp hfW).1
  have hf3 : G.dist r f = 3 := (mem_filter.mp hfW).2
  obtain ⟨hfq, hq4⟩ := (hmemY f q).mp hqYf
  have hef : e ≠ f := fun h => by subst f; exact hY_ind e heW p hpYe q hqYf hpq
  -- Show Y e = {p}, so deg(e) = 2!
  have hYe_eq : Y e = {p} := by
    ext p'
    simp only [mem_singleton]
    constructor
    · intro hp'Ye
      have hnot_iso_p' : ¬ (∀ w' ∈ W, ∀ y' ∈ Y w', ¬ G.Adj p' y') := fun h => he_noiso ⟨p', hp'Ye, h⟩
      push Not at hnot_iso_p'
      obtain ⟨f', hf'W, q', hq'Yf', hp'q'⟩ := hnot_iso_p'
      have hef' : e ≠ f' := fun h => by subst f'; exact hY_ind e heW p' hp'Ye q' hq'Yf' hp'q'
      by_cases hff' : f = f'
      · subst f'
        exact (lemma_3_7_at_most_one_edge hg hD heD hfD hef ((hmemY e p').mp hp'Ye).1 hep
          ((hmemY f q').mp hq'Yf').1 hfq hp'q' hpq).1
      · exfalso
        exact he_nodeg2 ⟨f, hfW, f', hf'W, hff',
          ⟨heW, hfW, hef, p, hpYe, q, hqYf, hpq⟩,
          ⟨heW, hf'W, hef', p', hp'Ye, q', hq'Yf', hp'q'⟩⟩
    · rintro rfl; exact hpYe
  -- Parents and ancestors of e and f form the 9-cycle!
  obtain ⟨x, a, hx2, hxe, ha1, hax, hra⟩ := hparent_anc e heW
  obtain ⟨y, b', hy2, hyf, hb'1, hb'y, hrb'⟩ := hparent_anc f hfW
  have hab' : a ≠ b' := fun h => by
    subst b'
    exact hno_edge_same_branch e heW f hfW x y a hx2 hxe hy2 hyf ha1 hax hb'y p hpYe q hqYf hpq
  have hxy : x ≠ y := fun h => hab'
    (unique_parent_le_three hconn hg (k := 1) (by omega) hx2 ha1 hax hb'1 (h ▸ hb'y))
  -- Compute G.degree e = 2 via G.neighborFinset e = {x, p}.
  have hNe : G.neighborFinset e = {x, p} := by
    ext u
    simp only [G.mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · intro heu
      have hle := dist_adj_le hconn r heu
      have hge := dist_adj_le hconn r heu.symm
      have hne3 : G.dist r u ≠ 3 := fun h3 =>
        no_edge_in_layer_le_three hconn hg (by omega) he3 h3 heu
      have hu24 : G.dist r u = 2 ∨ G.dist r u = 4 := by omega
      rcases hu24 with hu2 | hu4
      · exact Or.inl (unique_parent_le_three hconn hg (k := 2) (by omega) he3 hu2 heu.symm hx2 hxe)
      · exact Or.inr (mem_singleton.mp (hYe_eq ▸ (hmemY e u).mpr ⟨heu, hu4⟩))
    · rintro (rfl | rfl)
      · exact hxe.symm
      · exact hep
  have hdeg_e : G.degree e = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hNe, card_pair]
    intro h; have := congrArg (G.dist r) h; omega
  -- Verify all 9 vertices [r, a, x, e, p, q, f, y, b'] are distinct via G.dist r!
  have hnd9 : [r, a, x, e, p, q, f, y, b'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨by intro h; have := congrArg (G.dist r) h; simp [ha1] at this,
        by intro h; have := congrArg (G.dist r) h; simp [hx2] at this,
        by intro h; have := congrArg (G.dist r) h; simp [he3] at this,
        by intro h; have := congrArg (G.dist r) h; simp [hp4] at this,
        by intro h; have := congrArg (G.dist r) h; simp [hq4] at this,
        by intro h; have := congrArg (G.dist r) h; simp [hf3] at this,
        by intro h; have := congrArg (G.dist r) h; simp [hy2] at this,
        by intro h; have := congrArg (G.dist r) h; simp [hb'1] at this⟩,
      ⟨by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega, hab'⟩,
      ⟨by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega, hxy,
        by intro h; have := congrArg (G.dist r) h; omega⟩,
      ⟨by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega, hef,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega⟩,
      ⟨G.ne_of_adj hpq,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega⟩,
      ⟨by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega⟩,
      ⟨by intro h; have := congrArg (G.dist r) h; omega,
        by intro h; have := congrArg (G.dist r) h; omega⟩,
      by intro h; have := congrArg (G.dist r) h; omega⟩
  exact ⟨r, a, x, e, p, q, f, y, b', hrD, heD, hfD, hdeg_r, hdeg_e, hnd9,
    hra, hax, hxe, hep, hpq, hfq.symm, hyf.symm, hb'y.symm, hrb'.symm⟩

end NineCycleExistence

/-! ### Section 5: Girth-8 Lemma 4.3, `C₉` Characterization, and Conjecture 5.5 -/

section Lemma43AndMain

variable {V : Type*} {G : SimpleGraph V}

private lemma efficientDom_sum_degree_add_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D : Finset V} (hD : IsEfficientDom G D) :
    ∑ d ∈ D, (G.degree d + 1) = Fintype.card V := by
  let Ncl : V → Finset V := fun d => insert d (G.neighborFinset d)
  have hcardNcl : ∀ d : V, (Ncl d).card = G.degree d + 1 := fun d => by
    simp only [Ncl, card_insert_of_notMem (G.notMem_neighborFinset_self d),
      G.card_neighborFinset_eq_degree]
  have hdisj : Set.PairwiseDisjoint (D : Set V) Ncl := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 : DominatesVertex G d₁ x := by
      simp only [Ncl, mem_insert, G.mem_neighborFinset] at hx₁
      rcases hx₁ with rfl | h; exact Or.inl rfl; exact Or.inr h
    have h2 : DominatesVertex G d₂ x := by
      simp only [Ncl, mem_insert, G.mem_neighborFinset] at hx₂
      rcases hx₂ with rfl | h; exact Or.inl rfl; exact Or.inr h
    exact hD.2 d₁ hd₁ d₂ hd₂ hne x ⟨h1, h2⟩
  have hcover : D.biUnion Ncl = univ := by
    ext x
    simp only [mem_biUnion, mem_univ, iff_true, Ncl, mem_insert, G.mem_neighborFinset]
    obtain ⟨d, hdD, hdom⟩ := hD.1 x
    refine ⟨d, hdD, ?_⟩
    rcases hdom with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h
  have hbi : (D.biUnion Ncl).card = ∑ d ∈ D, (Ncl d).card := Finset.card_biUnion hdisj
  rw [hcover, Finset.card_univ] at hbi
  rw [hbi]
  exact Finset.sum_congr rfl (fun d _ => (hcardNcl d).symm)

private lemma efficientDom_degree_sum_eq [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D D' : Finset V} (hD : IsEfficientDom G D) (hD' : IsEfficientDom G D')
    (hcard : D'.card = D.card) :
    ∑ d ∈ D \ D', G.degree d = ∑ d ∈ D' \ D, G.degree d := by
  have h1 := efficientDom_sum_degree_add_one hD
  have h2 := efficientDom_sum_degree_add_one hD'
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1 h2
  have hsum : ∑ d ∈ D, G.degree d = ∑ d ∈ D', G.degree d := by omega
  have hs1 : ∑ d ∈ D \ D', G.degree d + ∑ d ∈ D ∩ D', G.degree d = ∑ d ∈ D, G.degree d := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (mem_sdiff.mp hx1).2 (mem_inter.mp hx2).2), Finset.sdiff_union_inter]
  have hs2 : ∑ d ∈ D' \ D, G.degree d + ∑ d ∈ D' ∩ D, G.degree d = ∑ d ∈ D', G.degree d := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (mem_sdiff.mp hx1).2 (mem_inter.mp hx2).2), Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at hs2
  omega

private lemma efficientDom_center_unique {D : Finset V} (hD : IsEfficientDom G D)
    {h₁ h₂ u : V} (hh₁ : h₁ ∈ D) (hh₂ : h₂ ∈ D)
    (hu₁ : G.Adj h₁ u) (hu₂ : G.Adj h₂ u) : h₁ = h₂ := by
  by_contra hne
  exact hD.2 h₁ hh₁ h₂ hh₂ hne u ⟨Or.inr hu₁, Or.inr hu₂⟩

private lemma efficientDom_adj_notMem {D : Finset V} (hD : IsEfficientDom G D)
    {h u : V} (hh : h ∈ D) (hu : G.Adj h u) : u ∉ D := fun huD =>
  isEfficientDom_indep hD h hh u huD hu

private lemma efficientDom_adj_ne_of_ne {D : Finset V} (hD : IsEfficientDom G D)
    {h₁ h₂ u v : V} (hh₁ : h₁ ∈ D) (hh₂ : h₂ ∈ D) (hne : h₁ ≠ h₂)
    (hu : G.Adj h₁ u) (hv : G.Adj h₂ v) : u ≠ v := fun heq =>
  hD.2 h₁ hh₁ h₂ hh₂ hne u ⟨Or.inr hu, Or.inr (heq ▸ hv)⟩

private lemma neighborFinset_eq_pair_of_deg_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {r u v : V} (hdeg : G.degree r = 2) (hu : G.Adj r u) (hv : G.Adj r v) (huv : u ≠ v) :
    G.neighborFinset r = {u, v} := by
  have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset r := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rw [G.mem_neighborFinset]; rcases hw with rfl | rfl <;> assumption
  have hcard : ({u, v} : Finset V).card = (G.neighborFinset r).card := by
    rw [card_pair huv, G.card_neighborFinset_eq_degree, hdeg]
  exact (eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm

/-- Case `deg(f) = 2` of Lemma 4.3: a 9-cycle `d - a - x - e - p - q - f - y - b - d`
with `d, e, f ∈ D` and `deg(d) = deg(e) = deg(f) = 2` forces `G ≃g cycleGraph 9`. -/
private lemma nineCycle_deg_f_eq_two_imp_iso_C9 [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hD : IsEfficientDom G D) (hDmin : IsMinIndepVeDominating G D)
    {d a x e p q f y b : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hdeg_d : G.degree d = 2) (hdeg_e : G.degree e = 2) (hdeg_f : G.degree f = 2)
    (hnd : [d, a, x, e, p, q, f, y, b].Nodup)
    (hda : G.Adj d a) (hax : G.Adj a x) (hxe : G.Adj x e) (hep : G.Adj e p)
    (hpq : G.Adj p q) (hqf : G.Adj q f) (hfy : G.Adj f y) (hyb : G.Adj y b) (hbd : G.Adj b d) :
    Nonempty (G ≃g cycleGraph 9) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd'
  have hde : d ≠ e := hnd'.1.2.2.1
  have hdf : d ≠ f := hnd'.1.2.2.2.2.2.1
  have hef : e ≠ f := hnd'.2.2.2.1.2.2.1
  have hab : a ≠ b := hnd'.2.1.2.2.2.2.2.2
  have hxp : x ≠ p := hnd'.2.2.1.2.1
  have hqy : q ≠ y := hnd'.2.2.2.2.2.1.2.1
  have hNd : G.neighborFinset d = {a, b} := neighborFinset_eq_pair_of_deg_two hdeg_d hda hbd.symm hab
  have hNe : G.neighborFinset e = {x, p} := neighborFinset_eq_pair_of_deg_two hdeg_e hxe.symm hep hxp
  have hNf : G.neighborFinset f = {q, y} := neighborFinset_eq_pair_of_deg_two hdeg_f hqf.symm hfy hqy
  have hDE : ∀ u v, G.Adj d u → G.Adj e v → G.Adj u v → u = a ∧ v = x :=
    fun u v hu hv huv => lemma_3_7_at_most_one_edge hg hD hdD heD hde hu hda hv hxe.symm huv hax
  have hEF : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = p ∧ v = q :=
    fun u v hu hv huv => lemma_3_7_at_most_one_edge hg hD heD hfD hef hu hep hv hqf.symm huv hpq
  have hDF : ∀ u v, G.Adj d u → G.Adj f v → G.Adj u v → u = b ∧ v = y :=
    fun u v hu hv huv => lemma_3_7_at_most_one_edge hg hD hdD hfD hdf hu hbd.symm hv hfy huv hyb.symm
  have ha_nD : a ∉ D := efficientDom_adj_notMem hD hdD hda
  have hb_nD : b ∉ D := efficientDom_adj_notMem hD hdD hbd.symm
  have hx_nD : x ∉ D := efficientDom_adj_notMem hD heD hxe.symm
  have hp_nD : p ∉ D := efficientDom_adj_notMem hD heD hep
  have hq_nD : q ∉ D := efficientDom_adj_notMem hD hfD hqf.symm
  have hy_nD : y ∉ D := efficientDom_adj_notMem hD hfD hfy
  -- D₁ = (D \ {d, e, f}) ∪ {a, p, y} is efficient, forcing deg a = deg p = deg y = 2.
  let D₁ : Finset V := (D \ {d, e, f}) ∪ {a, p, y}
  have hD₁_ind : IsIndepFinset G D₁ := by
    have hap : ¬ G.Adj a p := fun h => hxp (hDE a p hda hep h).2.symm
    have hay : ¬ G.Adj a y := fun h => hab (hDF a y hda hfy h).1
    have hpy : ¬ G.Adj p y := fun h => hqy (hEF p y hep hfy h).2.symm
    intro u hu v hv hadj
    simp only [D₁, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hu hv
    rcases hu with ⟨huD, hune⟩ | (rfl | rfl | rfl) <;> rcases hv with ⟨hvD, hvne⟩ | (rfl | rfl | rfl)
    · exact isEfficientDom_indep hD u huD v hvD hadj
    · exact hune.1 (efficientDom_center_unique hD huD hdD hadj hda)
    · exact hune.2.1 (efficientDom_center_unique hD huD heD hadj hep)
    · exact hune.2.2 (efficientDom_center_unique hD huD hfD hadj hfy)
    · exact hvne.1 (efficientDom_center_unique hD hvD hdD hadj.symm hda)
    · exact G.ne_of_adj hadj rfl
    · exact hap hadj
    · exact hay hadj
    · exact hvne.2.1 (efficientDom_center_unique hD hvD heD hadj.symm hep)
    · exact hap hadj.symm
    · exact G.ne_of_adj hadj rfl
    · exact hpy hadj
    · exact hvne.2.2 (efficientDom_center_unique hD hvD hfD hadj.symm hfy)
    · exact hay hadj.symm
    · exact hpy hadj.symm
    · exact G.ne_of_adj hadj rfl
  have hD₁_dom : IsDominating G D₁ := by
    intro w
    obtain ⟨h, hhD, hdom⟩ := hD.1 w
    by_cases h1 : h = d
    · rw [h1] at hdom
      rcases hdom with rfl | hdw
      · exact ⟨a, by simp [D₁], Or.inr hda.symm⟩
      · have hw : w = a ∨ w = b := by
          simpa [hNd, mem_insert, mem_singleton] using (G.mem_neighborFinset d w).mpr hdw
        rcases hw with hw | hw
        · exact ⟨a, by simp [D₁], Or.inl hw.symm⟩
        · exact ⟨y, by simp [D₁], Or.inr (hw ▸ hyb)⟩
    · by_cases h2 : h = e
      · rw [h2] at hdom
        rcases hdom with rfl | hew
        · exact ⟨p, by simp [D₁], Or.inr hep.symm⟩
        · have hw : w = x ∨ w = p := by
            simpa [hNe, mem_insert, mem_singleton] using (G.mem_neighborFinset e w).mpr hew
          rcases hw with hw | hw
          · exact ⟨a, by simp [D₁], Or.inr (hw ▸ hax)⟩
          · exact ⟨p, by simp [D₁], Or.inl hw.symm⟩
      · by_cases h3 : h = f
        · rw [h3] at hdom
          rcases hdom with rfl | hfw
          · exact ⟨y, by simp [D₁], Or.inr hfy.symm⟩
          · have hw : w = q ∨ w = y := by
              simpa [hNf, mem_insert, mem_singleton] using (G.mem_neighborFinset f w).mpr hfw
            rcases hw with hw | hw
            · exact ⟨p, by simp [D₁], Or.inr (hw ▸ hpq)⟩
            · exact ⟨y, by simp [D₁], Or.inl hw.symm⟩
        · exact ⟨h, mem_union_left _ (mem_sdiff.mpr ⟨hhD, by simp [h1, h2, h3]⟩), hdom⟩
  have hdef_sub : ({d, e, f} : Finset V) ⊆ D := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hdef_card : ({d, e, f} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hde, hdf]), card_pair hef]
  have hD₁_disj : Disjoint (D \ {d, e, f}) {a, p, y} := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_insert, mem_singleton] at hw2
    rcases hw2 with rfl | rfl | rfl
    · exact ha_nD (mem_sdiff.mp hw1).1
    · exact hp_nD (mem_sdiff.mp hw1).1
    · exact hy_nD (mem_sdiff.mp hw1).1
  have hapy_card : ({a, p, y} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hnd'.2.1.2.2.1, hnd'.2.1.2.2.2.2.2.1]),
      card_pair hnd'.2.2.2.2.1.2.2.1]
  have hD₁_card : D₁.card = D.card := by
    have hle : 3 ≤ D.card := hdef_card ▸ card_le_card hdef_sub
    rw [card_union_of_disjoint hD₁_disj, card_sdiff_of_subset hdef_sub, hdef_card, hapy_card]; omega
  have hD₁_eff : IsEfficientDom G D₁ := lemma_3_5 hwvc hg hDmin hD₁_ind hD₁_dom hD₁_card
  have hD_sdiff_D₁ : D \ D₁ = {d, e, f} := by
    ext w; simp only [D₁, mem_sdiff, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hwD, hnot⟩
      by_contra hnot3
      exact hnot (Or.inl ⟨hwD, hnot3⟩)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hdD, by simp [hnd'.1.1, hnd'.1.2.2.2.1, hnd'.1.2.2.2.2.2.2.1]⟩
      · exact ⟨heD, by simp [hnd'.2.1.2.1.symm, hnd'.2.2.2.1.1, hnd'.2.2.2.1.2.2.2.1]⟩
      · exact ⟨hfD, by simp [hnd'.2.1.2.2.2.2.1.symm, hnd'.2.2.2.2.1.2.1.symm, hnd'.2.2.2.2.2.2.1.1]⟩
  have hD₁_sdiff_D : D₁ \ D = {a, p, y} := by
    ext w; simp only [D₁, mem_sdiff, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hwD, _⟩ | hw, hwnD⟩
      · exact absurd hwD hwnD
      · exact hw
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), ha_nD⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hp_nD⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hy_nD⟩
  have hsum1 := efficientDom_degree_sum_eq hD hD₁_eff hD₁_card
  rw [hD_sdiff_D₁, hD₁_sdiff_D] at hsum1
  rw [sum_insert (by simp [hde, hdf]), sum_pair hef,
    sum_insert (by simp [hnd'.2.1.2.2.1, hnd'.2.1.2.2.2.2.2.1]),
    sum_pair hnd'.2.2.2.2.1.2.2.1] at hsum1
  have hda2 : G.degree a = 2 := by
    have := hdeg.trans (G.minDegree_le_degree a)
    have := hdeg.trans (G.minDegree_le_degree p)
    have := hdeg.trans (G.minDegree_le_degree y); omega
  have hdp2 : G.degree p = 2 := by
    have := hdeg.trans (G.minDegree_le_degree a)
    have := hdeg.trans (G.minDegree_le_degree p)
    have := hdeg.trans (G.minDegree_le_degree y); omega
  have hdy2 : G.degree y = 2 := by
    have := hdeg.trans (G.minDegree_le_degree a)
    have := hdeg.trans (G.minDegree_le_degree p)
    have := hdeg.trans (G.minDegree_le_degree y); omega
  -- D₂ = (D \ {d, e, f}) ∪ {x, q, b} is efficient, forcing deg x = deg q = deg b = 2.
  let D₂ : Finset V := (D \ {d, e, f}) ∪ {x, q, b}
  have hD₂_ind : IsIndepFinset G D₂ := by
    have hxq : ¬ G.Adj x q := fun h => hxp (hEF x q hxe.symm hqf.symm h).1
    have hxb : ¬ G.Adj x b := fun h => hab (hDE b x hbd.symm hxe.symm h.symm).1.symm
    have hqb : ¬ G.Adj q b := fun h => hqy (hDF b q hbd.symm hqf.symm h.symm).2
    intro u hu v hv hadj
    simp only [D₂, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hu hv
    rcases hu with ⟨huD, hune⟩ | (rfl | rfl | rfl) <;> rcases hv with ⟨hvD, hvne⟩ | (rfl | rfl | rfl)
    · exact isEfficientDom_indep hD u huD v hvD hadj
    · exact hune.2.1 (efficientDom_center_unique hD huD heD hadj hxe.symm)
    · exact hune.2.2 (efficientDom_center_unique hD huD hfD hadj hqf.symm)
    · exact hune.1 (efficientDom_center_unique hD huD hdD hadj hbd.symm)
    · exact hvne.2.1 (efficientDom_center_unique hD hvD heD hadj.symm hxe.symm)
    · exact G.ne_of_adj hadj rfl
    · exact hxq hadj
    · exact hxb hadj
    · exact hvne.2.2 (efficientDom_center_unique hD hvD hfD hadj.symm hqf.symm)
    · exact hxq hadj.symm
    · exact G.ne_of_adj hadj rfl
    · exact hqb hadj
    · exact hvne.1 (efficientDom_center_unique hD hvD hdD hadj.symm hbd.symm)
    · exact hxb hadj.symm
    · exact hqb hadj.symm
    · exact G.ne_of_adj hadj rfl
  have hD₂_dom : IsDominating G D₂ := by
    intro w
    obtain ⟨h, hhD, hdom⟩ := hD.1 w
    by_cases h1 : h = d
    · rw [h1] at hdom
      rcases hdom with rfl | hdw
      · exact ⟨b, by simp [D₂], Or.inr hbd⟩
      · have hw : w = a ∨ w = b := by
          simpa [hNd, mem_insert, mem_singleton] using (G.mem_neighborFinset d w).mpr hdw
        rcases hw with hw | hw
        · exact ⟨x, by simp [D₂], Or.inr (hw ▸ hax.symm)⟩
        · exact ⟨b, by simp [D₂], Or.inl hw.symm⟩
    · by_cases h2 : h = e
      · rw [h2] at hdom
        rcases hdom with rfl | hew
        · exact ⟨x, by simp [D₂], Or.inr hxe⟩
        · have hw : w = x ∨ w = p := by
            simpa [hNe, mem_insert, mem_singleton] using (G.mem_neighborFinset e w).mpr hew
          rcases hw with hw | hw
          · exact ⟨x, by simp [D₂], Or.inl hw.symm⟩
          · exact ⟨q, by simp [D₂], Or.inr (hw ▸ hpq.symm)⟩
      · by_cases h3 : h = f
        · rw [h3] at hdom
          rcases hdom with rfl | hfw
          · exact ⟨q, by simp [D₂], Or.inr hqf⟩
          · have hw : w = q ∨ w = y := by
              simpa [hNf, mem_insert, mem_singleton] using (G.mem_neighborFinset f w).mpr hfw
            rcases hw with hw | hw
            · exact ⟨q, by simp [D₂], Or.inl hw.symm⟩
            · exact ⟨b, by simp [D₂], Or.inr (hw ▸ hyb.symm)⟩
        · exact ⟨h, mem_union_left _ (mem_sdiff.mpr ⟨hhD, by simp [h1, h2, h3]⟩), hdom⟩
  have hD₂_disj : Disjoint (D \ {d, e, f}) {x, q, b} := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    simp only [mem_insert, mem_singleton] at hw2
    rcases hw2 with rfl | rfl | rfl
    · exact hx_nD (mem_sdiff.mp hw1).1
    · exact hq_nD (mem_sdiff.mp hw1).1
    · exact hb_nD (mem_sdiff.mp hw1).1
  have hxqb_card : ({x, q, b} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [hnd'.2.2.1.2.2.1, hnd'.2.2.1.2.2.2.2.2]),
      card_pair hnd'.2.2.2.2.2.1.2.2]
  have hD₂_card : D₂.card = D.card := by
    have hle : 3 ≤ D.card := hdef_card ▸ card_le_card hdef_sub
    rw [card_union_of_disjoint hD₂_disj, card_sdiff_of_subset hdef_sub, hdef_card, hxqb_card]; omega
  have hD₂_eff : IsEfficientDom G D₂ := lemma_3_5 hwvc hg hDmin hD₂_ind hD₂_dom hD₂_card
  have hD_sdiff_D₂ : D \ D₂ = {d, e, f} := by
    ext w; simp only [D₂, mem_sdiff, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hwD, hnot⟩; by_contra hnot3; exact hnot (Or.inl ⟨hwD, hnot3⟩)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hdD, by simp [hnd'.1.2.1, hnd'.1.2.2.2.2.1, hnd'.1.2.2.2.2.2.2.2]⟩
      · exact ⟨heD, by simp [hnd'.2.2.1.1.symm, hnd'.2.2.2.1.2.1, hnd'.2.2.2.1.2.2.2.2]⟩
      · exact ⟨hfD, by simp [hnd'.2.2.1.2.2.2.1.symm, hnd'.2.2.2.2.2.1.1.symm, hnd'.2.2.2.2.2.2.1.2]⟩
  have hD₂_sdiff_D : D₂ \ D = {x, q, b} := by
    ext w; simp only [D₂, mem_sdiff, mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hwD, _⟩ | hw, hwnD⟩; exact absurd hwD hwnD; exact hw
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hx_nD⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hq_nD⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hb_nD⟩
  have hsum2 := efficientDom_degree_sum_eq hD hD₂_eff hD₂_card
  rw [hD_sdiff_D₂, hD₂_sdiff_D] at hsum2
  rw [sum_insert (by simp [hde, hdf]), sum_pair hef,
    sum_insert (by simp [hnd'.2.2.1.2.2.1, hnd'.2.2.1.2.2.2.2.2]),
    sum_pair hnd'.2.2.2.2.2.1.2.2] at hsum2
  have hdx2 : G.degree x = 2 := by
    have := hdeg.trans (G.minDegree_le_degree x)
    have := hdeg.trans (G.minDegree_le_degree q)
    have := hdeg.trans (G.minDegree_le_degree b); omega
  have hdq2 : G.degree q = 2 := by
    have := hdeg.trans (G.minDegree_le_degree x)
    have := hdeg.trans (G.minDegree_le_degree q)
    have := hdeg.trans (G.minDegree_le_degree b); omega
  have hdb2 : G.degree b = 2 := by
    have := hdeg.trans (G.minDegree_le_degree x)
    have := hdeg.trans (G.minDegree_le_degree q)
    have := hdeg.trans (G.minDegree_le_degree b); omega
  -- All 9 vertices have degree 2, so C : Fin 9 → V is a graph isomorphism C₉ ≃g G.
  let L9 : List V := [d, a, x, e, p, q, f, y, b]
  let C : Fin 9 → V := fun i => L9[i.val]'(by simp [L9])
  have hC_inj : Function.Injective C := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hC_adj_succ : ∀ i : Fin 9, G.Adj (C i) (C (i + 1)) := by
    intro i; fin_cases i <;> simpa [C, L9] using ‹_›
  have hC_adj_pred : ∀ i : Fin 9, G.Adj (C i) (C (i - 1)) := fun i => by
    have h := (hC_adj_succ (i - 1)).symm
    simpa [sub_add_cancel] using h
  have hC_deg2 : ∀ i : Fin 9, G.degree (C i) = 2 := by
    intro i; fin_cases i <;> simpa [C, L9] using ‹_›
  have hC_nb : ∀ (i : Fin 9) (v : V), G.Adj (C i) v ↔ v = C (i - 1) ∨ v = C (i + 1) := by
    intro i v
    have hne : C (i - 1) ≠ C (i + 1) := fun h => by
      have h1 : i - 1 = i + 1 := hC_inj h
      fin_cases i <;> exact absurd h1 (by decide)
    have hN := neighborFinset_eq_pair_of_deg_two (hC_deg2 i) (hC_adj_pred i) (hC_adj_succ i) hne
    rw [← G.mem_neighborFinset, hN, mem_insert, mem_singleton]
  have hC_surj : Function.Surjective C := by
    intro v
    obtain ⟨w⟩ := hconn (C 0) v
    have hmem : ∀ {u wv : V} (p : G.Walk u wv), (∃ i, C i = u) → ∃ j, C j = wv := by
      intro u wv p
      induction p with
      | nil => exact id
      | @cons u₁ u₂ u₃ hadj _ ih =>
        rintro ⟨i, rfl⟩
        rcases (hC_nb i u₂).mp hadj with rfl | rfl
        · exact ih ⟨i - 1, rfl⟩
        · exact ih ⟨i + 1, rfl⟩
    exact hmem w ⟨0, rfl⟩
  let eqv : Fin 9 ≃ V := Equiv.ofBijective C ⟨hC_inj, hC_surj⟩
  let iso : cycleGraph 9 ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := fun {i j} => by
        change G.Adj (C i) (C j) ↔ (cycleGraph 9).Adj i j
        rw [hC_nb i (C j), cycleGraph_adj]
        constructor
        · rintro (h | h)
          · left; have := hC_inj h; subst this; fin_cases i <;> decide
          · right; have := hC_inj h; subst this; fin_cases i <;> decide
        · rintro (h | h)
          · left; congr 1; exact eq_sub_of_add_eq (eq_add_of_sub_eq' h).symm
          · right; congr 1; exact eq_add_of_sub_eq' h }
  exact ⟨iso.symm⟩

/-- **Girth-8 Blocked Center Lemma:**
In a well-ve-covered graph with `δ(G) ≥ 2` and `egirth G ≥ 8`, given a 9-cycle
`d - a - x - e - p - q - f - y - b - d` with `d, e, f ∈ D`, `deg(d) = deg(e) = 2`,
and any extra neighbor `t ∈ N(f) \ {q, y}`, there exists a blocked center `h ∈ D \ {d, e, f}`
of degree `2` with neighbors `u, v` such that `a ~ u` and `t ~ v`. -/
private lemma nineCycle_blocked_center [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hwvc : IsWellVeCovered G) (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hD : IsEfficientDom G D) (hDmin : IsMinIndepVeDominating G D)
    {d a x e p q f y b t : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hdeg_d : G.degree d = 2) (hdeg_e : G.degree e = 2)
    (hnd : [d, a, x, e, p, q, f, y, b].Nodup)
    (hda : G.Adj d a) (hax : G.Adj a x) (hxe : G.Adj x e) (hep : G.Adj e p)
    (hpq : G.Adj p q) (hqf : G.Adj q f) (hfy : G.Adj f y) (hyb : G.Adj y b) (hbd : G.Adj b d)
    (hft : G.Adj f t) (htq : t ≠ q) (hty : t ≠ y) :
    ∃ h ∈ D, h ≠ d ∧ h ≠ e ∧ h ≠ f ∧ G.degree h = 2 ∧
      ∃ u v : V, u ≠ v ∧ G.Adj h u ∧ G.Adj h v ∧ G.Adj a u ∧ G.Adj t v := by
  classical
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd'
  have hde : d ≠ e := hnd'.1.2.2.1
  have hdf : d ≠ f := hnd'.1.2.2.2.2.2.1
  have hef : e ≠ f := hnd'.2.2.2.1.2.2.1
  have hab : a ≠ b := hnd'.2.1.2.2.2.2.2.2
  have hxp : x ≠ p := hnd'.2.2.1.2.1
  have hqy : q ≠ y := hnd'.2.2.2.2.2.1.2.1
  have hNd : G.neighborFinset d = {a, b} := neighborFinset_eq_pair_of_deg_two hdeg_d hda hbd.symm hab
  have hNe : G.neighborFinset e = {x, p} := neighborFinset_eq_pair_of_deg_two hdeg_e hxe.symm hep hxp
  have hDE : ∀ u v, G.Adj d u → G.Adj e v → G.Adj u v → u = a ∧ v = x :=
    fun u v hu hv huv => lemma_3_7_at_most_one_edge hg hD hdD heD hde hu hda hv hxe.symm huv hax
  have hEF : ∀ u v, G.Adj e u → G.Adj f v → G.Adj u v → u = p ∧ v = q :=
    fun u v hu hv huv => lemma_3_7_at_most_one_edge hg hD heD hfD hef hu hep hv hqf.symm huv hpq
  have hDF : ∀ u v, G.Adj d u → G.Adj f v → G.Adj u v → u = b ∧ v = y :=
    fun u v hu hv huv => lemma_3_7_at_most_one_edge hg hD hdD hfD hdf hu hbd.symm hv hfy huv hyb.symm
  have ha_nD : a ∉ D := efficientDom_adj_notMem hD hdD hda
  have hb_nD : b ∉ D := efficientDom_adj_notMem hD hdD hbd.symm
  have hp_nD : p ∉ D := efficientDom_adj_notMem hD heD hep
  have ht_nD : t ∉ D := efficientDom_adj_notMem hD hfD hft
  have hx_nD : x ∉ D := efficientDom_adj_notMem hD heD hxe.symm
  have hta : t ≠ a := (efficientDom_adj_ne_of_ne hD hdD hfD hdf hda hft).symm
  have htb : t ≠ b := (efficientDom_adj_ne_of_ne hD hdD hfD hdf hbd.symm hft).symm
  have htp : t ≠ p := (efficientDom_adj_ne_of_ne hD heD hfD hef hep hft).symm
  have htx : t ≠ x := (efficientDom_adj_ne_of_ne hD heD hfD hef hxe.symm hft).symm
  have hap : ¬ G.Adj a p := fun h => hxp (hDE a p hda hep h).2.symm
  have hbp : ¬ G.Adj b p := fun h => hab (hDE b p hbd.symm hep h).1.symm
  have hat : ¬ G.Adj a t := fun h => hab (hDF a t hda hft h).1
  have hbt : ¬ G.Adj b t := fun h => hty (hDF b t hbd.symm hft h).2
  have hpt : ¬ G.Adj p t := fun h => htq (hEF p t hep hft h).2
  have hab_nadj : ¬ G.Adj a b := lemma_3_7_block_indep hg hda hbd.symm
  -- Define blocked centers B ⊆ D \ {d, e, f} and the replacement set S'.
  let B : Finset V :=
    (D \ {d, e, f}).filter (fun h => ∀ u : V, G.Adj h u → G.Adj a u ∨ G.Adj b u ∨ G.Adj p u ∨ G.Adj t u)
  let S' : Finset V := (D \ ({d, e, f} ∪ B)) ∪ {a, b, p, t}
  have hS'_ind : IsIndepFinset G S' := by
    intro u hu v hv hadj
    simp only [S', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hu hv
    rcases hu with ⟨huD, ⟨hune, _⟩⟩ | (rfl | rfl | rfl | rfl) <;>
      rcases hv with ⟨hvD, ⟨hvne, _⟩⟩ | (rfl | rfl | rfl | rfl)
    · exact isEfficientDom_indep hD u huD v hvD hadj
    · exact hune.1 (efficientDom_center_unique hD huD hdD hadj hda)
    · exact hune.1 (efficientDom_center_unique hD huD hdD hadj hbd.symm)
    · exact hune.2.1 (efficientDom_center_unique hD huD heD hadj hep)
    · exact hune.2.2 (efficientDom_center_unique hD huD hfD hadj hft)
    · exact hvne.1 (efficientDom_center_unique hD hvD hdD hadj.symm hda)
    · exact G.ne_of_adj hadj rfl
    · exact hab_nadj hadj
    · exact hap hadj
    · exact hat hadj
    · exact hvne.1 (efficientDom_center_unique hD hvD hdD hadj.symm hbd.symm)
    · exact hab_nadj hadj.symm
    · exact G.ne_of_adj hadj rfl
    · exact hbp hadj
    · exact hbt hadj
    · exact hvne.2.1 (efficientDom_center_unique hD hvD heD hadj.symm hep)
    · exact hap hadj.symm
    · exact hbp hadj.symm
    · exact G.ne_of_adj hadj rfl
    · exact hpt hadj
    · exact hvne.2.2 (efficientDom_center_unique hD hvD hfD hadj.symm hft)
    · exact hat hadj.symm
    · exact hbt hadj.symm
    · exact hpt hadj.symm
    · exact G.ne_of_adj hadj rfl
  have hS'_ve : IsVeDominating G S' := by
    rw [isVeDominating_iff_compl_indep]
    -- Any vertex not dominated by S' either lies in N(f) or in B.
    have hundom : ∀ w : V, ¬ SetDominatesVertex G S' w → G.Adj f w ∨ w ∈ B := by
      intro w hno
      obtain ⟨h, hhD, hdom⟩ := hD.1 w
      by_cases h1 : h = d
      · rw [h1] at hdom; exfalso
        rcases hdom with rfl | hdw
        · exact hno ⟨a, by simp [S'], Or.inr hda.symm⟩
        · have hw : w = a ∨ w = b := by
            simpa [hNd, mem_insert, mem_singleton] using (G.mem_neighborFinset d w).mpr hdw
          rcases hw with hw | hw
          · exact hno ⟨a, by simp [S'], Or.inl hw.symm⟩
          · exact hno ⟨b, by simp [S'], Or.inl hw.symm⟩
      · by_cases h2 : h = e
        · rw [h2] at hdom; exfalso
          rcases hdom with rfl | hew
          · exact hno ⟨p, by simp [S'], Or.inr hep.symm⟩
          · have hw : w = x ∨ w = p := by
              simpa [hNe, mem_insert, mem_singleton] using (G.mem_neighborFinset e w).mpr hew
            rcases hw with hw | hw
            · exact hno ⟨a, by simp [S'], Or.inr (hw ▸ hax)⟩
            · exact hno ⟨p, by simp [S'], Or.inl hw.symm⟩
        · by_cases h3 : h = f
          · rw [h3] at hdom
            rcases hdom with rfl | hfw
            · exact absurd ⟨t, by simp [S'], Or.inr hft.symm⟩ hno
            · exact Or.inl hfw
          · by_cases hB : h ∈ B
            · rcases hdom with rfl | hhw
              · exact Or.inr hB
              · exfalso
                rcases (mem_filter.mp hB).2 w hhw with h4 | h4 | h4 | h4
                · exact hno ⟨a, by simp [S'], Or.inr h4⟩
                · exact hno ⟨b, by simp [S'], Or.inr h4⟩
                · exact hno ⟨p, by simp [S'], Or.inr h4⟩
                · exact hno ⟨t, by simp [S'], Or.inr h4⟩
            · exfalso
              exact hno ⟨h, mem_union_left _ (mem_sdiff.mpr ⟨hhD, by simp [h1, h2, h3, hB]⟩), hdom⟩
    intro u w hadj
    by_contra hboth; push Not at hboth
    rcases hundom u hboth.1 with hfu | huB <;> rcases hundom w hboth.2 with hfw | hwB
    · exact lemma_3_7_block_indep hg hfu hfw hadj
    · have hwD := (mem_sdiff.mp (mem_filter.mp hwB).1).1
      have hwf : w ≠ f := by
        have := (mem_sdiff.mp (mem_filter.mp hwB).1).2
        simp only [mem_insert, mem_singleton, not_or] at this
        exact this.2.2
      exact hwf (efficientDom_center_unique hD hwD hfD hadj.symm hfu)
    · have huD := (mem_sdiff.mp (mem_filter.mp huB).1).1
      have huf : u ≠ f := by
        have := (mem_sdiff.mp (mem_filter.mp huB).1).2
        simp only [mem_insert, mem_singleton, not_or] at this
        exact this.2.2
      exact huf (efficientDom_center_unique hD huD hfD hadj hfw)
    · exact isEfficientDom_indep hD u (mem_sdiff.mp (mem_filter.mp huB).1).1
        w (mem_sdiff.mp (mem_filter.mp hwB).1).1 hadj
  have hS'_min : IsMinIndepVeDominating G S' := by
    rw [isMinIndepVeDominating_iff_privateEdge hS'_ind hS'_ve]
    intro s hs
    simp only [S', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hs
    rcases hs with ⟨hsD, ⟨hsne, hsnB⟩⟩ | (hs_eq | hs_eq | hs_eq | hs_eq)
    · -- s ∈ D \ ({d, e, f} ∪ B): pick u ∈ N(s) not adjacent to a, b, p, t.
      have hmem : s ∈ D \ {d, e, f} := mem_sdiff.mpr ⟨hsD, by simp [hsne]⟩
      have hnot : ¬ ∀ u, G.Adj s u → G.Adj a u ∨ G.Adj b u ∨ G.Adj p u ∨ G.Adj t u :=
        fun hall => hsnB (mem_filter.mpr ⟨hmem, hall⟩)
      push Not at hnot
      obtain ⟨u, hsu, hnau, hnbu, hnpu, hntu⟩ := hnot
      refine ⟨s, u, hsu, mem_union_left _ (mem_sdiff.mpr ⟨hsD, by simp [hsne, hsnB]⟩), Or.inl rfl,
        fun s' hs' hve' => ?_⟩
      rw [veDominatesEdge_iff_dom] at hve'
      simp only [S', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hs'
      rcases hs' with ⟨hs'D, _⟩ | (rfl | rfl | rfl | rfl)
      · by_contra hne
        rcases hve' with h1 | h2
        · exact hD.2 s' hs'D s hsD hne s ⟨h1, Or.inl rfl⟩
        · exact hD.2 s' hs'D s hsD hne u ⟨h2, Or.inr hsu⟩
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact ha_nD hsD
        · exact hsne.1 (efficientDom_center_unique hD hsD hdD h1.symm hda)
        · exact hsne.1 (efficientDom_center_unique hD hsD hdD hsu hda)
        · exact hnau h2
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact hb_nD hsD
        · exact hsne.1 (efficientDom_center_unique hD hsD hdD h1.symm hbd.symm)
        · exact hsne.1 (efficientDom_center_unique hD hsD hdD hsu hbd.symm)
        · exact hnbu h2
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact hp_nD hsD
        · exact hsne.2.1 (efficientDom_center_unique hD hsD heD h1.symm hep)
        · exact hsne.2.1 (efficientDom_center_unique hD hsD heD hsu hep)
        · exact hnpu h2
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact ht_nD hsD
        · exact hsne.2.2 (efficientDom_center_unique hD hsD hfD h1.symm hft)
        · exact hsne.2.2 (efficientDom_center_unique hD hsD hfD hsu hft)
        · exact hntu h2
    · -- s = a: private edge a ~ x.
      rw [hs_eq]
      refine ⟨a, x, hax, by simp [S'], Or.inl rfl, fun s' hs' hve' => ?_⟩
      rw [veDominatesEdge_iff_dom] at hve'
      simp only [S', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hs'
      rcases hs' with ⟨hs'D, ⟨hs'ne, _⟩⟩ | (hs'eq | hs'eq | hs'eq | hs'eq)
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact ha_nD hs'D
        · exact hs'ne.1 (efficientDom_center_unique hD hs'D hdD h1 hda)
        · exact hx_nD hs'D
        · exact hs'ne.2.1 (efficientDom_center_unique hD hs'D heD h2 hxe.symm)
      · exact hs'eq
      · exfalso; rw [hs'eq] at hve'; rcases hve' with (h1 | h1) | (h2 | h2)
        · exact hab h1.symm
        · exact hab_nadj h1.symm
        · exact hnd'.2.2.1.2.2.2.2.2 h2.symm
        · exact hab (hDE b x hbd.symm hxe.symm h2).1.symm
      · exfalso; rw [hs'eq] at hve'; rcases hve' with (h1 | h1) | (h2 | h2)
        · exact hnd'.2.1.2.2.1 h1.symm
        · exact hap h1.symm
        · exact hxp h2.symm
        · exact lemma_3_7_block_indep hg hep hxe.symm h2
      · exfalso; rw [hs'eq] at hve'; rcases hve' with (h1 | h1) | (h2 | h2)
        · exact hta h1
        · exact hat h1.symm
        · exact htx h2
        · exact hxp (hEF x t hxe.symm hft h2.symm).1
    · -- s = b: private edge b ~ y.
      rw [hs_eq]
      refine ⟨b, y, hyb.symm, by simp [S'], Or.inl rfl, fun s' hs' hve' => ?_⟩
      rw [veDominatesEdge_iff_dom] at hve'
      simp only [S', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hs'
      rcases hs' with ⟨hs'D, ⟨hs'ne, _⟩⟩ | (hs'eq | hs'eq | hs'eq | hs'eq)
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact hb_nD hs'D
        · exact hs'ne.1 (efficientDom_center_unique hD hs'D hdD h1 hbd.symm)
        · exact efficientDom_adj_notMem hD hfD hfy hs'D
        · exact hs'ne.2.2 (efficientDom_center_unique hD hs'D hfD h2 hfy)
      · exfalso; rw [hs'eq] at hve'; rcases hve' with (h1 | h1) | (h2 | h2)
        · exact hab h1
        · exact hab_nadj h1
        · exact hnd'.2.1.2.2.2.2.2.1 h2
        · exact hab (hDF a y hda hfy h2).1
      · exact hs'eq
      · exfalso; rw [hs'eq] at hve'; rcases hve' with (h1 | h1) | (h2 | h2)
        · exact hnd'.2.2.2.2.1.2.2.2 h1
        · exact hbp h1.symm
        · exact hnd'.2.2.2.2.1.2.2.1 h2
        · exact hqy (hEF p y hep hfy h2).2.symm
      · exfalso; rw [hs'eq] at hve'; rcases hve' with (h1 | h1) | (h2 | h2)
        · exact htb h1
        · exact hbt h1.symm
        · exact hty h2
        · exact lemma_3_7_block_indep hg hft hfy h2
    · -- s = p: private edge e ~ p.
      rw [hs_eq]
      refine ⟨e, p, hep, by simp [S'], Or.inr (Or.inr (Or.inl rfl)), fun s' hs' hve' => ?_⟩
      rw [veDominatesEdge_iff_dom] at hve'
      simp only [S', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hs'
      rcases hs' with ⟨hs'D, ⟨hs'ne, _⟩⟩ | (rfl | rfl | rfl | rfl)
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact hs'ne.2.1 rfl
        · exact isEfficientDom_indep hD s' hs'D e heD h1
        · exact hp_nD hs'D
        · exact hs'ne.2.1 (efficientDom_center_unique hD hs'D heD h2 hep)
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact ha_nD heD
        · exact hde (efficientDom_center_unique hD hdD heD hda h1.symm)
        · exact hnd'.2.1.2.2.1 rfl
        · exact hap h2
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact hb_nD heD
        · exact hde (efficientDom_center_unique hD hdD heD hbd.symm h1.symm)
        · exact hnd'.2.2.2.2.1.2.2.2.symm rfl
        · exact hbp h2
      · rfl
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact ht_nD heD
        · exact hef (efficientDom_center_unique hD heD hfD h1.symm hft)
        · exact htp rfl
        · exact hpt h2.symm
    · -- s = t: private edge f ~ t.
      rw [hs_eq]
      refine ⟨f, t, hft, by simp [S'], Or.inr (Or.inr (Or.inl rfl)), fun s' hs' hve' => ?_⟩
      rw [veDominatesEdge_iff_dom] at hve'
      simp only [S', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hs'
      rcases hs' with ⟨hs'D, ⟨hs'ne, _⟩⟩ | (rfl | rfl | rfl | rfl)
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact hs'ne.2.2 rfl
        · exact isEfficientDom_indep hD s' hs'D f hfD h1
        · exact ht_nD hs'D
        · exact hs'ne.2.2 (efficientDom_center_unique hD hs'D hfD h2 hft)
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact ha_nD hfD
        · exact hdf (efficientDom_center_unique hD hdD hfD hda h1.symm)
        · exact hta.symm rfl
        · exact hat h2
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact hb_nD hfD
        · exact hdf (efficientDom_center_unique hD hdD hfD hbd.symm h1.symm)
        · exact htb.symm rfl
        · exact hbt h2
      · exfalso; rcases hve' with (rfl | h1) | (rfl | h2)
        · exact hp_nD hfD
        · exact hef (efficientDom_center_unique hD heD hfD hep h1.symm)
        · exact htp.symm rfl
        · exact hpt h2
      · rfl
  -- Well-ve-coveredness forces S'.card = D.card, hence B.card = 1!
  have hS'_card : S'.card = D.card := hwvc S' D hS'_min hDmin
  have hB_card : B.card = 1 := by
    have hdef_sub : ({d, e, f} : Finset V) ⊆ D := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hB_sub : B ⊆ D := fun w hw => (mem_sdiff.mp (mem_filter.mp hw).1).1
    have hdefB_disj : Disjoint ({d, e, f} : Finset V) B := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      exact (mem_sdiff.mp (mem_filter.mp hw2).1).2 hw1
    have hdef_card : ({d, e, f} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hde, hdf]), card_pair hef]
    have habpt_card : ({a, b, p, t} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hnd'.2.1.2.2.1, hta.symm]),
        card_insert_of_notMem (by simp [hnd'.2.2.2.2.1.2.2.2.symm, htb.symm]),
        card_pair htp.symm]
    have hS'_disj : Disjoint (D \ ({d, e, f} ∪ B)) {a, b, p, t} := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [mem_insert, mem_singleton] at hw2
      rcases hw2 with rfl | rfl | rfl | rfl
      · exact ha_nD (mem_sdiff.mp hw1).1
      · exact hb_nD (mem_sdiff.mp hw1).1
      · exact hp_nD (mem_sdiff.mp hw1).1
      · exact ht_nD (mem_sdiff.mp hw1).1
    have hsub : {d, e, f} ∪ B ⊆ D := union_subset hdef_sub hB_sub
    have hle : ({d, e, f} ∪ B).card ≤ D.card := card_le_card hsub
    rw [card_union_of_disjoint hS'_disj, card_sdiff_of_subset hsub,
      card_union_of_disjoint hdefB_disj, hdef_card, habpt_card] at hS'_card
    rw [card_union_of_disjoint hdefB_disj, hdef_card] at hle
    omega
  obtain ⟨h, hhB⟩ := card_pos.mp (by omega : 0 < B.card)
  have hhD : h ∈ D := (mem_sdiff.mp (mem_filter.mp hhB).1).1
  have hh_not3 : h ∉ ({d, e, f} : Finset V) := (mem_sdiff.mp (mem_filter.mp hhB).1).2
  simp only [mem_insert, mem_singleton, not_or, ← ne_eq] at hh_not3
  obtain ⟨hhd, hhe, hhf⟩ := hh_not3
  have hh_cov : ∀ u : V, G.Adj h u → G.Adj a u ∨ G.Adj b u ∨ G.Adj p u ∨ G.Adj t u :=
    (mem_filter.mp hhB).2
  -- Helper: any neighbor of h is distinct from all vertices in N[d], N[e], N[f].
  have hu_ne : ∀ {u : V}, G.Adj h u →
      u ≠ d ∧ u ≠ a ∧ u ≠ b ∧ u ≠ e ∧ u ≠ x ∧ u ≠ p ∧ u ≠ f ∧ u ≠ q ∧ u ≠ y ∧ u ≠ t := by
    intro u hhu
    have hu_nD := efficientDom_adj_notMem hD hhD hhu
    exact ⟨fun h0 => hu_nD (h0 ▸ hdD),
      efficientDom_adj_ne_of_ne hD hhD hdD hhd hhu hda,
      efficientDom_adj_ne_of_ne hD hhD hdD hhd hhu hbd.symm,
      fun h0 => hu_nD (h0 ▸ heD),
      efficientDom_adj_ne_of_ne hD hhD heD hhe hhu hxe.symm,
      efficientDom_adj_ne_of_ne hD hhD heD hhe hhu hep,
      fun h0 => hu_nD (h0 ▸ hfD),
      efficientDom_adj_ne_of_ne hD hhD hfD hhf hhu hqf.symm,
      efficientDom_adj_ne_of_ne hD hhD hfD hhf hhu hfy,
      efficientDom_adj_ne_of_ne hD hhD hfD hhf hhu hft⟩
  -- Exclude forbidden pairs of attachments to N(h) using cycles of length ≤ 7.
  have hno_ap : ∀ {u v : V}, G.Adj h u → G.Adj h v → G.Adj a u → G.Adj p v → False := by
    intro u v hhu hhv hau hpv
    have hu := hu_ne hhu; have hv := hu_ne hhv
    by_cases huv : u = v
    · subst v
      exact no_cycle_5 hg hax hxe hep hpv hau.symm
        hnd'.2.1.2.1 hnd'.2.1.2.2.1 hxp hu.2.2.2.2.1.symm hu.2.2.2.1.symm
    · refine no_cycle_7 hg hax hxe hep hpv hhv.symm hhu hau.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hnd'.2.1.1, hnd'.2.1.2.1, hnd'.2.1.2.2.1, hv.2.1.symm, fun h0 => ha_nD (h0 ▸ hhD), hu.2.1.symm⟩,
        ⟨hnd'.2.2.1.1, hxp, hv.2.2.2.2.1.symm, fun h0 => hx_nD (h0 ▸ hhD), hu.2.2.2.2.1.symm⟩,
        ⟨hnd'.2.2.2.1.1, hv.2.2.2.1.symm, hhe.symm, hu.2.2.2.1.symm⟩,
        ⟨hv.2.2.2.2.2.1.symm, fun h0 => hp_nD (h0 ▸ hhD), hu.2.2.2.2.2.1.symm⟩,
        ⟨G.ne_of_adj hhv.symm, Ne.symm huv⟩, G.ne_of_adj hhu⟩
  have hno_bt : ∀ {u v : V}, G.Adj h u → G.Adj h v → G.Adj b u → G.Adj t v → False := by
    intro u v hhu hhv hbu htv
    have hu := hu_ne hhu; have hv := hu_ne hhv
    by_cases huv : u = v
    · subst v
      exact no_cycle_5 hg hyb.symm hfy.symm hft htv hbu.symm
        hnd'.2.2.2.2.2.2.1.2.symm htb.symm hty.symm hu.2.2.2.2.2.2.2.2.1.symm hu.2.2.2.2.2.2.1.symm
    · refine no_cycle_7 hg hyb.symm hfy.symm hft htv hhv.symm hhu hbu.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hnd'.2.2.2.2.2.2.2.symm, hnd'.2.2.2.2.2.2.1.2.symm, htb.symm, hv.2.2.1.symm,
          fun h0 => hb_nD (h0 ▸ hhD), hu.2.2.1.symm⟩,
        ⟨hnd'.2.2.2.2.2.2.1.1.symm, hty.symm, hv.2.2.2.2.2.2.2.2.1.symm,
          fun h0 => efficientDom_adj_notMem hD hfD hfy (h0 ▸ hhD), hu.2.2.2.2.2.2.2.2.1.symm⟩,
        ⟨G.ne_of_adj hft, hv.2.2.2.2.2.2.1.symm, hhf.symm, hu.2.2.2.2.2.2.1.symm⟩,
        ⟨hv.2.2.2.2.2.2.2.2.2.symm, fun h0 => ht_nD (h0 ▸ hhD), hu.2.2.2.2.2.2.2.2.2.symm⟩,
        ⟨G.ne_of_adj hhv.symm, Ne.symm huv⟩, G.ne_of_adj hhu⟩
  have hno_pt : ∀ {u v : V}, G.Adj h u → G.Adj h v → G.Adj p u → G.Adj t v → False := by
    intro u v hhu hhv hpu htv
    have hu := hu_ne hhu; have hv := hu_ne hhv
    by_cases huv : u = v
    · subst v
      exact no_cycle_5 hg hpq hqf hft htv hpu.symm
        hnd'.2.2.2.2.1.2.1 htp.symm htq.symm hu.2.2.2.2.2.2.2.1.symm hu.2.2.2.2.2.2.1.symm
    · refine no_cycle_7 hg hpq hqf hft htv hhv.symm hhu hpu.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hnd'.2.2.2.2.1.1, hnd'.2.2.2.2.1.2.1, htp.symm, hv.2.2.2.2.2.1.symm,
          fun h0 => hp_nD (h0 ▸ hhD), hu.2.2.2.2.2.1.symm⟩,
        ⟨hnd'.2.2.2.2.2.1.1, htq.symm, hv.2.2.2.2.2.2.2.1.symm,
          fun h0 => efficientDom_adj_notMem hD hfD hqf.symm (h0 ▸ hhD), hu.2.2.2.2.2.2.2.1.symm⟩,
        ⟨G.ne_of_adj hft, hv.2.2.2.2.2.2.1.symm, hhf.symm, hu.2.2.2.2.2.2.1.symm⟩,
        ⟨hv.2.2.2.2.2.2.2.2.2.symm, fun h0 => ht_nD (h0 ▸ hhD), hu.2.2.2.2.2.2.2.2.2.symm⟩,
        ⟨G.ne_of_adj hhv.symm, Ne.symm huv⟩, G.ne_of_adj hhu⟩
  -- Girth-8 killer for {b, p}: D' = (D \ {d, e, h}) ∪ {b, x, v} is efficient, forcing deg(b) = 2,
  -- contradicting {d, y, u} ⊆ N(b)!
  have hno_bp : ∀ {u v : V}, G.Adj h u → G.Adj h v → G.Adj b u → G.Adj p v → False := by
    intro u v hhu hhv hbu hpv
    have hu := hu_ne hhu; have hv := hu_ne hhv
    by_cases huv : u = v
    · subst v
      refine no_cycle_6 hg hyb.symm hfy.symm hqf.symm hpq.symm hpv hbu.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hnd'.2.2.2.2.2.2.2.symm, hnd'.2.2.2.2.2.2.1.2.symm, hnd'.2.2.2.2.2.1.2.2.symm,
          hnd'.2.2.2.2.1.2.2.2.symm, hu.2.2.1.symm⟩,
        ⟨hnd'.2.2.2.2.2.2.1.1.symm, hqy.symm, hnd'.2.2.2.2.1.2.2.1.symm, hu.2.2.2.2.2.2.2.2.1.symm⟩,
        ⟨hnd'.2.2.2.2.2.1.1.symm, hnd'.2.2.2.2.1.2.1.symm, hu.2.2.2.2.2.2.1.symm⟩,
        ⟨hnd'.2.2.2.2.1.1.symm, hu.2.2.2.2.2.2.2.1.symm⟩, hu.2.2.2.2.2.1.symm⟩
    · -- First show N(h) = {u, v}, so deg(h) = 2.
      have hNh : G.neighborFinset h = {u, v} := by
        ext w; simp only [G.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · intro hhw
          rcases hh_cov w hhw with haw | hbw | hpw | htw
          · exact Or.inl (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hda hbd.symm hhw hhu haw hbu).2
          · exact Or.inl (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hbd.symm hbd.symm hhw hhu hbw hbu).2
          · exact Or.inr (lemma_3_7_at_most_one_edge hg hD heD hhD hhe.symm hep hep hhw hhv hpw hpv).2
          · exact absurd (hno_bt hhu hhw hbu htw) id
        · rintro (rfl | rfl) <;> assumption
      have hdeg_h : G.degree h = 2 := by rw [← G.card_neighborFinset_eq_degree, hNh, card_pair huv]
      let D' : Finset V := (D \ {d, e, h}) ∪ {b, x, v}
      have hD'_ind : IsIndepFinset G D' := by
        have hbx : ¬ G.Adj b x := fun h0 => hab (hDE b x hbd.symm hxe.symm h0).1.symm
        have hbv : ¬ G.Adj b v := fun h0 => huv (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hbd.symm hbd.symm hhu hhv hbu h0).2
        have hxv : ¬ G.Adj x v := fun h0 => hxp (lemma_3_7_at_most_one_edge hg hD heD hhD hhe.symm hxe.symm hep hhv hhv h0 hpv).1
        intro w₁ hw₁ w₂ hw₂ hadj
        simp only [D', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hw₁ hw₂
        rcases hw₁ with ⟨h1D, h1ne⟩ | (rfl | rfl | rfl) <;> rcases hw₂ with ⟨h2D, h2ne⟩ | (rfl | rfl | rfl)
        · exact isEfficientDom_indep hD w₁ h1D w₂ h2D hadj
        · exact h1ne.1 (efficientDom_center_unique hD h1D hdD hadj hbd.symm)
        · exact h1ne.2.1 (efficientDom_center_unique hD h1D heD hadj hxe.symm)
        · exact h1ne.2.2 (efficientDom_center_unique hD h1D hhD hadj hhv)
        · exact h2ne.1 (efficientDom_center_unique hD h2D hdD hadj.symm hbd.symm)
        · exact G.ne_of_adj hadj rfl
        · exact hbx hadj
        · exact hbv hadj
        · exact h2ne.2.1 (efficientDom_center_unique hD h2D heD hadj.symm hxe.symm)
        · exact hbx hadj.symm
        · exact G.ne_of_adj hadj rfl
        · exact hxv hadj
        · exact h2ne.2.2 (efficientDom_center_unique hD h2D hhD hadj.symm hhv)
        · exact hbv hadj.symm
        · exact hxv hadj.symm
        · exact G.ne_of_adj hadj rfl
      have hD'_dom : IsDominating G D' := by
        intro w
        obtain ⟨c, hcD, hdom⟩ := hD.1 w
        by_cases h1 : c = d
        · rw [h1] at hdom
          rcases hdom with rfl | hdw
          · exact ⟨b, by simp [D'], Or.inr hbd⟩
          · have hw : w = a ∨ w = b := by
              simpa [hNd, mem_insert, mem_singleton] using (G.mem_neighborFinset d w).mpr hdw
            rcases hw with hw | hw
            · exact ⟨x, by simp [D'], Or.inr (hw ▸ hax.symm)⟩
            · exact ⟨b, by simp [D'], Or.inl hw.symm⟩
        · by_cases h2 : c = e
          · rw [h2] at hdom
            rcases hdom with rfl | hew
            · exact ⟨x, by simp [D'], Or.inr hxe⟩
            · have hw : w = x ∨ w = p := by
                simpa [hNe, mem_insert, mem_singleton] using (G.mem_neighborFinset e w).mpr hew
              rcases hw with hw | hw
              · exact ⟨x, by simp [D'], Or.inl hw.symm⟩
              · exact ⟨v, by simp [D'], Or.inr (hw ▸ hpv.symm)⟩
          · by_cases h3 : c = h
            · rw [h3] at hdom
              rcases hdom with rfl | hhw
              · exact ⟨v, by simp [D'], Or.inr hhv.symm⟩
              · have hw : w = u ∨ w = v := by
                  simpa [hNh, mem_insert, mem_singleton] using (G.mem_neighborFinset h w).mpr hhw
                rcases hw with hw | hw
                · exact ⟨b, by simp [D'], Or.inr (hw ▸ hbu)⟩
                · exact ⟨v, by simp [D'], Or.inl hw.symm⟩
            · exact ⟨c, mem_union_left _ (mem_sdiff.mpr ⟨hcD, by simp [h1, h2, h3]⟩), hdom⟩
      have hv_nD : v ∉ D := efficientDom_adj_notMem hD hhD hhv
      have hdeh_sub : ({d, e, h} : Finset V) ⊆ D := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hdeh_card : ({d, e, h} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hde, hhd.symm]), card_pair hhe.symm]
      have hbxv_card : ({b, x, v} : Finset V).card = 3 := by
        rw [card_insert_of_notMem (by simp [hnd'.2.2.1.2.2.2.2.2.symm, hv.2.2.1.symm]),
          card_pair hv.2.2.2.2.1.symm]
      have hD'_disj : Disjoint (D \ {d, e, h}) {b, x, v} := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        simp only [mem_insert, mem_singleton] at hw2
        rcases hw2 with rfl | rfl | rfl
        · exact hb_nD (mem_sdiff.mp hw1).1
        · exact hx_nD (mem_sdiff.mp hw1).1
        · exact hv_nD (mem_sdiff.mp hw1).1
      have hD'_card : D'.card = D.card := by
        have hle : 3 ≤ D.card := hdeh_card ▸ card_le_card hdeh_sub
        rw [card_union_of_disjoint hD'_disj, card_sdiff_of_subset hdeh_sub, hdeh_card, hbxv_card]; omega
      have hD'_eff : IsEfficientDom G D' := lemma_3_5 hwvc hg hDmin hD'_ind hD'_dom hD'_card
      have hD_sdiff_D' : D \ D' = {d, e, h} := by
        ext w; simp only [D', mem_sdiff, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hwD, hnot⟩; by_contra hnot3; exact hnot (Or.inl ⟨hwD, hnot3⟩)
        · rintro (hw | hw | hw)
          · rw [hw]; exact ⟨hdD, by simp [hnd'.1.2.2.2.2.2.2.2, hnd'.1.2.1, hv.1.symm]⟩
          · rw [hw]; exact ⟨heD, by simp [hnd'.2.2.2.1.2.2.2.2, hnd'.2.2.1.1.symm, hv.2.2.2.1.symm]⟩
          · rw [hw]; exact ⟨hhD, by
              have hhb : h ≠ b := fun h0 => hb_nD (h0 ▸ hhD)
              have hhx : h ≠ x := fun h0 => hx_nD (h0 ▸ hhD)
              have hhv' : h ≠ v := fun h0 => hv_nD (h0 ▸ hhD)
              simp [hhb, hhx, hhv']⟩
      have hD'_sdiff_D : D' \ D = {b, x, v} := by
        ext w; simp only [D', mem_sdiff, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨hwD, _⟩ | hw, hwnD⟩; exact absurd hwD hwnD; exact hw
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), hb_nD⟩
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hx_nD⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hv_nD⟩
      have hsum := efficientDom_degree_sum_eq hD hD'_eff hD'_card
      rw [hD_sdiff_D', hD'_sdiff_D] at hsum
      rw [sum_insert (by simp [hde, hhd.symm]), sum_pair hhe.symm,
        sum_insert (by simp [hnd'.2.2.1.2.2.2.2.2.symm, hv.2.2.1.symm]),
        sum_pair hv.2.2.2.2.1.symm] at hsum
      have hdb2 : G.degree b = 2 := by
        have := hdeg.trans (G.minDegree_le_degree b)
        have := hdeg.trans (G.minDegree_le_degree x)
        have := hdeg.trans (G.minDegree_le_degree v); omega
      have h3_le : 3 ≤ G.degree b := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub3 : ({d, y, u} : Finset V) ⊆ G.neighborFinset b := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rw [G.mem_neighborFinset]
          rcases hw with rfl | rfl | rfl
          · exact hbd
          · exact hyb.symm
          · exact hbu
        have hcard3 : ({d, y, u} : Finset V).card = 3 := by
          rw [card_insert_of_notMem (by simp [hnd'.1.2.2.2.2.2.2.1, hu.1.symm]),
            card_pair hu.2.2.2.2.2.2.2.2.1.symm]
        exact hcard3 ▸ card_le_card hsub3
      omega
  -- Pick two distinct neighbors u₀, v₀ of h (since deg h ≥ 2).
  have hge2 : 2 ≤ (G.neighborFinset h).card := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg.trans (G.minDegree_le_degree h)
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := one_lt_card.mp (by omega : 1 < (G.neighborFinset h).card)
  rw [G.mem_neighborFinset] at hu₀ hv₀
  -- Eliminate all attachment combinations except {a, t}.
  have hex_at : ∃ u v : V, u ≠ v ∧ G.Adj h u ∧ G.Adj h v ∧ G.Adj a u ∧ G.Adj t v := by
    rcases hh_cov u₀ hu₀ with ha1 | hb1 | hp1 | ht1 <;> rcases hh_cov v₀ hv₀ with ha2 | hb2 | hp2 | ht2
    · exact absurd (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hda hda hu₀ hv₀ ha1 ha2).2 huv₀
    · exact absurd (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hda hbd.symm hu₀ hv₀ ha1 hb2).2 huv₀
    · exact absurd (hno_ap hu₀ hv₀ ha1 hp2) id
    · exact ⟨u₀, v₀, huv₀, hu₀, hv₀, ha1, ht2⟩
    · exact absurd (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hbd.symm hda hu₀ hv₀ hb1 ha2).2 huv₀
    · exact absurd (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hbd.symm hbd.symm hu₀ hv₀ hb1 hb2).2 huv₀
    · exact absurd (hno_bp hu₀ hv₀ hb1 hp2) id
    · exact absurd (hno_bt hu₀ hv₀ hb1 ht2) id
    · exact absurd (hno_ap hv₀ hu₀ ha2 hp1) id
    · exact absurd (hno_bp hv₀ hu₀ hb2 hp1) id
    · exact absurd (lemma_3_7_at_most_one_edge hg hD heD hhD hhe.symm hep hep hu₀ hv₀ hp1 hp2).2 huv₀
    · exact absurd (hno_pt hu₀ hv₀ hp1 ht2) id
    · exact ⟨v₀, u₀, Ne.symm huv₀, hv₀, hu₀, ha2, ht1⟩
    · exact absurd (hno_bt hv₀ hu₀ hb2 ht1) id
    · exact absurd (hno_pt hv₀ hu₀ hp2 ht1) id
    · exact absurd (lemma_3_7_at_most_one_edge hg hD hfD hhD hhf.symm hft hft hu₀ hv₀ ht1 ht2).2 huv₀
  obtain ⟨u, v, huv, hhu, hhv, hau, htv⟩ := hex_at
  -- Show N(h) = {u, v}, so deg(h) = 2.
  have hNh : G.neighborFinset h = {u, v} := by
    ext w; simp only [G.mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · intro hhw
      rcases hh_cov w hhw with haw | hbw | hpw | htw
      · exact Or.inl (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hda hda hhw hhu haw hau).2
      · exact Or.inl (lemma_3_7_at_most_one_edge hg hD hdD hhD hhd.symm hbd.symm hda hhw hhu hbw hau).2
      · exact absurd (hno_ap hhu hhw hau hpw) id
      · exact Or.inr (lemma_3_7_at_most_one_edge hg hD hfD hhD hhf.symm hft hft hhw hhv htw htv).2
    · rintro (rfl | rfl) <;> assumption
  have hdeg_h : G.degree h = 2 := by rw [← G.card_neighborFinset_eq_degree, hNh, card_pair huv]
  exact ⟨h, hhD, hhd, hhe, hhf, hdeg_h, u, v, huv, hhu, hhv, hau, htv⟩

/-- **Simultaneous Exchange:**
Under the hypotheses of Lemma 4.3 with `deg(f) ≥ 3`, the simultaneous exchange `D''`
forces `deg(y) = 2`. -/
private lemma nineCycle_deg_y_eq_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hwvc : IsWellVeCovered G) (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hD : IsEfficientDom G D) (hDmin : IsMinIndepVeDominating G D)
    {d a x e p q f y b : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hdeg_d : G.degree d = 2) (hdeg_e : G.degree e = 2)
    (hnd : [d, a, x, e, p, q, f, y, b].Nodup)
    (hda : G.Adj d a) (hax : G.Adj a x) (hxe : G.Adj x e) (hep : G.Adj e p)
    (hpq : G.Adj p q) (hqf : G.Adj q f) (hfy : G.Adj f y) (hyb : G.Adj y b) (hbd : G.Adj b d) :
    G.degree y = 2 := by
  classical
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd'
  have hde : d ≠ e := hnd'.1.2.2.1
  have hdf : d ≠ f := hnd'.1.2.2.2.2.2.1
  have hef : e ≠ f := hnd'.2.2.2.1.2.2.1
  have hab : a ≠ b := hnd'.2.1.2.2.2.2.2.2
  have hxp : x ≠ p := hnd'.2.2.1.2.1
  have hNd : G.neighborFinset d = {a, b} := neighborFinset_eq_pair_of_deg_two hdeg_d hda hbd.symm hab
  have hDF : ∀ u v, G.Adj d u → G.Adj f v → G.Adj u v → u = b ∧ v = y :=
    fun u v hu hv huv => lemma_3_7_at_most_one_edge hg hD hdD hfD hdf hu hbd.symm hv hfy huv hyb.symm
  let T : Finset V := (G.neighborFinset f).erase y
  have hy_Nf : y ∈ G.neighborFinset f := (G.mem_neighborFinset f y).mpr hfy
  have hT_card : T.card + 1 = G.degree f := by
    rw [card_erase_of_mem hy_Nf, G.card_neighborFinset_eq_degree]
    have := hdeg.trans (G.minDegree_le_degree f); omega
  -- For each t ∈ T, choose (h_t, u_t, v_t) (with q ↦ (e, x, p)).
  have hex_triple : ∀ t : V, ∃ z : V × V × V,
      t ∈ T → z.1 ∈ D ∧ z.1 ≠ d ∧ z.1 ≠ f ∧ G.degree z.1 = 2 ∧
        z.2.1 ≠ z.2.2 ∧ G.Adj z.1 z.2.1 ∧ G.Adj z.1 z.2.2 ∧ G.Adj a z.2.1 ∧ G.Adj t z.2.2 := by
    intro t
    by_cases htT : t ∈ T
    · have hty : t ≠ y := (mem_erase.mp htT).1
      have hft : G.Adj f t := (G.mem_neighborFinset f t).mp (mem_erase.mp htT).2
      by_cases htq : t = q
      · exact ⟨(e, x, p), fun _ => ⟨heD, hde.symm, hef, hdeg_e, hxp, hxe.symm, hep, hax, htq ▸ hpq.symm⟩⟩
      · obtain ⟨h, hhD, hhd, _, hhf, hdegh, u, v, huv, hhu, hhv, hau, htv⟩ :=
          nineCycle_blocked_center hwvc hdeg hg hD hDmin hdD heD hfD hdeg_d hdeg_e hnd
            hda hax hxe hep hpq hqf hfy hyb hbd hft htq hty
        exact ⟨(h, u, v), fun _ => ⟨hhD, hhd, hhf, hdegh, huv, hhu, hhv, hau, htv⟩⟩
    · exact ⟨(e, x, p), fun h => absurd h htT⟩
  choose tr htr using hex_triple
  let hF : V → V := fun t => (tr t).1
  let uF : V → V := fun t => (tr t).2.1
  let vF : V → V := fun t => (tr t).2.2
  have htr' : ∀ t ∈ T, hF t ∈ D ∧ hF t ≠ d ∧ hF t ≠ f ∧ G.degree (hF t) = 2 ∧
      uF t ≠ vF t ∧ G.Adj (hF t) (uF t) ∧ G.Adj (hF t) (vF t) ∧ G.Adj a (uF t) ∧ G.Adj t (vF t) := htr
  -- Injectivity of hF, uF, vF on T.
  have hhF_inj : Set.InjOn hF T := by
    intro s hs t ht heq
    have h1 := htr' s hs; have h2 := htr' t ht
    have hfs : G.Adj f s := (G.mem_neighborFinset f s).mp (mem_erase.mp hs).2
    have hft : G.Adj f t := (G.mem_neighborFinset f t).mp (mem_erase.mp ht).2
    exact (lemma_3_7_at_most_one_edge hg hD hfD h1.1 h1.2.2.1.symm hfs hft
      h1.2.2.2.2.2.2.1 (heq ▸ h2.2.2.2.2.2.2.1) h1.2.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2.2).1
  have huF_inj : Set.InjOn uF T := by
    intro s hs t ht heq
    have h1 := htr' s hs; have h2 := htr' t ht
    exact hhF_inj hs ht (efficientDom_center_unique hD h1.1 h2.1 h1.2.2.2.2.2.1 (heq ▸ h2.2.2.2.2.2.1))
  have hvF_inj : Set.InjOn vF T := by
    intro s hs t ht heq
    have h1 := htr' s hs; have h2 := htr' t ht
    exact hhF_inj hs ht (efficientDom_center_unique hD h1.1 h2.1 h1.2.2.2.2.2.2.1 (heq ▸ h2.2.2.2.2.2.2.1))
  let Hset : Finset V := T.image hF
  let Uset : Finset V := T.image uF
  let Vset : Finset V := T.image vF
  have hH_card : Hset.card = T.card := card_image_of_injOn hhF_inj
  have hU_card : Uset.card = T.card := card_image_of_injOn huF_inj
  have hV_card : Vset.card = T.card := card_image_of_injOn hvF_inj
  have ha_nD : a ∉ D := efficientDom_adj_notMem hD hdD hda
  have hy_nD : y ∉ D := efficientDom_adj_notMem hD hfD hfy
  -- Simultaneous exchange D'' = (D \ ({d, f} ∪ Hset)) ∪ ({a, y} ∪ Vset).
  let D'' : Finset V := (D \ ({d, f} ∪ Hset)) ∪ ({a, y} ∪ Vset)
  have hV_nD : ∀ v ∈ Vset, v ∉ D := by
    intro v hv
    obtain ⟨t, htT, rfl⟩ := mem_image.mp hv
    exact efficientDom_adj_notMem hD (htr' t htT).1 (htr' t htT).2.2.2.2.2.2.1
  have hD''_ind : IsIndepFinset G D'' := by
    have hay : ¬ G.Adj a y := fun h0 => hab (hDF a y hda hfy h0).1
    have hav : ∀ t ∈ T, ¬ G.Adj a (vF t) := fun t ht hadj => by
      have h1 := htr' t ht
      exact h1.2.2.2.2.1 (lemma_3_7_at_most_one_edge hg hD hdD h1.1 h1.2.1.symm
        hda hda h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1 hadj).2
    have hyv : ∀ t ∈ T, ¬ G.Adj y (vF t) := fun t ht hadj => by
      have h1 := htr' t ht
      have hft : G.Adj f t := (G.mem_neighborFinset f t).mp (mem_erase.mp ht).2
      have hty : t ≠ y := (mem_erase.mp ht).1
      exact hty (lemma_3_7_at_most_one_edge hg hD hfD h1.1 h1.2.2.1.symm
        hft hfy h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2 hadj).1
    have hvv : ∀ s ∈ T, ∀ t ∈ T, ¬ G.Adj (vF s) (vF t) := by
      intro s hs t ht hadj
      by_cases hst : s = t
      · subst hst; exact G.ne_of_adj hadj rfl
      · have h1 := htr' s hs; have h2 := htr' t ht
        have hhs_ne : hF s ≠ hF t := fun heq => hst (hhF_inj hs ht heq)
        have hnd7 : [vF s, hF s, uF s, a, uF t, hF t, vF t].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          refine ⟨⟨G.ne_of_adj h1.2.2.2.2.2.2.1.symm, h1.2.2.2.2.1.symm,
              efficientDom_adj_ne_of_ne hD h1.1 hdD h1.2.1 h1.2.2.2.2.2.2.1 hda,
              efficientDom_adj_ne_of_ne hD h1.1 h2.1 hhs_ne h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.1,
              fun h0 => hV_nD (vF s) (mem_image_of_mem vF hs) (h0 ▸ h2.1),
              G.ne_of_adj hadj⟩,
            ⟨G.ne_of_adj h1.2.2.2.2.2.1, fun h0 => ha_nD (h0 ▸ h1.1),
              fun h0 => efficientDom_adj_notMem hD h2.1 h2.2.2.2.2.2.1 (h0 ▸ h1.1),
              hhs_ne, fun h0 => hV_nD (vF t) (mem_image_of_mem vF ht) (h0 ▸ h1.1)⟩,
            ⟨efficientDom_adj_ne_of_ne hD h1.1 hdD h1.2.1 h1.2.2.2.2.2.1 hda,
              efficientDom_adj_ne_of_ne hD h1.1 h2.1 hhs_ne h1.2.2.2.2.2.1 h2.2.2.2.2.2.1,
              fun h0 => efficientDom_adj_notMem hD h1.1 h1.2.2.2.2.2.1 (h0 ▸ h2.1),
              efficientDom_adj_ne_of_ne hD h1.1 h2.1 hhs_ne h1.2.2.2.2.2.1 h2.2.2.2.2.2.2.1⟩,
            ⟨efficientDom_adj_ne_of_ne hD hdD h2.1 h2.2.1.symm hda h2.2.2.2.2.2.1,
              fun h0 => ha_nD (h0 ▸ h2.1),
              efficientDom_adj_ne_of_ne hD hdD h2.1 h2.2.1.symm hda h2.2.2.2.2.2.2.1⟩,
            ⟨G.ne_of_adj h2.2.2.2.2.2.1.symm, h2.2.2.2.2.1⟩,
            G.ne_of_adj h2.2.2.2.2.2.2.1⟩
        exact no_cycle_7 hg h1.2.2.2.2.2.2.1.symm h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1.symm
          h2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.1.symm h2.2.2.2.2.2.2.1 hadj.symm hnd7
    intro w₁ hw₁ w₂ hw₂ hadj
    simp only [D'', mem_union, mem_sdiff, mem_insert, mem_singleton, not_or] at hw₁ hw₂
    rcases hw₁ with ⟨h1D, ⟨⟨h1d, h1f⟩, h1H⟩⟩ | ((rfl | rfl) | h1V) <;>
      rcases hw₂ with ⟨h2D, ⟨⟨h2d, h2f⟩, h2H⟩⟩ | ((rfl | rfl) | h2V)
    · exact isEfficientDom_indep hD w₁ h1D w₂ h2D hadj
    · exact h1d (efficientDom_center_unique hD h1D hdD hadj hda)
    · exact h1f (efficientDom_center_unique hD h1D hfD hadj hfy)
    · obtain ⟨t, htT, rfl⟩ := mem_image.mp h2V
      have heq := efficientDom_center_unique hD h1D (htr' t htT).1 hadj (htr' t htT).2.2.2.2.2.2.1
      exact h1H (heq ▸ mem_image_of_mem hF htT)
    · exact h2d (efficientDom_center_unique hD h2D hdD hadj.symm hda)
    · exact G.ne_of_adj hadj rfl
    · exact hay hadj
    · obtain ⟨t, htT, rfl⟩ := mem_image.mp h2V; exact hav t htT hadj
    · exact h2f (efficientDom_center_unique hD h2D hfD hadj.symm hfy)
    · exact hay hadj.symm
    · exact G.ne_of_adj hadj rfl
    · obtain ⟨t, htT, rfl⟩ := mem_image.mp h2V; exact hyv t htT hadj
    · obtain ⟨t, htT, rfl⟩ := mem_image.mp h1V
      have heq := efficientDom_center_unique hD h2D (htr' t htT).1 hadj.symm (htr' t htT).2.2.2.2.2.2.1
      exact h2H (heq ▸ mem_image_of_mem hF htT)
    · obtain ⟨t, htT, rfl⟩ := mem_image.mp h1V; exact hav t htT hadj.symm
    · obtain ⟨t, htT, rfl⟩ := mem_image.mp h1V; exact hyv t htT hadj.symm
    · obtain ⟨s, hsT, rfl⟩ := mem_image.mp h1V
      obtain ⟨t, htT, rfl⟩ := mem_image.mp h2V
      exact hvv s hsT t htT hadj
  have hD''_dom : IsDominating G D'' := by
    intro w
    obtain ⟨h, hhD, hdom⟩ := hD.1 w
    by_cases h1 : h = d
    · rw [h1] at hdom
      rcases hdom with rfl | hdw
      · exact ⟨a, by simp [D''], Or.inr hda.symm⟩
      · have hw : w = a ∨ w = b := by
          simpa [hNd, mem_insert, mem_singleton] using (G.mem_neighborFinset d w).mpr hdw
        rcases hw with hw | hw
        · exact ⟨a, by simp [D''], Or.inl hw.symm⟩
        · exact ⟨y, by simp [D''], Or.inr (hw ▸ hyb)⟩
    · by_cases h2 : h = f
      · rw [h2] at hdom
        rcases hdom with rfl | hfw
        · exact ⟨y, by simp [D''], Or.inr hfy.symm⟩
        · by_cases hwy : w = y
          · exact ⟨y, by simp [D''], Or.inl hwy.symm⟩
          · have hwT : w ∈ T := mem_erase.mpr ⟨hwy, (G.mem_neighborFinset f w).mpr hfw⟩
            exact ⟨vF w, mem_union_right _ (mem_union_right _ (mem_image_of_mem vF hwT)),
              Or.inr (htr' w hwT).2.2.2.2.2.2.2.2.symm⟩
      · by_cases hH : h ∈ Hset
        · obtain ⟨t, htT, rfl⟩ := mem_image.mp hH
          have ht := htr' t htT
          rcases hdom with rfl | hhw
          · exact ⟨vF t, mem_union_right _ (mem_union_right _ (mem_image_of_mem vF htT)),
              Or.inr ht.2.2.2.2.2.2.1.symm⟩
          · have hNh : G.neighborFinset (hF t) = {uF t, vF t} :=
              neighborFinset_eq_pair_of_deg_two ht.2.2.2.1 ht.2.2.2.2.2.1
                ht.2.2.2.2.2.2.1 ht.2.2.2.2.1
            have hw : w = uF t ∨ w = vF t := by
              simpa [hNh, mem_insert, mem_singleton] using (G.mem_neighborFinset (hF t) w).mpr hhw
            rcases hw with hw | hw
            · exact ⟨a, by simp [D''], Or.inr (hw ▸ ht.2.2.2.2.2.2.2.1)⟩
            · exact ⟨vF t, mem_union_right _ (mem_union_right _ (mem_image_of_mem vF htT)), Or.inl hw.symm⟩
        · exact ⟨h, mem_union_left _ (mem_sdiff.mpr ⟨hhD, by simp [h1, h2, hH]⟩), hdom⟩
  have hrem_sub : {d, f} ∪ Hset ⊆ D := by
    intro w hw; simp only [mem_union, mem_insert, mem_singleton] at hw
    rcases hw with (rfl | rfl) | hH
    · exact hdD
    · exact hfD
    · obtain ⟨t, htT, rfl⟩ := mem_image.mp hH; exact (htr' t htT).1
  have hdfH_disj : Disjoint ({d, f} : Finset V) Hset := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨t, htT, rfl⟩ := mem_image.mp hw2
    simp only [mem_insert, mem_singleton] at hw1
    rcases hw1 with h1 | h1
    · exact (htr' t htT).2.1 h1
    · exact (htr' t htT).2.2.1 h1
  have hayV_disj : Disjoint ({a, y} : Finset V) Vset := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨t, htT, rfl⟩ := mem_image.mp hw2
    simp only [mem_insert, mem_singleton] at hw1
    rcases hw1 with h1 | h1
    · exact efficientDom_adj_ne_of_ne hD (htr' t htT).1 hdD (htr' t htT).2.1
        (htr' t htT).2.2.2.2.2.2.1 hda h1
    · exact efficientDom_adj_ne_of_ne hD (htr' t htT).1 hfD (htr' t htT).2.2.1
        (htr' t htT).2.2.2.2.2.2.1 hfy h1
  have hadd_disj_D : Disjoint D ({a, y} ∪ Vset) := by
    rw [Finset.disjoint_left]; intro w hwD hw2
    simp only [mem_union, mem_insert, mem_singleton] at hw2
    rcases hw2 with (rfl | rfl) | hV
    · exact ha_nD hwD
    · exact hy_nD hwD
    · exact hV_nD w hV hwD
  have hD''_card : D''.card = D.card := by
    have hdisj : Disjoint (D \ ({d, f} ∪ Hset)) ({a, y} ∪ Vset) :=
      Disjoint.mono_left sdiff_subset hadd_disj_D
    have hle : ({d, f} ∪ Hset).card ≤ D.card := card_le_card hrem_sub
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hrem_sub,
      card_union_of_disjoint hdfH_disj, card_pair hdf, hH_card,
      card_union_of_disjoint hayV_disj, card_pair hnd'.2.1.2.2.2.2.2.1, hV_card]
    rw [card_union_of_disjoint hdfH_disj, card_pair hdf, hH_card] at hle
    omega
  have hD''_eff : IsEfficientDom G D'' := lemma_3_5 hwvc hg hDmin hD''_ind hD''_dom hD''_card
  have hD_sdiff : D \ D'' = {d, f} ∪ Hset := by
    ext w
    rw [mem_sdiff]
    constructor
    · rintro ⟨hwD, hnot⟩
      by_contra hnot'
      exact hnot (mem_union_left _ (mem_sdiff.mpr ⟨hwD, hnot'⟩))
    · intro hw
      refine ⟨hrem_sub hw, fun hwD'' => ?_⟩
      rcases mem_union.mp hwD'' with h1 | h2
      · exact (mem_sdiff.mp h1).2 hw
      · exact Finset.disjoint_left.mp hadd_disj_D (hrem_sub hw) h2
  have hD''_sdiff : D'' \ D = {a, y} ∪ Vset := by
    ext w
    rw [mem_sdiff]
    constructor
    · rintro ⟨hwD'', hwnD⟩
      rcases mem_union.mp hwD'' with h1 | h2
      · exact absurd (mem_sdiff.mp h1).1 hwnD
      · exact h2
    · intro hw
      exact ⟨mem_union_right _ hw, fun hwD => Finset.disjoint_left.mp hadd_disj_D hwD hw⟩
  have hsum := efficientDom_degree_sum_eq hD hD''_eff hD''_card
  rw [hD_sdiff, hD''_sdiff, sum_union hdfH_disj, sum_pair hdf,
    sum_union hayV_disj, sum_pair hnd'.2.1.2.2.2.2.2.1] at hsum
  have hsumH : ∑ h ∈ Hset, G.degree h = 2 * T.card := by
    have hconst : ∀ h ∈ Hset, G.degree h = 2 := by
      intro h hh; obtain ⟨t, htT, rfl⟩ := mem_image.mp hh; exact (htr' t htT).2.2.2.1
    rw [sum_congr rfl hconst, sum_const, hH_card, smul_eq_mul, mul_comm]
  have hsumV : 2 * T.card ≤ ∑ v ∈ Vset, G.degree v := by
    calc 2 * T.card = ∑ _v ∈ Vset, 2 := by rw [sum_const, hV_card, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Vset, G.degree v := sum_le_sum (fun v _ => hdeg.trans (G.minDegree_le_degree v))
  have hdeg_a_ge : T.card + 1 ≤ G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : insert d Uset ⊆ G.neighborFinset a := by
      intro w hw; rw [G.mem_neighborFinset]
      rcases mem_insert.mp hw with rfl | hwU
      · exact hda.symm
      · obtain ⟨t, htT, rfl⟩ := mem_image.mp hwU; exact (htr' t htT).2.2.2.2.2.2.2.1
    have hd_nU : d ∉ Uset := by
      intro hdU; obtain ⟨t, htT, hdt⟩ := mem_image.mp hdU
      exact efficientDom_adj_notMem hD (htr' t htT).1 (htr' t htT).2.2.2.2.2.1 (hdt ▸ hdD)
    have hcard : (insert d Uset).card = T.card + 1 := by
      rw [card_insert_of_notMem hd_nU, hU_card]
    exact hcard ▸ card_le_card hsub
  have hdeg_y_ge : 2 ≤ G.degree y := hdeg.trans (G.minDegree_le_degree y)
  omega

/-- **Lemma 4.3 at girth ≥ 8:**
In a connected well-ve-covered graph `G` with `δ(G) ≥ 2` and `egirth G ≥ 8`,
a 9-cycle `d - a - x - e - p - q - f - y - b - d` with `d, e, f ∈ D` and
`deg(d) = deg(e) = 2` forces `G ≃g cycleGraph 9`. -/
private lemma lemma_4_3_girth_8 [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth)
    {D : Finset V} (hD : IsEfficientDom G D) (hDmin : IsMinIndepVeDominating G D)
    {d a x e p q f y b : V}
    (hdD : d ∈ D) (heD : e ∈ D) (hfD : f ∈ D)
    (hdeg_d : G.degree d = 2) (hdeg_e : G.degree e = 2)
    (hnd : [d, a, x, e, p, q, f, y, b].Nodup)
    (hda : G.Adj d a) (hax : G.Adj a x) (hxe : G.Adj x e) (hep : G.Adj e p)
    (hpq : G.Adj p q) (hqf : G.Adj q f) (hfy : G.Adj f y) (hyb : G.Adj y b) (hbd : G.Adj b d) :
    Nonempty (G ≃g cycleGraph 9) := by
  by_cases hdeg_f : G.degree f = 2
  · exact nineCycle_deg_f_eq_two_imp_iso_C9 hconn hwvc hdeg hg hD hDmin
      hdD heD hfD hdeg_d hdeg_e hdeg_f hnd hda hax hxe hep hpq hqf hfy hyb hbd
  · exfalso
    have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, ← ne_eq] at hnd'
    have hqy : q ≠ y := hnd'.2.2.2.2.2.1.2.1
    have hge3 : 3 ≤ G.degree f := by
      have := hdeg.trans (G.minDegree_le_degree f); omega
    have hex_t : ∃ t ∈ G.neighborFinset f, t ≠ q ∧ t ≠ y := by
      have hsub : ({q, y} : Finset V) ⊆ G.neighborFinset f := by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rw [G.mem_neighborFinset]; rcases hw with rfl | rfl; exact hqf.symm; exact hfy
      have hne : ((G.neighborFinset f) \ {q, y}).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree, card_pair hqy]
        omega
      obtain ⟨t, ht⟩ := hne
      have ht' := mem_sdiff.mp ht
      simp only [mem_insert, mem_singleton, not_or] at ht'
      exact ⟨t, ht'.1, ht'.2.1, ht'.2.2⟩
    obtain ⟨t, ht_Nf, htq, hty⟩ := hex_t
    have hft : G.Adj f t := (G.mem_neighborFinset f t).mp ht_Nf
    -- Obtain blocked center h_t with N(h_t) = {u_t, v_t}, a ~ u_t, t ~ v_t.
    obtain ⟨h_t, hh_tD, hhtd, hhte, hhtf, hdeg_ht, u_t, v_t, huv_t, hhtu, hhtv, haut, htvt⟩ :=
      nineCycle_blocked_center hwvc hdeg hg hD hDmin hdD heD hfD hdeg_d hdeg_e hnd
        hda hax hxe hep hpq hqf hfy hyb hbd hft htq hty
    -- Step A: Apply nineCycle_deg_y_eq_two to 9-cycle (h_t, u_t, a, d, b, y, f, t, v_t) to get deg(t) = 2!
    have hnd_A : [h_t, u_t, a, d, b, y, f, t, v_t].Nodup := by
      have hdf : d ≠ f := hnd'.1.2.2.2.2.2.1
      have ha_nD := efficientDom_adj_notMem hD hdD hda
      have hb_nD := efficientDom_adj_notMem hD hdD hbd.symm
      have hy_nD := efficientDom_adj_notMem hD hfD hfy
      have ht_nD := efficientDom_adj_notMem hD hfD hft
      have hu_nD := efficientDom_adj_notMem hD hh_tD hhtu
      have hv_nD := efficientDom_adj_notMem hD hh_tD hhtv
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨G.ne_of_adj hhtu, fun h0 => ha_nD (h0 ▸ hh_tD), hhtd,
          fun h0 => hb_nD (h0 ▸ hh_tD), fun h0 => hy_nD (h0 ▸ hh_tD), hhtf,
          fun h0 => ht_nD (h0 ▸ hh_tD), G.ne_of_adj hhtv⟩,
        ⟨efficientDom_adj_ne_of_ne hD hh_tD hdD hhtd hhtu hda,
          fun h0 => hu_nD (h0 ▸ hdD),
          efficientDom_adj_ne_of_ne hD hh_tD hdD hhtd hhtu hbd.symm,
          efficientDom_adj_ne_of_ne hD hh_tD hfD hhtf hhtu hfy,
          fun h0 => hu_nD (h0 ▸ hfD),
          efficientDom_adj_ne_of_ne hD hh_tD hfD hhtf hhtu hft, huv_t⟩,
        ⟨hnd'.1.1.symm, hnd'.2.1.2.2.2.2.2.2, hnd'.2.1.2.2.2.2.2.1, hnd'.2.1.2.2.2.2.1,
          efficientDom_adj_ne_of_ne hD hdD hfD hdf hda hft,
          efficientDom_adj_ne_of_ne hD hdD hh_tD hhtd.symm hda hhtv⟩,
        ⟨hnd'.1.2.2.2.2.2.2.2, hnd'.1.2.2.2.2.2.2.1, hdf, fun h0 => ht_nD (h0 ▸ hdD),
          fun h0 => hv_nD (h0 ▸ hdD)⟩,
        ⟨hnd'.2.2.2.2.2.2.2.symm, hnd'.2.2.2.2.2.2.1.2.symm,
          efficientDom_adj_ne_of_ne hD hdD hfD hdf hbd.symm hft,
          efficientDom_adj_ne_of_ne hD hdD hh_tD hhtd.symm hbd.symm hhtv⟩,
        ⟨hnd'.2.2.2.2.2.2.1.1.symm, hty.symm,
          efficientDom_adj_ne_of_ne hD hfD hh_tD hhtf.symm hfy hhtv⟩,
        ⟨G.ne_of_adj hft, fun h0 => hv_nD (h0 ▸ hfD)⟩,
        efficientDom_adj_ne_of_ne hD hfD hh_tD hhtf.symm hft hhtv⟩
    have hdeg_t : G.degree t = 2 :=
      nineCycle_deg_y_eq_two hwvc hdeg hg hD hDmin hh_tD hdD hfD hdeg_ht hdeg_d hnd_A
        hhtu haut.symm hda.symm hbd.symm hyb.symm hfy.symm hft htvt hhtv.symm
    -- Step B: Apply nineCycle_blocked_center to 9-cycle (e, x, a, d, b, y, f, q, p) with extra neighbor t!
    have hnd_B : [e, x, a, d, b, y, f, q, p].Nodup := by
      have hperm : [d, a, x, e, p, q, f, y, b].Perm [e, x, a, d, b, y, f, q, p] := by
        rw [List.perm_iff_count]
        intro z
        simp only [List.count_cons, List.count_nil]
        ring
      exact hperm.nodup hnd
    obtain ⟨h', hh'D, _, _, hh'f, _, u', v', huv', hh'u', hh'v', hxu', htv'⟩ :=
      nineCycle_blocked_center hwvc hdeg hg hD hDmin heD hdD hfD hdeg_e hdeg_d hnd_B
        hxe.symm hax.symm hda.symm hbd.symm hyb.symm hfy.symm hqf.symm hpq.symm hep.symm
        hft hty htq
    -- Since deg(t) = 2, N(t) = {f, v_t}, forcing v' = v_t, hence h' = h_t, hence u' = u_t!
    have hNt : G.neighborFinset t = {f, v_t} :=
      neighborFinset_eq_pair_of_deg_two hdeg_t hft.symm htvt
        (fun h0 => efficientDom_adj_notMem hD hh_tD hhtv (h0 ▸ hfD))
    have hv'_mem : v' = f ∨ v' = v_t := by
      simpa [hNt, mem_insert, mem_singleton] using (G.mem_neighborFinset t v').mpr htv'
    have hv'_eq : v' = v_t :=
      hv'_mem.resolve_left (fun h0 => efficientDom_adj_notMem hD hh'D hh'v' (h0 ▸ hfD))
    have hh'_eq : h' = h_t :=
      efficientDom_center_unique hD hh'D hh_tD (hv'_eq ▸ hh'v') hhtv
    have hNht : G.neighborFinset h_t = {u_t, v_t} :=
      neighborFinset_eq_pair_of_deg_two hdeg_ht hhtu hhtv huv_t
    have hu'_mem : u' = u_t ∨ u' = v_t := by
      simpa [hNht, mem_insert, mem_singleton] using (G.mem_neighborFinset h_t u').mpr (hh'_eq ▸ hh'u')
    have hu'_eq : u' = u_t := hu'_mem.resolve_right (hv'_eq ▸ huv')
    -- Now a - x - u_t - a is a triangle!
    exact no_cycle_3 hg hax (hu'_eq ▸ hxu') haut.symm

/-- The extended girth of `cycleGraph 9` is `9`. -/
lemma cycleGraph_nine_egirth : (cycleGraph 9).egirth = 9 := by
  apply le_antisymm
  · exact (cycleGraph.isCycle_cycle (n := 6)).egirth_le_length.trans (by simp)
  · rw [le_egirth]
    intro a w hw
    have hlen3 : 3 ≤ w.length := hw.three_le_length
    -- Every step i < w.length changes the Fin 9 vertex by +1 or -1.
    have hstep : ∀ i : ℕ, i < w.length →
        w.getVert (i + 1) = w.getVert i + 1 ∨ w.getVert (i + 1) = w.getVert i - 1 := by
      intro i hi
      have hadj : (cycleGraph 9).Adj (w.getVert i) (w.getVert (i + 1)) := w.adj_getVert_succ hi
      rw [cycleGraph_adj] at hadj
      rcases hadj with h | h
      · right; exact eq_sub_of_add_eq (eq_add_of_sub_eq' h).symm
      · left; exact eq_add_of_sub_eq' h
    -- Consecutive steps cannot reverse, because w.support.tail.Nodup!
    have hno_rev : ∀ i : ℕ, i + 1 < w.length → w.getVert (i + 2) ≠ w.getVert i := by
      intro i hi heq
      have hnd := hw.support_nodup
      have hlen_tail : w.support.tail.length = w.length := by
        rw [List.length_tail, Walk.length_support]; omega
      have hget : ∀ k : ℕ, (hk : k < w.length) →
          w.support.tail[k]'(by omega) = w.getVert (k + 1) := by
        intro k hk
        rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : w.support.tail[1]'(by omega) = w.support.tail[w.length - 1]'(by omega) := by
          rw [hget 1 (by omega), hget (w.length - 1) (by omega)]
          have hlast : w.length - 1 + 1 = w.length := by omega
          rw [hlast, Walk.getVert_length]
          exact heq.trans (Walk.getVert_zero w)
        have := (List.Nodup.getElem_inj_iff hnd).mp h1
        omega
      · have h1 : w.support.tail[i - 1]'(by omega) = w.support.tail[i + 1]'(by omega) := by
          rw [hget (i - 1) (by omega), hget (i + 1) (by omega)]
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub, heq]
        have := (List.Nodup.getElem_inj_iff hnd).mp h1
        omega
    -- Hence all steps have the same sign (either always +1 or always -1 in Fin 9).
    have hval_add1 : ∀ x : Fin 9, (x + 1).val = (x.val + 1) % 9 := fun x => by
      change (x.val + 1) % 9 = (x.val + 1) % 9; rfl
    have hval_sub1 : ∀ x : Fin 9, (x - 1).val = (x.val + 8) % 9 := fun x => by
      have : x - 1 = x + 8 := by fin_cases x <;> decide
      rw [this]; rfl
    rcases hstep 0 (by omega) with h0 | h0
    · have hprog : ∀ k : ℕ, k ≤ w.length → w.getVert k = a + Fin.ofNat 9 k := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          match k with
          | 0 => simp [Fin.ofNat]
          | 1 => simpa [Fin.ofNat] using h0
          | k' + 2 =>
            have ihk := ih (k' + 1) (by omega) (by omega)
            have ihk' := ih k' (by omega) (by omega)
            rcases hstep (k' + 1) (by omega) with hs | hs
            · rw [hs, ihk]
              apply Fin.ext
              simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one]
              omega
            · exfalso
              have heq : w.getVert (k' + 2) = w.getVert k' := by
                rw [hs, ihk, ihk']
                apply Fin.ext
                rw [hval_sub1]
                simp only [Fin.val_add, Fin.val_ofNat]
                omega
              exact hno_rev k' (by omega) heq
      have hwrap := hprog w.length le_rfl
      rw [Walk.getVert_length] at hwrap
      have hval := congrArg Fin.val hwrap
      simp only [Fin.val_add, Fin.val_ofNat] at hval
      have hmod0 : w.length % 9 = 0 := by omega
      have hle : 9 ≤ w.length := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod0)
      exact_mod_cast hle
    · have hprog : ∀ k : ℕ, k ≤ w.length → w.getVert k = a - Fin.ofNat 9 k := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          match k with
          | 0 => simp [Fin.ofNat]
          | 1 => simpa [Fin.ofNat] using h0
          | k' + 2 =>
            have ihk := ih (k' + 1) (by omega) (by omega)
            have ihk' := ih k' (by omega) (by omega)
            rcases hstep (k' + 1) (by omega) with hs | hs
            · exfalso
              have heq : w.getVert (k' + 2) = w.getVert k' := by
                rw [hs, ihk, ihk']
                apply Fin.ext
                rw [hval_add1]
                simp only [Fin.val_sub, Fin.val_ofNat]
                omega
              exact hno_rev k' (by omega) heq
            · rw [hs, ihk]
              apply Fin.ext
              rw [hval_sub1]
              simp only [Fin.val_sub, Fin.val_ofNat]
              omega
      have hwrap := hprog w.length le_rfl
      rw [Walk.getVert_length] at hwrap
      have hval := congrArg Fin.val hwrap
      simp only [Fin.val_sub, Fin.val_ofNat] at hval
      have hmod0 : w.length % 9 = 0 := by omega
      have hle : 9 ≤ w.length := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod0)
      exact_mod_cast hle

/-- The girth of `cycleGraph 9` is `9`. -/
lemma cycleGraph_nine_girth : (cycleGraph 9).girth = 9 := by
  simp [SimpleGraph.girth, cycleGraph_nine_egirth]

end Lemma43AndMain

/-- **Main Structural Theorem (resolving Conjecture 5.5 of Büyükçolak & Kuenzel, arXiv:2612.08962v1):**
Every finite, simple, connected, well-ve-covered graph `G` with `δ(G) ≥ 2` and `egirth G ≥ 8`
is isomorphic to the 9-cycle `C₉`. -/
theorem wellVeCovered_egirth_ge_eight_iso_C9 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) (hg : (8 : ℕ∞) ≤ G.egirth) :
    Nonempty (G ≃g cycleGraph 9) := by
  have hnoiso : ∀ v : V, ∃ u : V, G.Adj v u := fun v => by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      have := hdeg.trans (G.minDegree_le_degree v); omega
    obtain ⟨u, hu⟩ := card_pos.mp hpos
    exact ⟨u, (G.mem_neighborFinset v u).mp hu⟩
  obtain ⟨D, hD, hDmin⟩ := corollary_3_6 hwvc hnoiso hg
  have hDne : D.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨d, hd, _⟩ := hD.1 v₀
    exact ⟨d, hd⟩
  obtain ⟨r, hrD, hdeg_r⟩ := lemma_3_8 hwvc hdeg hg hD hDne
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp (by
    rw [G.card_neighborFinset_eq_degree, hdeg_r]; omega)
  rw [G.mem_neighborFinset] at hb hc
  obtain ⟨d, a, x, e, p, q, f, y, b', hdD, heD, hfD, hdeg_d, hdeg_e, hnd,
    hda, hax, hxe, hep, hpq, hqf, hfy, hyb', hb'd⟩ :=
    exists_nine_cycle_two_deg_two hconn hwvc hdeg hg hD hDmin hrD hdeg_r hb hc hbc
  exact lemma_4_3_girth_8 hconn hwvc hdeg hg hD hDmin
    hdD heD hfD hdeg_d hdeg_e hnd hda hax hxe hep hpq hqf hfy hyb' hb'd

/-- **Conjecture 5.5 of Büyükçolak & Kuenzel (arXiv:2612.08962v1):**
There is no finite, simple, connected, well-ve-covered graph `G` with `δ(G) ≥ 2` and `g(G) = 8`. -/
theorem conjecture_5_5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) :
    G.girth ≠ 8 := by
  intro hg8
  have heg_ne_top : G.egirth ≠ ⊤ := by
    intro htop
    have : G.girth = 0 := by simp [SimpleGraph.girth, htop]
    omega
  have heg8 : (8 : ℕ∞) ≤ G.egirth := by
    have hcast : (G.girth : ℕ∞) = G.egirth := ENat.natCast_toNat heg_ne_top
    rw [← hcast, hg8]
    exact le_rfl
  obtain ⟨iso⟩ := wellVeCovered_egirth_ge_eight_iso_C9 hconn hwvc hdeg heg8
  have hg9 : G.girth = 9 := iso.girth_eq.trans cycleGraph_nine_girth
  omega

/-- **Corollary (girth classification for `g(G) ≥ 8`):**
Every finite, simple, connected, well-ve-covered graph `G` with `δ(G) ≥ 2` and `g(G) ≥ 8`
has `g(G) = 9` (and in fact is isomorphic to `C₉`). -/
theorem wellVeCovered_girth_ge_eight_eq_nine {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hwvc : IsWellVeCovered G)
    (hdeg : 2 ≤ G.minDegree) (hg : 8 ≤ G.girth) :
    G.girth = 9 := by
  have heg_ne_top : G.egirth ≠ ⊤ := by
    intro htop
    have : G.girth = 0 := by simp [SimpleGraph.girth, htop]
    omega
  have heg8 : (8 : ℕ∞) ≤ G.egirth := by
    have hcast : (G.girth : ℕ∞) = G.egirth := ENat.natCast_toNat heg_ne_top
    rw [← hcast]
    exact_mod_cast hg
  obtain ⟨iso⟩ := wellVeCovered_egirth_ge_eight_iso_C9 hconn hwvc hdeg heg8
  exact iso.girth_eq.trans cycleGraph_nine_girth

/-- **Sanity Check (non-vacuousness):**
The 9-cycle `cycleGraph 9` is connected, well-ve-covered, has `δ(C₉) = 2`, and `g(C₉) = 9`. -/
theorem cycleGraph_nine_satisfies_hypotheses :
    (cycleGraph 9).Connected ∧ IsWellVeCovered (cycleGraph 9) ∧
      2 ≤ (cycleGraph 9).minDegree ∧ (cycleGraph 9).girth = 9 := by
  refine ⟨connected_cycleGraph_add_one, ?_, ?_, cycleGraph_nine_girth⟩
  · -- Every minimal independent ve-dominating set of C₉ has cardinality 3.
    have hadj_iff : ∀ u v : Fin 9, (cycleGraph 9).Adj u v ↔ v = u + 1 ∨ v = u - 1 := by
      intro u v; rw [cycleGraph_adj]
      constructor
      · rintro (h | h)
        · right; exact eq_sub_of_add_eq (eq_add_of_sub_eq' h).symm
        · left; exact eq_add_of_sub_eq' h
      · rintro (rfl | rfl)
        · right; fin_cases u <;> decide
        · left; fin_cases u <;> decide
    have hcard3 : ∀ D : Finset (Fin 9), IsMinIndepVeDominating (cycleGraph 9) D → D.card = 3 := by
      intro D ⟨hind, hve, hmin⟩
      -- Lower bound: each d ∈ D ve-dominates at most 4 of the 9 edges (i, i + 1).
      have hge3 : 3 ≤ D.card := by
        have hcov : (univ : Finset (Fin 9)) ⊆ D.biUnion (fun d => {d - 2, d - 1, d, d + 1}) := by
          intro i _
          have hi : (cycleGraph 9).Adj i (i + 1) := (hadj_iff i (i + 1)).mpr (Or.inl rfl)
          obtain ⟨d, hdD, hve_d⟩ := hve i (i + 1) hi
          rw [mem_biUnion]
          refine ⟨d, hdD, ?_⟩
          simp only [VeDominatesEdge, hadj_iff, mem_insert, mem_singleton] at hve_d ⊢
          rcases hve_d with rfl | (h | h) | h | (h | h)
          · right; right; left; rfl
          · right; right; right; exact h
          · right; left; exact h
          · right; left; exact eq_sub_of_add_eq h.symm
          · right; right; left; exact add_right_cancel h
          · left; rw [← add_sub_cancel_right i 1, h]; fin_cases d <;> decide
        have hle := card_le_card hcov
        have hbi : (D.biUnion (fun d : Fin 9 => ({d - 2, d - 1, d, d + 1} : Finset (Fin 9)))).card ≤
            ∑ d ∈ D, ({d - 2, d - 1, d, d + 1} : Finset (Fin 9)).card := card_biUnion_le
        have h4 : ∀ d : Fin 9, ({d - 2, d - 1, d, d + 1} : Finset (Fin 9)).card ≤ 4 := fun d => by
          calc ({d - 2, d - 1, d, d + 1} : Finset (Fin 9)).card
              ≤ ({d - 1, d, d + 1} : Finset (Fin 9)).card + 1 := card_insert_le _ _
            _ ≤ ({d, d + 1} : Finset (Fin 9)).card + 1 + 1 := by grw [card_insert_le]
            _ ≤ ({d + 1} : Finset (Fin 9)).card + 1 + 1 + 1 := by grw [card_insert_le]
            _ = 4 := by simp
        have hsum4 : ∑ d ∈ D, ({d - 2, d - 1, d, d + 1} : Finset (Fin 9)).card ≤ 4 * D.card := by
          calc ∑ d ∈ D, ({d - 2, d - 1, d, d + 1} : Finset (Fin 9)).card
              ≤ ∑ _d ∈ D, 4 := sum_le_sum (fun d _ => h4 d)
            _ = 4 * D.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have huniv : (univ : Finset (Fin 9)).card = 9 := by simp
        omega
      -- Upper bound: no d ∈ D can have both d - 2 ∈ D and d + 2 ∈ D (else D.erase d is ve-dominating).
      have hno_mid : ∀ d ∈ D, ¬ (d - 2 ∈ D ∧ d + 2 ∈ D) := by
        intro d hdD ⟨hm2, hp2⟩
        refine hmin (D.erase d) (erase_ssubset hdD) ?_
        intro u v huv
        obtain ⟨w, hwD, hve_w⟩ := hve u v huv
        by_cases hwd : w = d
        · rw [hwd] at hve_w
          have hdm2_ne : d - 2 ≠ d := by intro h; fin_cases d <;> exact absurd h (by decide)
          have hdp2_ne : d + 2 ≠ d := by intro h; fin_cases d <;> exact absurd h (by decide)
          have hdom_d : ∀ x : Fin 9, DominatesVertex (cycleGraph 9) d x →
              ∀ y : Fin 9, (cycleGraph 9).Adj x y →
                VeDominatesEdge (cycleGraph 9) (d - 2) x y ∨ VeDominatesEdge (cycleGraph 9) (d + 2) x y := by
            intro x hx y hxy
            simp only [DominatesVertex, hadj_iff] at hx hxy
            simp only [VeDominatesEdge, hadj_iff]
            rcases hx with rfl | (rfl | rfl) <;> rcases hxy with rfl | rfl <;>
              (fin_cases d <;> decide)
          rw [veDominatesEdge_iff_dom] at hve_w
          rcases hve_w with h1 | h2
          · rcases hdom_d u h1 v huv with hL | hR
            · exact ⟨d - 2, mem_erase.mpr ⟨hdm2_ne, hm2⟩, hL⟩
            · exact ⟨d + 2, mem_erase.mpr ⟨hdp2_ne, hp2⟩, hR⟩
          · rcases hdom_d v h2 u huv.symm with hL | hR
            · refine ⟨d - 2, mem_erase.mpr ⟨hdm2_ne, hm2⟩, ?_⟩
              rw [veDominatesEdge_iff_dom] at hL ⊢; exact hL.symm
            · refine ⟨d + 2, mem_erase.mpr ⟨hdp2_ne, hp2⟩, ?_⟩
              rw [veDominatesEdge_iff_dom] at hR ⊢; exact hR.symm
        · exact ⟨w, mem_erase.mpr ⟨hwd, hwD⟩, hve_w⟩
      -- If D.card ≥ 4, the disjoint pairs {d, d + 1} cover 2 * D.card = 8 vertices, leaving one z,
      -- forcing D = {z + 1, z + 3, z + 5, z + 7}, contradicting hno_mid (z + 3)!
      have hle3 : D.card ≤ 3 := by
        by_contra hgt
        have hge4 : 4 ≤ D.card := by omega
        have hpair_disj : Set.PairwiseDisjoint (D : Set (Fin 9)) (fun d => ({d, d + 1} : Finset (Fin 9))) := by
          intro d₁ hd₁ d₂ hd₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [mem_insert, mem_singleton] at hx₁ hx₂
          rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
          · exact hne (hx₁.symm.trans hx₂)
          · exact hind d₂ hd₂ d₁ hd₁ ((hadj_iff d₂ d₁).mpr (Or.inl (hx₁.symm.trans hx₂)))
          · exact hind d₁ hd₁ d₂ hd₂ ((hadj_iff d₁ d₂).mpr (Or.inl (hx₂.symm.trans hx₁)))
          · exact hne (add_right_cancel (hx₁.symm.trans hx₂))
        let U := D.biUnion (fun d : Fin 9 => ({d, d + 1} : Finset (Fin 9)))
        have hUcard : U.card = 2 * D.card := by
          rw [Finset.card_biUnion hpair_disj]
          have h2 : ∀ d : Fin 9, ({d, d + 1} : Finset (Fin 9)).card = 2 := fun d =>
            card_pair (by intro h; fin_cases d <;> exact absurd h (by decide))
          rw [sum_congr rfl (fun d _ => h2 d), sum_const, smul_eq_mul, mul_comm]
        have hUle9 : U.card ≤ 9 := by
          have : U.card ≤ (univ : Finset (Fin 9)).card := card_le_card (subset_univ _)
          simpa using this
        have hD4 : D.card = 4 := by omega
        have hU8 : U.card = 8 := by omega
        have hex_z : ∃ z : Fin 9, z ∉ U := by
          have hne : ((univ : Finset (Fin 9)) \ U).Nonempty := by
            rw [← card_pos, card_sdiff_of_subset (subset_univ _)]
            have : (univ : Finset (Fin 9)).card = 9 := by simp
            omega
          obtain ⟨z, hz⟩ := hne
          exact ⟨z, (mem_sdiff.mp hz).2⟩
        obtain ⟨z, hz_nU⟩ := hex_z
        -- Neither z nor z - 1 is in D, and every other vertex is covered by {d, d + 1} for d ∈ D,
        -- forcing z + 1, z + 3, z + 5 ∈ D!
        have hz_nD : z ∉ D := fun h => hz_nU (mem_biUnion.mpr ⟨z, h, by simp⟩)
        -- Every vertex v ≠ z lies in U.
        have hall_U : ∀ v : Fin 9, v ≠ z → v ∈ U := by
          intro v hvz
          by_contra hvnU
          have hsub : ({z, v} : Finset (Fin 9)) ⊆ (univ : Finset (Fin 9)) \ U := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rw [mem_sdiff]; rcases hw with rfl | rfl
            · exact ⟨mem_univ _, hz_nU⟩
            · exact ⟨mem_univ _, hvnU⟩
          have hle2 := card_le_card hsub
          rw [card_pair hvz.symm, card_sdiff_of_subset (subset_univ _)] at hle2
          have : (univ : Finset (Fin 9)).card = 9 := by simp
          omega
        have h_in_U_step : ∀ v : Fin 9, v ≠ z → v - 1 ∉ D → v ∈ D := by
          intro v hvz hvm1
          obtain ⟨d, hdD, hvd⟩ := mem_biUnion.mp (hall_U v hvz)
          simp only [mem_insert, mem_singleton] at hvd
          rcases hvd with rfl | hvd
          · exact hdD
          · exfalso; apply hvm1
            have : d = v - 1 := eq_sub_of_add_eq hvd.symm
            exact this ▸ hdD
        have h_next_nD : ∀ v : Fin 9, v ∈ D → v + 1 ∉ D := fun v hv hv1 =>
          hind v hv (v + 1) hv1 ((hadj_iff v (v + 1)).mpr (Or.inl rfl))
        have hz1 : z + 1 ∈ D := h_in_U_step (z + 1) (by intro h; fin_cases z <;> exact absurd h (by decide))
          (by simpa [add_sub_cancel_right] using hz_nD)
        have hz2 : z + 2 ∉ D := by
          have := h_next_nD (z + 1) hz1; rwa [show z + 1 + 1 = z + 2 by fin_cases z <;> decide] at this
        have hz3 : z + 3 ∈ D := h_in_U_step (z + 3) (by intro h; fin_cases z <;> exact absurd h (by decide))
          (by rwa [show z + 3 - 1 = z + 2 by fin_cases z <;> decide])
        have hz4 : z + 4 ∉ D := by
          have := h_next_nD (z + 3) hz3; rwa [show z + 3 + 1 = z + 4 by fin_cases z <;> decide] at this
        have hz5 : z + 5 ∈ D := h_in_U_step (z + 5) (by intro h; fin_cases z <;> exact absurd h (by decide))
          (by rwa [show z + 5 - 1 = z + 4 by fin_cases z <;> decide])
        exact hno_mid (z + 3) hz3 ⟨by rwa [show z + 3 - 2 = z + 1 by fin_cases z <;> decide],
          by rwa [show z + 3 + 2 = z + 5 by fin_cases z <;> decide]⟩
      omega
    intro D₁ D₂ h₁ h₂
    rw [hcard3 D₁ h₁, hcard3 D₂ h₂]
  · exact SimpleGraph.le_minDegree_of_forall_le_degree _ _ (fun v => by rw [cycleGraph_degree_three_le])

end WellVeCoveredGirth8
