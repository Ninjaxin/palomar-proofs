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
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic

/-!
# Written on the Wall II (Graffiti.pc) — Conjecture 418b

Complete Lean 4 proof of Written on the Wall II Conjecture 418b, together with its extension
to all `n ≥ 2` and a strictly stronger sharp additive bound for non-regular connected graphs.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Exact definitions matching `FormalConjecturesForMathlib` -/

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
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

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Any independent subset `I₀ ⊆ S` extends to an inclusion-maximal independent subset `I ⊆ S`. -/
private lemma exists_maximal_indepSet_superset (G : SimpleGraph α)
    (S I₀ : Finset α) (hsub : I₀ ⊆ S) (hind : G.IsIndepSet (I₀ : Set α)) :
    ∃ I : Finset α, I₀ ⊆ I ∧ I ⊆ S ∧ G.IsIndepSet (I : Set α) ∧
      ∀ v ∈ S, v ∈ I ∨ ∃ w ∈ I, G.Adj v w := by
  classical
  let F : Finset (Finset α) :=
    S.powerset.filter fun T => I₀ ⊆ T ∧ G.IsIndepSet (T : Set α)
  have hI₀_mem : I₀ ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hsub, subset_rfl, hind⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image F Finset.card ⟨I₀, hI₀_mem⟩
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hI_mem
  rcases hI_mem with ⟨hIS, hI₀I, hIind⟩
  refine ⟨I, hI₀I, hIS, hIind, ?_⟩
  intro v hvS
  by_cases hvI : v ∈ I
  · exact Or.inl hvI
  · right
    by_contra hno
    push Not at hno
    have hins_ind : G.IsIndepSet ((insert v I : Finset α) : Set α) := by
      intro x hx y hy hxy
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hno y hy
      · exact fun hadj => hno x hx hadj.symm
      · exact hIind hx hy hxy
    have hins_mem : insert v I ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset_iff.mpr ⟨hvS, hIS⟩,
        hI₀I.trans (Finset.subset_insert v I), hins_ind⟩
    have hle := hI_max (insert v I) hins_mem
    rw [Finset.card_insert_of_notMem hvI] at hle
    omega

omit [Fintype α] [DecidableEq α] in
/-- An independent dominating finset upper-bounds `indepDominationNumber`. -/
private lemma indepDominationNumber_le_of_isIndepDominating (G : SimpleGraph α)
    {D : Finset α} (hInd : G.IsIndepSet (D : Set α)) (hDom : G.IsDominating (D : Set α)) :
    G.indepDominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, hInd, hDom, rfl⟩

/-- `G.indepDominationNumber ≤ Fintype.card α` for every finite graph `G`. -/
private lemma indepDominationNumber_le_card (G : SimpleGraph α) :
    G.indepDominationNumber ≤ Fintype.card α := by
  obtain ⟨I, -, -, hIind, hImax⟩ :=
    exists_maximal_indepSet_superset G Finset.univ ∅ (Finset.empty_subset _) (by simp)
  have hDom : G.IsDominating (I : Set α) := fun v => hImax v (Finset.mem_univ v)
  exact (indepDominationNumber_le_of_isIndepDominating G hIind hDom).trans (Finset.card_le_univ I)

/-- Any independent set `I₁ ⊆ B` has cardinality at most `(G.induce B).indepNum`. -/
private lemma card_le_induce_indepNum (G : SimpleGraph α) (B I₁ : Finset α)
    (hsub : I₁ ⊆ B) (hind : G.IsIndepSet (I₁ : Set α)) :
    I₁.card ≤ (G.induce (B : Set α)).indepNum := by
  classical
  let s : Finset (B : Set α) := Finset.univ.filter fun x => (x : α) ∈ I₁
  have hcard : s.card = I₁.card := by
    refine Finset.card_bij (fun x _ => (x : α)) ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      exact ⟨⟨y, hsub hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  have hs_ind : (G.induce (B : Set α)).IsIndepSet (s : Set (B : Set α)) := by
    intro x hx y hy hxy
    have hx' : (x : α) ∈ I₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' : (y : α) ∈ I₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hne : (x : α) ≠ (y : α) := fun h => hxy (Subtype.ext h)
    exact hind hx' hy' hne
  rw [← hcard]
  exact hs_ind.card_le_indepNum

/-- Every finite graph admits a path cover (using singleton paths), so `pathCoverNumber` is attained. -/
private lemma exists_isPathCover_pathCoverNumber (G : SimpleGraph α) :
    ∃ P : Finset (Finset α), P.card = G.pathCoverNumber ∧ IsPathCover G P := by
  let P₀ : Finset (Finset α) := Finset.univ.image fun v => ({v} : Finset α)
  have hP₀ : IsPathCover G P₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_image.mp hs1 with ⟨v1, -, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨v2, -, rfl⟩
      have hv : v1 ≠ v2 := fun h => hne (by rw [h])
      exact Finset.disjoint_singleton.mpr hv
    · intro v _
      exact Finset.mem_biUnion.mpr
        ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Finset.mem_singleton_self v⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨v, -, rfl⟩
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  have hne : {k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P}.Nonempty :=
    ⟨P₀.card, P₀, rfl, hP₀⟩
  exact Nat.sInf_mem hne

/-- Any nonempty graph has `1 ≤ pathCoverNumber G`. -/
private lemma one_le_pathCoverNumber (G : SimpleGraph α) (hcard : 0 < Fintype.card α) :
    1 ≤ G.pathCoverNumber := by
  obtain ⟨P, hPcard, -, hcov, -⟩ := exists_isPathCover_pathCoverNumber G
  have hne : (Finset.univ : Finset α).Nonempty := Finset.card_pos.mp hcard
  obtain ⟨v, hv⟩ := hne
  obtain ⟨s, hsP, -⟩ := Finset.mem_biUnion.mp (hcov hv)
  rw [← hPcard]
  exact Finset.card_pos.mpr ⟨s, hsP⟩

/-- A walk starting inside `R` and ending outside `R` has a step from `R` to outside `R`. -/
private lemma walk_exists_step_out {β : Type*} {H : SimpleGraph β}
    (R : Set β) {u v : β} (p : H.Walk u v) (hu : u ∈ R) (hv : v ∉ R) :
    ∃ x y : β, H.Adj x y ∧ x ∈ R ∧ y ∉ R := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ R
    · exact ih hb hv
    · exact ⟨a, b, hab, hu, hb⟩

omit [Fintype α] in
/-- A walk starting inside `A` and ending outside `A` has a prefix inside `A` followed by an edge
leaving `A`. -/
private lemma walk_first_exit (G : SimpleGraph α) (A : Finset α)
    {u v : α} (p : G.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ (w : α) (q : G.Walk u w) (x : α),
      (∀ z ∈ q.support, z ∈ A) ∧ G.Adj w x ∧ x ∉ A := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ A
    · obtain ⟨w, q, x, hqA, hwx, hxA⟩ := ih hb hv
      refine ⟨w, Walk.cons hab q, x, ?_, hwx, hxA⟩
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hu
      · exact hqA z hz
    · exact ⟨a, Walk.nil, b, by simp [hu], hab, hb⟩

/-- Every vertex in `S \ R` reachable from `R` inside `G[S]` can be charged to a distinct edge of
`internalEdges G S` having at least one endpoint outside `R`. -/
private lemma card_sdiff_le_internalEdges_out (G : SimpleGraph α) [DecidableRel G.Adj]
    (S : Finset α) :
    ∀ n : ℕ, ∀ R : Finset α, ∀ hRS : R ⊆ S, (S \ R).card = n →
      (∀ v (hv : v ∈ S \ R), ∃ r, ∃ hr : r ∈ R,
        (G.induce (S : Set α)).Reachable ⟨r, hRS hr⟩ ⟨v, (Finset.mem_sdiff.mp hv).1⟩) →
      (S \ R).card ≤ ((internalEdges G S).filter fun e => ¬ e.toFinset ⊆ R).card := by
  intro n
  induction n with
  | zero =>
    intro R _ hcard _
    rw [hcard]
    exact Nat.zero_le _
  | succ k ih =>
    intro R hRS hcard hreach
    have hne : (S \ R).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨r, hr, hrv₀⟩ := hreach v₀ hv₀
    obtain ⟨p⟩ := hrv₀
    have hstep := walk_exists_step_out (H := G.induce (S : Set α))
      {x : (S : Set α) | (x : α) ∈ R} p hr (Finset.mem_sdiff.mp hv₀).2
    obtain ⟨⟨x, hxS⟩, ⟨y, hyS⟩, hxy_adj, hxR, hyR⟩ := hstep
    have hxy : G.Adj x y := hxy_adj
    let R' : Finset α := insert y R
    have hR'S : R' ⊆ S := Finset.insert_subset_iff.mpr ⟨hyS, hRS⟩
    have hy_sdiff : y ∈ S \ R := Finset.mem_sdiff.mpr ⟨hyS, hyR⟩
    have hsdiff_eq : S \ R' = (S \ R).erase y := by
      ext z
      simp [R', Finset.mem_sdiff, Finset.mem_erase, and_left_comm]
    have hcard' : (S \ R').card = k := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hy_sdiff, hcard]
      omega
    have hreach' : ∀ v (hv : v ∈ S \ R'), ∃ r', ∃ hr' : r' ∈ R',
        (G.induce (S : Set α)).Reachable ⟨r', hR'S hr'⟩ ⟨v, (Finset.mem_sdiff.mp hv).1⟩ := by
      intro v hv
      have hv' : v ∈ S \ R := by
        rw [hsdiff_eq] at hv
        exact Finset.mem_of_mem_erase hv
      obtain ⟨r₁, hr₁, hr₁v⟩ := hreach v hv'
      exact ⟨r₁, Finset.mem_insert_of_mem hr₁, hr₁v⟩
    have hIH := ih R' hR'S hcard' hreach'
    let E := (internalEdges G S).filter fun e => ¬ e.toFinset ⊆ R
    let E' := (internalEdges G S).filter fun e => ¬ e.toFinset ⊆ R'
    have hsubE : E' ⊆ E := by
      intro e he
      simp only [E, E', Finset.mem_filter] at he ⊢
      refine ⟨he.1, fun h => he.2 (h.trans (Finset.subset_insert y R))⟩
    let e₀ : Sym2 α := s(x, y)
    have he₀_mem : e₀ ∈ E := by
      simp only [E, internalEdges, Finset.mem_filter, mem_edgeFinset]
      refine ⟨⟨hxy, ?_⟩, ?_⟩
      · intro z hz
        simp only [e₀, Sym2.mem_toFinset, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> assumption
      · intro hsub
        exact hyR (hsub (by simp [e₀]))
    have he₀_not : e₀ ∉ E' := by
      simp only [E', Finset.mem_filter, not_and, not_not]
      intro _ z hz
      simp only [e₀, Sym2.mem_toFinset, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert_of_mem hxR
      · exact Finset.mem_insert_self _ R
    have hlt : E'.card < E.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsubE, fun heq => he₀_not (heq ▸ he₀_mem)⟩)
    change (S \ R).card ≤ E.card
    change (S \ R').card ≤ E'.card at hIH
    rw [hcard]
    rw [hcard'] at hIH
    omega

omit [Fintype α] in
/-- Path counting lemma 1: along any walk whose `I₂`-vertices have all neighbours in `Y₂` (with
`I₂` and `Y₂` disjoint), the `I₂`-count exceeds the `Y₂`-count by at most `1`. -/
private lemma list_filter_le_add_one (G : SimpleGraph α) (I₂ Y₂ : Finset α)
    (hdisj : Disjoint I₂ Y₂)
    (hstep : ∀ u ∈ I₂, ∀ w, G.Adj u w → w ∈ Y₂) :
    ∀ L : List α, L.IsChain G.Adj →
      (L.filter (· ∈ I₂)).length ≤ (L.filter (· ∈ Y₂)).length + 1
  | [], _ => by simp
  | [a], _ => by
    by_cases ha : a ∈ I₂ <;> simp [ha]
  | a :: b :: rest, hch => by
    rw [List.isChain_cons_cons] at hch
    rcases hch with ⟨hab, hch'⟩
    by_cases ha : a ∈ I₂
    · have hbY : b ∈ Y₂ := hstep a ha b hab
      have hbI : b ∉ I₂ := fun hb => Finset.disjoint_left.mp hdisj hb hbY
      have haY : a ∉ Y₂ := fun ha' => Finset.disjoint_left.mp hdisj ha ha'
      have hch_rest : rest.IsChain G.Adj := List.IsChain.tail hch'
      have ih := list_filter_le_add_one G I₂ Y₂ hdisj hstep rest hch_rest
      simp only [List.filter_cons, decide_eq_true_eq, ha, hbI, haY, hbY, ↓reduceIte,
        List.length_cons]
      omega
    · have ih := list_filter_le_add_one G I₂ Y₂ hdisj hstep (b :: rest) hch'
      rw [List.filter_cons (xs := b :: rest), List.filter_cons (xs := b :: rest)]
      by_cases haY : a ∈ Y₂
      · simp only [decide_eq_true_eq, ha, haY, ↓reduceIte, List.length_cons]
        omega
      · simp only [decide_eq_true_eq, ha, haY, ↓reduceIte]
        exact ih

omit [Fintype α] in
/-- Path counting lemma 2: if the walk contains a vertex `z ∉ I₂ ∪ Y₂`, then the `I₂`-count is at
most the `Y₂`-count. -/
private lemma list_filter_le_of_mem_outside (G : SimpleGraph α) (I₂ Y₂ : Finset α)
    (hdisj : Disjoint I₂ Y₂)
    (hstep : ∀ u ∈ I₂, ∀ w, G.Adj u w → w ∈ Y₂) :
    ∀ L : List α, L.IsChain G.Adj → ∀ z ∈ L, z ∉ I₂ → z ∉ Y₂ →
      (L.filter (· ∈ I₂)).length ≤ (L.filter (· ∈ Y₂)).length
  | [], _, _, hz, _, _ => by simp at hz
  | [a], _, z, hz, hzI, _ => by
    simp only [List.mem_singleton] at hz
    subst hz
    simp [hzI]
  | a :: b :: rest, hch, z, hz, hzI, hzY => by
    rw [List.isChain_cons_cons] at hch
    rcases hch with ⟨hab, hch'⟩
    by_cases haz : a = z
    · subst haz
      have hbI : b ∉ I₂ := fun hb => hzY (hstep b hb a hab.symm)
      by_cases hbY : b ∈ Y₂
      · have hch_rest : rest.IsChain G.Adj := List.IsChain.tail hch'
        have h1 := list_filter_le_add_one G I₂ Y₂ hdisj hstep rest hch_rest
        simp only [List.filter_cons, decide_eq_true_eq, hzI, hzY, hbI, hbY, ↓reduceIte,
          List.length_cons]
        exact h1
      · have ih := list_filter_le_of_mem_outside G I₂ Y₂ hdisj hstep (b :: rest) hch' b
          List.mem_cons_self hbI hbY
        rw [List.filter_cons (xs := b :: rest), List.filter_cons (xs := b :: rest)]
        simp only [decide_eq_true_eq, hzI, hzY, ↓reduceIte]
        exact ih
    · have hz' : z ∈ b :: rest := by
        rw [List.mem_cons] at hz
        exact hz.resolve_left (Ne.symm haz)
      by_cases haI : a ∈ I₂
      · have hbY : b ∈ Y₂ := hstep a haI b hab
        have hbI : b ∉ I₂ := fun hb => Finset.disjoint_left.mp hdisj hb hbY
        have haY : a ∉ Y₂ := fun ha' => Finset.disjoint_left.mp hdisj haI ha'
        have hbz : b ≠ z := fun h => hzY (h ▸ hbY)
        have hz_rest : z ∈ rest := by
          rw [List.mem_cons] at hz'
          exact hz'.resolve_left (Ne.symm hbz)
        have hch_rest : rest.IsChain G.Adj := List.IsChain.tail hch'
        have ih := list_filter_le_of_mem_outside G I₂ Y₂ hdisj hstep rest hch_rest z hz_rest
          hzI hzY
        simp only [List.filter_cons, decide_eq_true_eq, haI, hbI, haY, hbY, ↓reduceIte,
          List.length_cons]
        omega
      · have ih := list_filter_le_of_mem_outside G I₂ Y₂ hdisj hstep (b :: rest) hch' z hz'
          hzI hzY
        rw [List.filter_cons (xs := b :: rest), List.filter_cons (xs := b :: rest)]
        by_cases haY : a ∈ Y₂
        · simp only [decide_eq_true_eq, haI, haY, ↓reduceIte, List.length_cons]
          omega
        · simp only [decide_eq_true_eq, haI, haY, ↓reduceIte]
          exact ih

omit [Fintype α] in
/-- For a duplicate-free list `L`, `(L.filter (· ∈ S)).length = (S ∩ L.toFinset).card`. -/
private lemma list_filter_length_eq_card_inter (L : List α) (hnd : L.Nodup) (S : Finset α) :
    (L.filter (· ∈ S)).length = (S ∩ L.toFinset).card := by
  have hnd' : (L.filter (· ∈ S)).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd']
  congr 1
  ext x
  simp [and_comm]

omit [Fintype α] in
/-- For a path `p : G.Walk u v`, `(I₂ ∩ s).card ≤ (Y₂ ∩ s).card + 1` where `s = p.support.toFinset`. -/
private lemma path_inter_card_le_add_one (G : SimpleGraph α) (I₂ Y₂ : Finset α)
    (hdisj : Disjoint I₂ Y₂) (hstep : ∀ u ∈ I₂, ∀ w, G.Adj u w → w ∈ Y₂)
    {u v : α} (p : G.Walk u v) (hp : p.IsPath) :
    (I₂ ∩ p.support.toFinset).card ≤ (Y₂ ∩ p.support.toFinset).card + 1 := by
  rw [← list_filter_length_eq_card_inter p.support hp.support_nodup I₂,
    ← list_filter_length_eq_card_inter p.support hp.support_nodup Y₂]
  exact list_filter_le_add_one G I₂ Y₂ hdisj hstep p.support p.isChain_adj_support

omit [Fintype α] in
/-- For a path `p : G.Walk u v` containing `z ∉ I₂ ∪ Y₂`,
`(I₂ ∩ s).card ≤ (Y₂ ∩ s).card` where `s = p.support.toFinset`. -/
private lemma path_inter_card_le_of_mem_outside (G : SimpleGraph α) (I₂ Y₂ : Finset α)
    (hdisj : Disjoint I₂ Y₂) (hstep : ∀ u ∈ I₂, ∀ w, G.Adj u w → w ∈ Y₂)
    {u v : α} (p : G.Walk u v) (hp : p.IsPath)
    {z : α} (hz : z ∈ p.support.toFinset) (hzI : z ∉ I₂) (hzY : z ∉ Y₂) :
    (I₂ ∩ p.support.toFinset).card ≤ (Y₂ ∩ p.support.toFinset).card := by
  rw [← list_filter_length_eq_card_inter p.support hp.support_nodup I₂,
    ← list_filter_length_eq_card_inter p.support hp.support_nodup Y₂]
  exact list_filter_le_of_mem_outside G I₂ Y₂ hdisj hstep p.support p.isChain_adj_support
    z (List.mem_toFinset.mp hz) hzI hzY

/-- Partitioning any subset `T : Finset α` across a path cover `P` preserves cardinality. -/
private lemma card_eq_sum_inter_of_isPathCover (G : SimpleGraph α)
    (P : Finset (Finset α)) (hP : IsPathCover G P) (T : Finset α) :
    T.card = ∑ s ∈ P, (T ∩ s).card := by
  rcases hP with ⟨hdisj, hcov, -⟩
  have hTeq : T = P.biUnion (fun s => T ∩ s) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hx
      obtain ⟨s, hsP, hxs⟩ := Finset.mem_biUnion.mp (hcov (Finset.mem_univ x))
      exact ⟨s, hsP, hx, hxs⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  conv_lhs => rw [hTeq]
  rw [Finset.card_biUnion]
  intro s1 hs1 s2 hs2 hne
  exact (hdisj s1 hs1 s2 hs2 hne).mono Finset.inter_subset_right Finset.inter_subset_right

end Helpers

/-! ### Main Theorems -/

/--
**Stronger additive bound for non-regular connected graphs.**

If `G` is a finite simple connected non-regular graph with `1 < |V(G)|`, `A` is the set of
minimum-degree vertices, and `N(A)` is its open neighbourhood, then:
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
  intro A N
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hn
  -- Every vertex has positive degree since G is connected and nontrivial.
  have hdeg_pos : ∀ v : α, 0 < G.degree v := fun v => h.preconnected.degree_pos_of_nontrivial v
  -- `A` is nonempty (minimum degree is attained).
  have hA_ne : A.Nonempty := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.symm⟩⟩
  -- `Aᶜ` is nonempty because `A ≠ Finset.univ`.
  have hAc_ne : Aᶜ.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hmt
    exact hnonreg hmt
  -- Pick a maximal independent set `J` of `N A \ A`.
  obtain ⟨J, -, hJ_sub, hJ_ind, hJ_max⟩ :=
    exists_maximal_indepSet_superset G (N A \ A) ∅ (Finset.empty_subset _) (by simp)
  -- `N A \ A` is nonempty (take the first edge exiting `A` on a walk from `A` to `Aᶜ`),
  -- hence `J` is nonempty.
  have hJ_ne : J.Nonempty := by
    obtain ⟨a, ha⟩ := hA_ne
    obtain ⟨b, hb⟩ := hAc_ne
    obtain ⟨p⟩ := h.preconnected a b
    obtain ⟨w, q, x, hqA, hwx, hxA⟩ := walk_first_exit G A p ha (Finset.mem_compl.mp hb)
    have hwA : w ∈ A := hqA w q.end_mem_support
    have hxNA : x ∈ N A \ A := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, w, hwA, hwx⟩, hxA⟩
    rcases hJ_max x hxNA with hxJ | ⟨j, hjJ, -⟩
    · exact ⟨x, hxJ⟩
    · exact ⟨j, hjJ⟩
  -- Every vertex in `N A \ J` is reachable from `J` inside `G[N A]`.
  have hJ_sub_NA : J ⊆ N A := hJ_sub.trans Finset.sdiff_subset
  have hreach_NA : ∀ v (hv : v ∈ N A \ J), ∃ r, ∃ hr : r ∈ J,
      (G.induce (N A : Set α)).Reachable ⟨r, hJ_sub_NA hr⟩ ⟨v, (Finset.mem_sdiff.mp hv).1⟩ := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvNA, hvJ⟩
    by_cases hvA : v ∈ A
    · -- Take a walk from `v ∈ A` to some `b ∈ Aᶜ` and stop at the first exit `w ~ x`.
      obtain ⟨b, hb⟩ := hAc_ne
      obtain ⟨p⟩ := h.preconnected v b
      obtain ⟨w, q, x, hqA, hwx, hxA⟩ := walk_first_exit G A p hvA (Finset.mem_compl.mp hb)
      have hwA : w ∈ A := hqA w q.end_mem_support
      have hxNA : x ∈ N A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, w, hwA, hwx⟩
      -- Every vertex on `q` belongs to `N A`: if `q = nil` then `z = v ∈ N A`; otherwise every
      -- vertex on `q` has a neighbour on `q`, which lies in `A`.
      have hqNA : ∀ z ∈ q.support, z ∈ N A := by
        cases q with
        | nil =>
          intro z hz
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ hvNA
        | @cons u₁ u₂ u₃ hu₁₂ q' =>
          intro z hz
          have hch := (Walk.cons hu₁₂ q').isChain_adj_support
          have hlen : 2 ≤ (Walk.cons hu₁₂ q').support.length := by
            simp [Walk.support_cons]
          -- Any element of a chain of length ≥ 2 has an adjacent element in the list.
          have hex : ∃ y ∈ (Walk.cons hu₁₂ q').support, G.Adj z y := by
            have aux : ∀ L : List α, L.IsChain G.Adj → 2 ≤ L.length →
                ∀ t ∈ L, ∃ y ∈ L, G.Adj t y := by
              intro L
              induction L with
              | nil => intro _ h2; simp at h2
              | cons c₁ rest ihL =>
                cases rest with
                | nil => intro _ h2; simp at h2
                | cons c₂ tail =>
                  intro hchL _ t ht
                  rw [List.isChain_cons_cons] at hchL
                  rcases List.mem_cons.mp ht with rfl | ht'
                  · exact ⟨c₂, List.mem_cons_of_mem t List.mem_cons_self, hchL.1⟩
                  · rcases List.mem_cons.mp ht' with rfl | ht''
                    · exact ⟨c₁, List.mem_cons_self, hchL.1.symm⟩
                    · cases tail with
                      | nil => simp at ht''
                      | cons c₃ tail' =>
                        obtain ⟨y, hy, hty⟩ := ihL hchL.2 (by simp) t ht'
                        exact ⟨y, List.mem_cons_of_mem c₁ hy, hty⟩
            exact aux _ hch hlen z hz
          obtain ⟨y, hy_supp, hzy⟩ := hex
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, y, hqA y hy_supp, hzy.symm⟩
      -- Lift `q` into `G.induce (N A)` from `v` to `w`, then step to `x`.
      have hvw : (G.induce (N A : Set α)).Reachable ⟨v, hvNA⟩ ⟨w, hqNA w q.end_mem_support⟩ :=
        ⟨q.induce (N A : Set α) hqNA⟩
      have hwx_ind : (G.induce (N A : Set α)).Adj ⟨w, hqNA w q.end_mem_support⟩ ⟨x, hxNA⟩ := hwx
      have hvx : (G.induce (N A : Set α)).Reachable ⟨v, hvNA⟩ ⟨x, hxNA⟩ :=
        hvw.trans hwx_ind.reachable
      have hx_sdiff : x ∈ N A \ A := Finset.mem_sdiff.mpr ⟨hxNA, hxA⟩
      rcases hJ_max x hx_sdiff with hxJ | ⟨j, hjJ, hxj⟩
      · exact ⟨x, hxJ, hvx.symm⟩
      · have hxj_ind : (G.induce (N A : Set α)).Adj ⟨x, hxNA⟩ ⟨j, hJ_sub_NA hjJ⟩ := hxj
        exact ⟨j, hjJ, (hvx.trans hxj_ind.reachable).symm⟩
    · -- `v ∈ N A \ A` and `v ∉ J`, so by maximality of `J`, `v` has a neighbour `j ∈ J`.
      have hv_sdiff : v ∈ N A \ A := Finset.mem_sdiff.mpr ⟨hvNA, hvA⟩
      rcases hJ_max v hv_sdiff with hvJ' | ⟨j, hjJ, hvj⟩
      · exact (hvJ hvJ').elim
      · have hjv_ind : (G.induce (N A : Set α)).Adj ⟨j, hJ_sub_NA hjJ⟩ ⟨v, hvNA⟩ := hvj.symm
        exact ⟨j, hjJ, hjv_ind.reachable⟩
  -- Deduce `|(N A) \ J| ≤ |E(G[N A])|`.
  have hY_le_m : (N A \ J).card ≤ (internalEdges G (N A)).card := by
    have h1 := card_sdiff_le_internalEdges_out G (N A) (N A \ J).card J hJ_sub_NA rfl hreach_NA
    exact h1.trans (Finset.card_filter_le _ _)
  -- Extend `J ⊆ Aᶜ` to a maximal independent set `I₁` of `Aᶜ`.
  have hJ_sub_Ac : J ⊆ Aᶜ := fun x hx =>
    Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hJ_sub hx)).2
  obtain ⟨I₁, hJ_sub_I₁, hI₁_sub_Ac, hI₁_ind, hI₁_max⟩ :=
    exists_maximal_indepSet_superset G Aᶜ J hJ_sub_Ac hJ_ind
  -- Extend `I₁` to a maximal independent set `I` of `Finset.univ`.
  obtain ⟨I, hI₁_sub_I, -, hI_ind, hI_max⟩ :=
    exists_maximal_indepSet_superset G Finset.univ I₁ (Finset.subset_univ _) hI₁_ind
  let I₂ : Finset α := I \ I₁
  have hI₂_sub_A : I₂ ⊆ A := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvI, hvI₁⟩
    by_contra hvA
    have hvAc : v ∈ Aᶜ := Finset.mem_compl.mpr hvA
    rcases hI₁_max v hvAc with hvI₁' | ⟨w, hwI₁, hvw⟩
    · exact hvI₁ hvI₁'
    · exact hI_ind hvI (hI₁_sub_I hwI₁) (G.ne_of_adj hvw) hvw
  have hI_dom : G.IsDominating (I : Set α) := fun v => hI_max v (Finset.mem_univ v)
  have hi_le : G.indepDominationNumber ≤ I₁.card + I₂.card := by
    have hcard_eq : I.card = I₁.card + I₂.card := by
      have hunion : I₁ ∪ I₂ = I := Finset.union_sdiff_of_subset hI₁_sub_I
      have hdisj : Disjoint I₁ I₂ := Finset.disjoint_sdiff
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    rw [← hcard_eq]
    exact indepDominationNumber_le_of_isIndepDominating G hI_ind hI_dom
  have hI₁_le_alpha : I₁.card ≤ (G.induce (↑Aᶜ : Set α)).indepNum :=
    card_le_induce_indepNum G Aᶜ I₁ hI₁_sub_Ac hI₁_ind
  -- Set `Y₂ = (N A \ J) \ I₂`. Every neighbour of every `u ∈ I₂` lies in `Y₂`.
  let Y₂ : Finset α := (N A \ J) \ I₂
  have hI₂Y₂_disj : Disjoint I₂ Y₂ := Finset.disjoint_sdiff
  have hstep : ∀ u ∈ I₂, ∀ w, G.Adj u w → w ∈ Y₂ := by
    intro u hu w huw
    have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
    have huA : u ∈ A := hI₂_sub_A hu
    have hwNA : w ∈ N A := Finset.mem_filter.mpr ⟨Finset.mem_univ w, u, huA, huw⟩
    have hw_not_I : w ∉ I := fun hwI => hI_ind huI hwI (G.ne_of_adj huw) huw
    have hw_not_J : w ∉ J := fun hwJ => hw_not_I (hI₁_sub_I (hJ_sub_I₁ hwJ))
    have hw_not_I₂ : w ∉ I₂ := fun hwI₂ => hw_not_I (Finset.mem_sdiff.mp hwI₂).1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwNA, hw_not_J⟩, hw_not_I₂⟩
  have hY₂_le_m : Y₂.card ≤ (internalEdges G (N A)).card :=
    (Finset.card_le_card Finset.sdiff_subset).trans hY_le_m
  -- Split on `m = 0` vs `m ≥ 1`.
  by_cases hm : (internalEdges G (N A)).card = 0
  · simp only [hm, ↓reduceIte, add_zero]
    have hY₂_empty : Y₂ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hm ▸ hY₂_le_m))
    have hI₂_empty : I₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hpos : 0 < (G.neighborFinset u).card := by
        rw [card_neighborFinset_eq_degree]; exact hdeg_pos u
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hwY₂ : w ∈ Y₂ := hstep u hu w ((mem_neighborFinset G u w).mp hw)
      rw [hY₂_empty] at hwY₂
      exact Finset.notMem_empty w hwY₂
    rw [hI₂_empty, Finset.card_empty, add_zero] at hi_le
    exact hi_le.trans hI₁_le_alpha
  · simp only [hm, ↓reduceIte]
    -- Take a minimum path cover `P` of size `G.pathCoverNumber`.
    obtain ⟨P, hPcard, hP⟩ := exists_isPathCover_pathCoverNumber G
    obtain ⟨z, hzJ⟩ := hJ_ne
    have hz_not_I₂ : z ∉ I₂ := fun hzI₂ =>
      (Finset.mem_sdiff.mp (hJ_sub hzJ)).2 (hI₂_sub_A hzI₂)
    have hz_not_Y₂ : z ∉ Y₂ := fun hzY₂ =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzY₂).1).2 hzJ
    obtain ⟨s₀, hs₀P, hzs₀⟩ := Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ z))
    have hs₀_bound : (I₂ ∩ s₀).card ≤ (Y₂ ∩ s₀).card := by
      obtain ⟨u, v, p, hp, rfl⟩ := hP.2.2 s₀ hs₀P
      exact path_inter_card_le_of_mem_outside G I₂ Y₂ hI₂Y₂_disj hstep p hp hzs₀
        hz_not_I₂ hz_not_Y₂
    have hother_bound : ∀ s ∈ P.erase s₀, (I₂ ∩ s).card ≤ (Y₂ ∩ s).card + 1 := by
      intro s hs
      obtain ⟨u, v, p, hp, rfl⟩ := hP.2.2 s (Finset.mem_of_mem_erase hs)
      exact path_inter_card_le_add_one G I₂ Y₂ hI₂Y₂_disj hstep p hp
    have hI₂_bound : I₂.card ≤ Y₂.card + P.card - 1 := by
      rw [card_eq_sum_inter_of_isPathCover G P hP I₂,
        card_eq_sum_inter_of_isPathCover G P hP Y₂,
        ← Finset.add_sum_erase P (fun s => (I₂ ∩ s).card) hs₀P,
        ← Finset.add_sum_erase P (fun s => (Y₂ ∩ s).card) hs₀P]
      have hsum_le : ∑ s ∈ P.erase s₀, (I₂ ∩ s).card ≤
          ∑ s ∈ P.erase s₀, ((Y₂ ∩ s).card + 1) :=
        Finset.sum_le_sum hother_bound
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hs₀P] at hsum_le
      have hPpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨s₀, hs₀P⟩
      omega
    have hPpos : 1 ≤ G.pathCoverNumber := one_le_pathCoverNumber G (by omega)
    rw [hPcard] at hI₂_bound
    omega

/--
**Written on the Wall II, Conjecture 418b (for all connected graphs on `n ≥ 2` vertices).**

For every finite simple connected graph `G` on `n ≥ 2` vertices,
$$i(G) \le \alpha(G[V - A]) + |E(G[N(A)])| \cdot p(G),$$
where `i(G)` is the independent domination number, `A` is the set of vertices of minimum degree,
`N(A)` is the open neighbourhood of `A`, and `p(G)` is the path cover number.
-/
theorem conjecture418b_of_one_lt_card {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    G.indepDominationNumber ≤
      (G.induce (↑Aᶜ : Set α)).indepNum + (internalEdges G (N A)).card * G.pathCoverNumber := by
  intro A N
  by_cases hreg : A = Finset.univ
  · -- Regular case: `A = V`, so every vertex has degree `G.minDegree ≥ 1`.
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hn
    have hdeg_eq : ∀ v : α, G.degree v = G.minDegree := fun v => by
      have hvA : v ∈ A := hreg ▸ Finset.mem_univ v
      exact (Finset.mem_filter.mp hvA).2
    have hdeg_pos : ∀ v : α, 0 < G.degree v := fun v => h.preconnected.degree_pos_of_nontrivial v
    have hNA_eq : N A = Finset.univ := by
      ext v
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hpos : 0 < (G.neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree]; exact hdeg_pos v
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, hreg ▸ Finset.mem_univ u, ((mem_neighborFinset G v u).mp hu).symm⟩
    have hedge_eq : internalEdges G (N A) = G.edgeFinset := by
      simp [internalEdges, hNA_eq]
    have hPpos : 1 ≤ G.pathCoverNumber := one_le_pathCoverNumber G (by omega)
    -- If `G.minDegree = 1`, then `G` is `1`-regular and connected, forcing `|V| = 2` and `i(G) = 1`.
    by_cases hmd1 : G.minDegree = 1
    · obtain ⟨v₀⟩ := ‹Nonempty α›
      have hpos0 : 0 < (G.neighborFinset v₀).card := by
        rw [card_neighborFinset_eq_degree]; exact hdeg_pos v₀
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp hpos0
      have hv₀₁ : G.Adj v₀ v₁ := (mem_neighborFinset G v₀ v₁).mp hv₁
      have hdom : G.IsDominating ({v₀} : Finset α) := by
        intro w
        obtain ⟨p⟩ := h.preconnected v₀ w
        cases p with
        | nil => exact Or.inl (Finset.mem_singleton_self v₀)
        | @cons _ b _ hb p' =>
          -- Every neighbour of `v₀` must equal `v₁`, and every neighbour of `v₁` must equal `v₀`.
          have hb_eq : b = v₁ := by
            have hcard1 : (G.neighborFinset v₀).card = 1 := by
              rw [card_neighborFinset_eq_degree, hdeg_eq v₀, hmd1]
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
            have h1 : b ∈ ({x} : Finset α) := hx ▸ (mem_neighborFinset G v₀ b).mpr hb
            have h2 : v₁ ∈ ({x} : Finset α) := hx ▸ hv₁
            simp only [Finset.mem_singleton] at h1 h2
            rw [h1, h2]
          subst b
          -- Induct on walks in `{v₀, v₁}`: every reachable vertex from `v₁` is `v₀` or `v₁`.
          have hmem_pair : ∀ (x y : α) (q : G.Walk x y), (x = v₀ ∨ x = v₁) → y = v₀ ∨ y = v₁ := by
            intro x y q
            induction q with
            | nil => exact id
            | @cons a c d hac q' ihq =>
              intro ha
              apply ihq
              rcases ha with ha | ha
              · rw [ha] at hac
                right
                have hcard1 : (G.neighborFinset v₀).card = 1 := by
                  rw [card_neighborFinset_eq_degree, hdeg_eq v₀, hmd1]
                obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
                have h1 : c ∈ ({z} : Finset α) := hz ▸ (mem_neighborFinset G v₀ c).mpr hac
                have h2 : v₁ ∈ ({z} : Finset α) := hz ▸ hv₁
                simp only [Finset.mem_singleton] at h1 h2
                rw [h1, h2]
              · rw [ha] at hac
                left
                have hcard1 : (G.neighborFinset v₁).card = 1 := by
                  rw [card_neighborFinset_eq_degree, hdeg_eq v₁, hmd1]
                obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
                have h1 : c ∈ ({z} : Finset α) := hz ▸ (mem_neighborFinset G v₁ c).mpr hac
                have h2 : v₀ ∈ ({z} : Finset α) := hz ▸ (mem_neighborFinset G v₁ v₀).mpr hv₀₁.symm
                simp only [Finset.mem_singleton] at h1 h2
                rw [h1, h2]
          rcases hmem_pair v₁ w p' (Or.inr rfl) with hw0 | hw1
          · rw [hw0]; exact Or.inl (Finset.mem_singleton_self v₀)
          · rw [hw1]; exact Or.inr ⟨v₀, Finset.mem_singleton_self v₀, hv₀₁.symm⟩
      have hi1 : G.indepDominationNumber ≤ 1 := by
        have hind : G.IsIndepSet (({v₀} : Finset α) : Set α) := by simp [IsIndepSet]
        exact indepDominationNumber_le_of_isIndepDominating G hind hdom
      have hm1 : 1 ≤ (internalEdges G (N A)).card := by
        rw [hedge_eq]
        exact Finset.card_pos.mpr ⟨s(v₀, v₁), mem_edgeFinset.mpr hv₀₁⟩
      have hmul : 1 ≤ (internalEdges G (N A)).card * G.pathCoverNumber :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      omega
    · -- `G.minDegree ≥ 2`, so by handshaking `|V| ≤ |E(G)| ≤ |E(G)| * p(G)`.
      obtain ⟨v₀⟩ := ‹Nonempty α›
      have hmd_pos : 0 < G.minDegree := hdeg_eq v₀ ▸ hdeg_pos v₀
      have hmd_ge2 : 2 ≤ G.minDegree := by omega
      have hhand := G.sum_degrees_eq_twice_card_edges
      have hsum_ge : 2 * Fintype.card α ≤ ∑ v : α, G.degree v := by
        calc 2 * Fintype.card α
            = ∑ _v : α, 2 := by simp [mul_comm]
          _ ≤ ∑ v : α, G.degree v := Finset.sum_le_sum fun v _ => by rw [hdeg_eq v]; exact hmd_ge2
      have hcard_le_edges : Fintype.card α ≤ (internalEdges G (N A)).card := by
        rw [hedge_eq]; omega
      have hi_le_card : G.indepDominationNumber ≤ Fintype.card α :=
        indepDominationNumber_le_card G
      have hmul : (internalEdges G (N A)).card ≤ (internalEdges G (N A)).card * G.pathCoverNumber :=
        Nat.le_mul_of_pos_right _ hPpos
      omega
  · -- Non-regular case: follows immediately from the stronger additive bound.
    have hadd : G.indepDominationNumber ≤
        (G.induce (↑Aᶜ : Set α)).indepNum +
          if (internalEdges G (N A)).card = 0 then 0
          else (internalEdges G (N A)).card + G.pathCoverNumber - 1 :=
      conjecture418b_nonregular_additive G h hn hreg
    by_cases hm : (internalEdges G (N A)).card = 0
    · simp only [hm, ↓reduceIte, add_zero, zero_mul] at hadd ⊢
      exact hadd
    · simp only [hm, ↓reduceIte] at hadd
      have hPpos : 1 ≤ G.pathCoverNumber := one_le_pathCoverNumber G (by omega)
      have hm1 : 1 ≤ (internalEdges G (N A)).card := Nat.one_le_iff_ne_zero.mpr hm
      have hineq : (internalEdges G (N A)).card + G.pathCoverNumber - 1 ≤
          (internalEdges G (N A)).card * G.pathCoverNumber := by
        have hmul : (internalEdges G (N A)).card + G.pathCoverNumber ≤
            (internalEdges G (N A)).card * G.pathCoverNumber + 1 := by
          nlinarith
        omega
      exact hadd.trans (Nat.add_le_add_left hineq _)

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
      (G.induce (↑Aᶜ : Set α)).indepNum + (internalEdges G (N A)).card * G.pathCoverNumber :=
  conjecture418b_of_one_lt_card G h (by omega)

end WrittenOnTheWallII.GraphConjecture418b
