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
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Written on the Wall II — Conjecture 242

Complete Lean 4 proof of Written on the Wall II (Graffiti.pc) Conjecture #242, together with a
strictly stronger sharp integer diameter bound:

For every nontrivial finite tree $G$, letting $S = N[D_2]$ be the closed neighborhood of the set
$D_2$ of vertices of degree $2$,
$$
  c(G[S]) + \operatorname{diam}(G) \le 2\,\gamma_t(G),
$$
where $c(G[S])$ is the number of connected components of $G[S]$ and $\gamma_t(G)$ is the total
domination number of $G$. Since $\operatorname{ecc}_{\mathrm{avg}}(G) \le \operatorname{diam}(G)$,
this immediately implies Written on the Wall II Conjecture #242:
$$
  \frac{c(G[S]) + \operatorname{ecc}_{\mathrm{avg}}(G)}{2} \le \gamma_t(G).
$$
Equality in the stronger bound is attained by $P_4$ ($c = 1$, $\operatorname{diam} = 3$,
$\gamma_t = 2$).

## Proof overview

Fix a diametral path $P = (v_0, \dots, v_d)$ of $G$ ($d = \operatorname{diam}(G) \ge 1$) and a
total dominating set $D$. Double-counting edges between $D$ and $V(P)$ gives
$$
  2|D| = (d + 1) + \sum_{x \in D} \sigma(x) + \sum_{i = 0}^{d} \tau(i),
$$
where $\sigma(x) = 2 - |N(x) \cap V(P)|$ and $\tau(i) = |N(v_i) \cap D| - 1 \ge 0$.
Removing $V(P)$ partitions $V \setminus V(P)$ into branches $B(y)$ rooted at neighbors
$y \in N(v_i) \setminus V(P)$. Each off-path component of $G[S]$ lies inside a single branch and
consumes at least $1$ unit of $\sigma$-surplus from its branch; every non-leaf branch ($|B(y)| \ge 2$)
retains net surplus $E_{\mathrm{br}}(y) \ge 1$ (**Universal Non-Leaf Branch Lemma**).

The on-path components of $G[S]$ intersect $V(P)$ in pairwise disjoint, non-adjacent intervals
$[l_k, u_k]$ ($0 \le k < r$). Every gap $G_j = (u_j, l_{j+1})$ and both its endpoints have degree
$\ge 3$, hence carry at least one off-path branch. If an interior interval is a singleton
($l_k = u_k$, $0 < k < r - 1$), its branch rooted at a degree-$2$ neighbor satisfies either
$E(l_k) \ge 2$ or ($E(l_k) \ge 1$ and $v_{l_k} \in D$). Allocating surplus across the $r - 1$ gaps
without double-counting gives $\sum_{i=0}^{d} (E(i) + \tau(i)) \ge r - 1$, yielding
$2|D| \ge (d + 1) + c_{\mathrm{off}} + (r - 1) = d + c(G[S])$.

*Reference:*
- [Ermelinda DeLaViña, Written on the Wall II (Conjecture #242)](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

/-! ### Shared `SimpleGraph` definitions (matching `formal-conjectures`) -/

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

/-! ### Private tree-path helpers -/

section TreePaths

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def treePath (hG : G.IsTree) (u v : V) : G.Path u v :=
  ⟨(hG.connected.exists_isPath u v).choose, (hG.connected.exists_isPath u v).choose_spec⟩

private lemma treePath_eq_of_isPath (hG : G.IsTree) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) : p = (treePath hG u v).1 :=
  congrArg Subtype.val ((hG.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ (treePath hG u v))

private lemma treePath_subset_of_walk [DecidableEq V] (hG : G.IsTree) {u v : V} (w : G.Walk u v) :
    (treePath hG u v).1.support ⊆ w.support := by
  have h : (treePath hG u v).1 = (w.toPath : G.Walk u v) :=
    (treePath_eq_of_isPath hG w.toPath.1 w.toPath.2).symm
  rw [h]
  exact w.support_toPath_subset_support

private lemma treePath_length_eq_dist [DecidableEq V] (hG : G.IsTree) (u v : V) :
    (treePath hG u v).1.length = G.dist u v := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := hG.connected.exists_walk_length_eq_dist u v
    have h : (treePath hG u v).1 = w.toPath.1 :=
      (treePath_eq_of_isPath hG w.toPath.1 w.toPath.2).symm
    rw [h, ← hw]
    exact Walk.length_bypass_le_length w
  · exact G.dist_le (treePath hG u v).1

private lemma treePath_reverse (hG : G.IsTree) (u v : V) :
    (treePath hG v u).1 = (treePath hG u v).1.reverse :=
  (treePath_eq_of_isPath hG (treePath hG u v).1.reverse (treePath hG u v).2.reverse).symm

private lemma isPath_append_of_inter_eq {u m v : V} {p : G.Walk u m} {q : G.Walk m v}
    (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = m) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp y hxq hxy
  subst hxy
  have hxq' : x ∈ q.support := List.mem_of_mem_tail hxq
  have hxm : x = m := hinter x hxp hxq'
  subst hxm
  have hhead : q.support = x :: q.support.tail := by cases q <;> rfl
  have hnd := hq.support_nodup
  rw [hhead, List.nodup_cons] at hnd
  exact hnd.1 hxq

private lemma not_adj_of_common_neighbor (hG : G.IsTree) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) : False := by
  have hne_xy : x ≠ y := hxy.ne
  have hne_yz : y ≠ z := hyz.ne
  have hne_xz : x ≠ z := hxz.ne
  have hp1 : (Walk.cons hxz Walk.nil).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.nil, by simp [hne_xz]⟩
  have hp2 : (Walk.cons hxy (Walk.cons hyz Walk.nil)).IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    exact ⟨⟨Walk.IsPath.nil, by simp [hne_yz]⟩, by simp [hne_xy, hne_xz]⟩
  have heq : (Walk.cons hxz Walk.nil : G.Walk x z) =
      Walk.cons hxy (Walk.cons hyz Walk.nil) := by
    rw [treePath_eq_of_isPath hG _ hp1, treePath_eq_of_isPath hG _ hp2]
  have hlen := congrArg Walk.length heq
  simp at hlen

private lemma mem_support_of_induced_reachable [DecidableEq V] (hG : G.IsTree) {S : Set V}
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hreach : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∀ x ∈ (treePath hG u v).1.support, x ∈ S := by
  obtain ⟨w⟩ := hreach
  have hsub := treePath_subset_of_walk hG (w.map (SimpleGraph.Embedding.induce S).toHom)
  intro x hx
  have hx' := hsub hx
  rw [Walk.support_map, List.mem_map] at hx'
  obtain ⟨⟨y, hy⟩, -, rfl⟩ := hx'
  exact hy

private def subwalkAux {u₀ u₁ : V} (p : G.Walk u₀ u₁) :
    ∀ (k a : ℕ), a + k ≤ p.length → G.Walk (p.getVert a) (p.getVert (a + k))
  | 0, _, _ => .nil
  | k + 1, a, h =>
      (Walk.cons (p.adj_getVert_succ (by omega)) (subwalkAux p k (a + 1) (by omega))).copy
        rfl (by congr 1; omega)

private lemma subwalkAux_length {u₀ u₁ : V} (p : G.Walk u₀ u₁) :
    ∀ (k a : ℕ) (h : a + k ≤ p.length), (subwalkAux p k a h).length = k
  | 0, _, _ => rfl
  | k + 1, a, h => by
      simp [subwalkAux, subwalkAux_length p k (a + 1) (by omega)]

private lemma mem_subwalkAux_support {u₀ u₁ : V} (p : G.Walk u₀ u₁) :
    ∀ (k a : ℕ) (h : a + k ≤ p.length) (x : V),
      x ∈ (subwalkAux p k a h).support ↔ ∃ t ≤ k, p.getVert (a + t) = x
  | 0, a, _, x => by
      simp [subwalkAux, eq_comm]
  | k + 1, a, h, x => by
      simp only [subwalkAux, Walk.support_copy, Walk.support_cons, List.mem_cons,
        mem_subwalkAux_support p k (a + 1) (by omega)]
      constructor
      · rintro (rfl | ⟨t, ht, rfl⟩)
        · exact ⟨0, by omega, by simp⟩
        · exact ⟨t + 1, by omega, by congr 1; omega⟩
      · rintro ⟨t, ht, rfl⟩
        rcases t with _ | t
        · exact Or.inl (by simp)
        · exact Or.inr ⟨t, by omega, by congr 1; omega⟩

private lemma getVert_inj_of_isPath {u₀ u₁ : V} {p : G.Walk u₀ u₁} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) :
    i = j := by
  rw [p.getVert_eq_support_getElem hi, p.getVert_eq_support_getElem hj] at heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq

private lemma subwalkAux_isPath {u₀ u₁ : V} {p : G.Walk u₀ u₁} (hp : p.IsPath) :
    ∀ (k a : ℕ) (h : a + k ≤ p.length), (subwalkAux p k a h).IsPath
  | 0, _, _ => Walk.IsPath.nil
  | k + 1, a, h => by
      rw [subwalkAux, Walk.isPath_copy, Walk.cons_isPath_iff]
      refine ⟨subwalkAux_isPath hp k (a + 1) (by omega), ?_⟩
      rw [mem_subwalkAux_support]
      rintro ⟨t, ht, heq⟩
      have := getVert_inj_of_isPath hp (by omega) (by omega) heq
      omega

end TreePaths

/-! ### Core proof of the stronger diameter bound -/

section CoreProof

private lemma exists_adj_of_connected_nontrivial {V : Type*} [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) (v : V) :
    ∃ w, G.Adj v w := by
  obtain ⟨u, hu⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v u
  cases p with
  | nil => exact absurd rfl hu
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma exists_min_totalDominating {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    ∃ D : Finset V, G.IsTotalNDominatingSet G.totalDominationNumber D := by
  have hne : {n | ∃ D : Finset V, G.IsTotalNDominatingSet n D}.Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, ⟨?_, Finset.card_univ⟩⟩
    intro v
    obtain ⟨w, hw⟩ := exists_adj_of_connected_nontrivial G hconn v
    exact ⟨w, Finset.mem_univ w, hw⟩
  exact Nat.sInf_mem hne

variable {V : Type*} [Fintype V]

private lemma strong_diameter_bound_of_totalDominating [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (D : Finset V) (hD : G.IsTotalDominating (D : Set V)) :
    let S := G.closedNeighborhoodOf (G.verticesOfDegree 2)
    Nat.card (G.induce S).ConnectedComponent + G.diam ≤ 2 * D.card := by
  open scoped Classical in
  intro S
  have hconn : G.Connected := hG.connected
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  set d := G.diam with hd_def
  obtain ⟨u₀, u₁, hdist_u⟩ := G.exists_dist_eq_diam
  set P : G.Walk u₀ u₁ := (treePath hG u₀ u₁).1
  have hP_path : P.IsPath := (treePath hG u₀ u₁).2
  have hP_len : P.length = d := by
    rw [treePath_length_eq_dist hG u₀ u₁, hdist_u]
  have hd_pos : 0 < d := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    have hpos : 0 < G.dist a b :=
      Nat.pos_of_ne_zero (fun h0 => hab ((hconn.dist_eq_zero_iff).mp h0))
    exact lt_of_lt_of_le hpos (G.dist_le_diam hediam)
  -- Vertices along the diametral path P
  let pv : Fin (d + 1) → V := fun i => P.getVert i.1
  let Pset : Finset V := Finset.univ.image pv
  have hpv_inj : Function.Injective pv := by
    intro i j hij
    exact Fin.ext (getVert_inj_of_isPath hP_path (by omega) (by omega) hij)
  have hpv_mem_P : ∀ i : Fin (d + 1), pv i ∈ P.support := fun i =>
    Walk.mem_support_iff_exists_getVert.mpr ⟨i.1, rfl, by omega⟩
  have hmem_Pset_iff : ∀ x : V, x ∈ Pset ↔ x ∈ P.support := by
    intro x
    simp only [Pset, Finset.mem_image, Finset.mem_univ, true_and,
      Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, rfl, by omega⟩
    · rintro ⟨k, rfl, hk⟩
      exact ⟨⟨k, by omega⟩, rfl⟩
  have hpv_adj_succ : ∀ (i : Fin (d + 1)) (hi : i.1 < d),
      G.Adj (pv i) (pv ⟨i.1 + 1, by omega⟩) := fun i hi =>
    P.adj_getVert_succ (by omega)
  -- Subpaths along P coincide with treePath
  have htreePath_pv : ∀ (i j : Fin (d + 1)), i ≤ j →
      G.dist (pv i) (pv j) = j.1 - i.1 ∧
      ∀ x, x ∈ (treePath hG (pv i) (pv j)).1.support ↔
        ∃ k : Fin (d + 1), i ≤ k ∧ k ≤ j ∧ pv k = x := by
    intro i j hij
    have hsub_len : i.1 + (j.1 - i.1) ≤ P.length := by omega
    let q : G.Walk (pv i) (pv j) :=
      (subwalkAux P (j.1 - i.1) i.1 hsub_len).copy rfl (by simp [pv]; congr 1; omega)
    have hq_path : q.IsPath := by
      rw [Walk.isPath_copy]
      exact subwalkAux_isPath hP_path (j.1 - i.1) i.1 hsub_len
    have hq_eq : q = (treePath hG (pv i) (pv j)).1 := treePath_eq_of_isPath hG q hq_path
    constructor
    · rw [← treePath_length_eq_dist hG, ← hq_eq]
      simp [q, subwalkAux_length]
    · intro x
      rw [← hq_eq]
      simp only [q, Walk.support_copy, mem_subwalkAux_support]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨i.1 + t, by omega⟩, by exact Fin.mk_le_mk.mpr (by omega),
          by exact Fin.mk_le_mk.mpr (by omega), rfl⟩
      · rintro ⟨k, hik, hkj, rfl⟩
        have hik' : i.1 ≤ k.1 := hik
        have hkj' : k.1 ≤ j.1 := hkj
        exact ⟨k.1 - i.1, by omega, by simp [pv]; congr 1; omega⟩
  -- Adjacency between vertices on P is exact consecutive indexing
  have hadj_pv_iff : ∀ (i j : Fin (d + 1)),
      G.Adj (pv i) (pv j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j
    constructor
    · intro hadj
      have hdist1 : G.dist (pv i) (pv j) = 1 := by
        have hle : G.dist (pv i) (pv j) ≤ 1 := G.dist_le (Walk.cons hadj Walk.nil)
        have hne : G.dist (pv i) (pv j) ≠ 0 := fun h0 =>
          hadj.ne ((hconn.dist_eq_zero_iff).mp h0)
        omega
      rcases le_total i j with hij | hji
      · have := (htreePath_pv i j hij).1
        omega
      · rw [G.dist_comm] at hdist1
        have := (htreePath_pv j i hji).1
        omega
    · rintro (h | h)
      · have : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [this]
        exact hpv_adj_succ i (by omega)
      · have : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
        rw [this]
        exact (hpv_adj_succ j (by omega)).symm
  -- Any vertex off P has at most one neighbor on P
  have hoff_unique_pv : ∀ {x : V}, x ∉ Pset → ∀ {i j : Fin (d + 1)},
      G.Adj x (pv i) → G.Adj x (pv j) → i = j := by
    intro x hx i j hi hj
    by_contra hne
    have hpv_ne : pv i ≠ pv j := fun h => hne (hpv_inj h)
    have hq_path : (Walk.cons hi.symm (Walk.cons hj Walk.nil)).IsPath := by
      rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
      refine ⟨⟨Walk.IsPath.nil, ?_⟩, ?_⟩
      · simp [hj.ne]
      · simp [hi.ne.symm, hpv_ne]
    have hq_eq := treePath_eq_of_isPath hG _ hq_path
    have hx_mem : x ∈ (treePath hG (pv i) (pv j)).1.support := by
      rw [← hq_eq]; simp
    rcases le_total i j with hij | hji
    · obtain ⟨k, -, -, hk⟩ := ((htreePath_pv i j hij).2 x).mp hx_mem
      exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
    · rw [treePath_reverse hG (pv j) (pv i), Walk.support_reverse, List.mem_reverse] at hx_mem
      obtain ⟨k, -, -, hk⟩ := ((htreePath_pv j i hji).2 x).mp hx_mem
      exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
  -- Endpoints of P have degree 1
  have hpv_zero_neighbors : ∀ x : V, G.Adj (pv ⟨0, by omega⟩) x → x = pv ⟨1, by omega⟩ := by
    intro x hadj
    by_cases hxP : x ∈ Pset
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxP
      have := (hadj_pv_iff ⟨0, by omega⟩ j).mp hadj
      dsimp only at this
      exact congrArg pv (Fin.ext (by dsimp; omega))
    · exfalso
      have hx_not_P : x ∉ P.support := fun h => hxP ((hmem_Pset_iff x).mpr h)
      have hadj0 : G.Adj x u₀ := by
        have h0 : pv ⟨0, by omega⟩ = u₀ := P.getVert_zero
        rw [h0] at hadj
        exact hadj.symm
      have hpath : (Walk.cons hadj0 P).IsPath := hP_path.cons hx_not_P
      have hdist : G.dist x u₁ = d + 1 := by
        rw [← treePath_length_eq_dist hG, ← treePath_eq_of_isPath hG _ hpath]
        simp [hP_len]
      have hle : G.dist x u₁ ≤ d := G.dist_le_diam hediam
      omega
  have hpv_last_neighbors : ∀ x : V, G.Adj (pv ⟨d, by omega⟩) x → x = pv ⟨d - 1, by omega⟩ := by
    intro x hadj
    by_cases hxP : x ∈ Pset
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxP
      have := (hadj_pv_iff ⟨d, by omega⟩ j).mp hadj
      dsimp only at this
      have hj_lt : j.1 < d + 1 := j.2
      exact congrArg pv (Fin.ext (by dsimp; omega))
    · exfalso
      have hx_not_P : x ∉ P.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        exact fun h => hxP ((hmem_Pset_iff x).mpr h)
      have hadjd : G.Adj x u₁ := by
        have hd_eq : pv ⟨d, by omega⟩ = u₁ := by
          simpa [pv, hP_len] using P.getVert_length
        rw [hd_eq] at hadj
        exact hadj.symm
      have hpath : (Walk.cons hadjd P.reverse).IsPath := hP_path.reverse.cons hx_not_P
      have hdist : G.dist x u₀ = d + 1 := by
        rw [← treePath_length_eq_dist hG, ← treePath_eq_of_isPath hG _ hpath]
        simp [hP_len]
      have hle : G.dist x u₀ ≤ d := G.dist_le_diam hediam
      omega
  have hdeg_zero : G.degree (pv ⟨0, by omega⟩) = 1 := by
    have hset : G.neighborFinset (pv ⟨0, by omega⟩) = {pv ⟨1, by omega⟩} := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨hpv_zero_neighbors x, fun h => h ▸ hpv_adj_succ ⟨0, by omega⟩ hd_pos⟩
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  have hdeg_last : G.degree (pv ⟨d, by omega⟩) = 1 := by
    have hset : G.neighborFinset (pv ⟨d, by omega⟩) = {pv ⟨d - 1, by omega⟩} := by
      ext x
      simp only [mem_neighborFinset, Finset.mem_singleton]
      refine ⟨hpv_last_neighbors x, fun h => ?_⟩
      rw [h]
      have hsub := hpv_adj_succ ⟨d - 1, by omega⟩ (by dsimp; omega)
      have hidx : (⟨(⟨d - 1, by omega⟩ : Fin (d + 1)).1 + 1, by dsimp; omega⟩ : Fin (d + 1)) =
          ⟨d, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx] at hsub
      exact hsub.symm
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  -- Neighborhood cap on Pset: ≤ 2 everywhere, ≤ 1 off Pset
  let degP : V → ℕ := fun x => (G.neighborFinset x ∩ Pset).card
  have hdegP_off_le : ∀ {x : V}, x ∉ Pset → degP x ≤ 1 := by
    intro x hx
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    simp only [Finset.mem_inter, mem_neighborFinset, Pset, Finset.mem_image,
      Finset.mem_univ, true_and] at ha hb
    obtain ⟨ha_adj, i, rfl⟩ := ha
    obtain ⟨hb_adj, j, rfl⟩ := hb
    exact congrArg pv (hoff_unique_pv hx ha_adj hb_adj)
  have hdegP_on_le : ∀ i : Fin (d + 1), degP (pv i) ≤ 2 := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      calc degP (pv ⟨0, by omega⟩)
          ≤ (G.neighborFinset (pv ⟨0, by omega⟩)).card :=
            Finset.card_le_card Finset.inter_subset_left
        _ = 1 := by rw [card_neighborFinset_eq_degree, hdeg_zero]
        _ ≤ 2 := by omega
    · by_cases hid : i.1 = d
      · have hi_eq : i = ⟨d, by omega⟩ := Fin.ext hid
        rw [hi_eq]
        calc degP (pv ⟨d, by omega⟩)
            ≤ (G.neighborFinset (pv ⟨d, by omega⟩)).card :=
              Finset.card_le_card Finset.inter_subset_left
          _ = 1 := by rw [card_neighborFinset_eq_degree, hdeg_last]
          _ ≤ 2 := by omega
      · have hsub : G.neighborFinset (pv i) ∩ Pset ⊆
            {pv ⟨i.1 - 1, by omega⟩, pv ⟨i.1 + 1, by omega⟩} := by
          intro x hx
          simp only [Finset.mem_inter, mem_neighborFinset, Pset, Finset.mem_image,
            Finset.mem_univ, true_and] at hx
          obtain ⟨hadj, j, rfl⟩ := hx
          have := (hadj_pv_iff i j).mp hadj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases this with h | h
          · exact Or.inr (congrArg pv (Fin.ext (by dsimp; omega)))
          · exact Or.inl (congrArg pv (Fin.ext (by dsimp; omega)))
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hdegP_le_two : ∀ x : V, degP x ≤ 2 := by
    intro x
    by_cases hx : x ∈ Pset
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hdegP_on_le i
    · exact le_trans (hdegP_off_le hx) (by omega)
  have hdegP_internal : ∀ (i : Fin (d + 1)), 0 < i.1 → i.1 < d → degP (pv i) = 2 := by
    intro i hi0 hid
    have heq : G.neighborFinset (pv i) ∩ Pset =
        {pv ⟨i.1 - 1, by omega⟩, pv ⟨i.1 + 1, by omega⟩} := by
      ext x
      simp only [Finset.mem_inter, mem_neighborFinset, Pset, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, j, rfl⟩
        rcases (hadj_pv_iff i j).mp hadj with h | h
        · exact Or.inr (congrArg pv (Fin.ext (by dsimp; omega)))
        · exact Or.inl (congrArg pv (Fin.ext (by dsimp; omega)))
      · rintro (rfl | rfl)
        · exact ⟨(hadj_pv_iff i ⟨i.1 - 1, by omega⟩).mpr (Or.inr (by dsimp; omega)),
            ⟨i.1 - 1, by omega⟩, rfl⟩
        · exact ⟨(hadj_pv_iff i ⟨i.1 + 1, by omega⟩).mpr (Or.inl rfl),
            ⟨i.1 + 1, by omega⟩, rfl⟩
    rw [show degP (pv i) = (G.neighborFinset (pv i) ∩ Pset).card from rfl, heq,
      Finset.card_pair]
    intro h
    have := congrArg Fin.val (hpv_inj h)
    dsimp only at this
    omega
  -- Projection onto P: unique vertex pv (proj u) closest to u
  have hexists_proj : ∀ u : V, ∃ i : Fin (d + 1),
      ∀ x ∈ (treePath hG u (pv i)).1.support, x ∈ Pset → x = pv i := by
    intro u
    let q := (treePath hG u u₀).1
    have hq_path : q.IsPath := (treePath hG u u₀).2
    have hex : ∃ k : ℕ, k ≤ q.length ∧ q.getVert k ∈ Pset := by
      refine ⟨q.length, le_rfl, ?_⟩
      rw [Walk.getVert_length, hmem_Pset_iff]
      exact P.start_mem_support
    let k₀ := Nat.find hex
    have hk₀ : k₀ ≤ q.length ∧ q.getVert k₀ ∈ Pset := Nat.find_spec hex
    obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp hk₀.2
    refine ⟨i, ?_⟩
    have hmem_q : pv i ∈ q.support :=
      Walk.mem_support_iff_exists_getVert.mpr ⟨k₀, hi_eq.symm, hk₀.1⟩
    have htake : (q.takeUntil (pv i) hmem_q) = (treePath hG u (pv i)).1 :=
      treePath_eq_of_isPath hG _ (hq_path.takeUntil hmem_q)
    intro x hx hxP
    rw [← htake] at hx
    have hx_q : x ∈ q.support := Walk.support_takeUntil_subset_support q hmem_q hx
    obtain ⟨k, hkx, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hx_q
    have hk₀_le_k : k₀ ≤ k := Nat.find_min' hex ⟨hkle, hkx.symm ▸ hxP⟩
    by_contra hne
    have hspec := q.take_spec hmem_q
    have hlen_spec : (q.takeUntil (pv i) hmem_q).length + (q.dropUntil (pv i) hmem_q).length =
        q.length := by
      rw [← Walk.length_append, hspec]
    obtain ⟨m, hmx, hmle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    have hmlt : m < (q.takeUntil (pv i) hmem_q).length := by
      rcases lt_or_eq_of_le hmle with h | h
      · exact h
      · exfalso
        rw [h, Walk.getVert_length] at hmx
        exact hne hmx.symm
    have hget : q.getVert m = x := by
      have h1 := congrArg (fun w : G.Walk u u₀ => w.getVert m) hspec
      rw [Walk.getVert_append] at h1
      have hif : m < (q.takeUntil (pv i) hmem_q).length := hmlt
      simp only [hif, ↓reduceIte] at h1
      exact h1.symm.trans hmx
    have hmeq : m = k := getVert_inj_of_isPath hq_path (by omega) hkle (hget.trans hkx.symm)
    have hlen_take : (q.takeUntil (pv i) hmem_q).length = k₀ := by
      have hget_end : q.getVert (q.takeUntil (pv i) hmem_q).length = pv i := by
        have h1 := congrArg
          (fun w : G.Walk u u₀ => w.getVert (q.takeUntil (pv i) hmem_q).length) hspec
        rw [Walk.getVert_append] at h1
        simpa using h1.symm
      exact getVert_inj_of_isPath hq_path (by omega) hk₀.1 (hget_end.trans hi_eq)
    omega
  let proj : V → Fin (d + 1) := fun u => (hexists_proj u).choose
  have hproj_spec : ∀ (u x : V), x ∈ (treePath hG u (pv (proj u))).1.support →
      x ∈ Pset → x = pv (proj u) := fun u => (hexists_proj u).choose_spec
  have hproj_unique : ∀ {u : V} {i : Fin (d + 1)},
      (∀ x ∈ (treePath hG u (pv i)).1.support, x ∈ Pset → x = pv i) → proj u = i := by
    intro u i hi
    have hpath_app : ((treePath hG u (pv (proj u))).1.append
        (treePath hG (pv (proj u)) (pv i)).1).IsPath := by
      refine isPath_append_of_inter_eq (treePath hG u (pv (proj u))).2
        (treePath hG (pv (proj u)) (pv i)).2 ?_
      intro x hx1 hx2
      have hxP : x ∈ Pset := by
        rcases le_total (proj u) i with hle | hle
        · obtain ⟨k, -, -, rfl⟩ := ((htreePath_pv (proj u) i hle).2 x).mp hx2
          exact Finset.mem_image_of_mem pv (Finset.mem_univ k)
        · rw [treePath_reverse hG (pv i) (pv (proj u)), Walk.support_reverse,
            List.mem_reverse] at hx2
          obtain ⟨k, -, -, rfl⟩ := ((htreePath_pv i (proj u) hle).2 x).mp hx2
          exact Finset.mem_image_of_mem pv (Finset.mem_univ k)
      exact hproj_spec u x hx1 hxP
    have happ_eq := treePath_eq_of_isPath hG _ hpath_app
    have hmem : pv (proj u) ∈ (treePath hG u (pv i)).1.support := by
      rw [← happ_eq, Walk.support_append, List.mem_append]
      exact Or.inl (Walk.end_mem_support _)
    exact hpv_inj (hi (pv (proj u)) hmem (Finset.mem_image_of_mem pv (Finset.mem_univ _)))
  have hproj_adj_pv : ∀ {u : V} {i : Fin (d + 1)}, u ∉ Pset → G.Adj u (pv i) → proj u = i := by
    intro u i hu hadj
    refine hproj_unique ?_
    have hpath : (Walk.cons hadj Walk.nil).IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simp [hadj.ne]⟩
    rw [← treePath_eq_of_isPath hG _ hpath]
    intro x hx hxP
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact absurd hxP hu
    · rfl
  -- Branch root for vertices off Pset
  let root : V → V := fun u =>
    if u ∈ Pset then u else (treePath hG (pv (proj u)) u).1.snd
  have hroot_mem_support : ∀ {u : V}, u ∉ Pset →
      root u ∈ (treePath hG (pv (proj u)) u).1.support := by
    intro u hu
    simp only [root, hu, ↓reduceIte]
    have hne : pv (proj u) ≠ u := fun h => hu (h ▸ Finset.mem_image_of_mem pv (Finset.mem_univ _))
    have hnnil : ¬(treePath hG (pv (proj u)) u).1.Nil := fun h => hne (Walk.Nil.eq h)
    exact List.mem_of_mem_tail (Walk.snd_mem_tail_support hnnil)
  have hroot_adj_pv : ∀ {u : V}, u ∉ Pset → G.Adj (pv (proj u)) (root u) := by
    intro u hu
    simp only [root, hu, ↓reduceIte]
    have hne : pv (proj u) ≠ u := fun h => hu (h ▸ Finset.mem_image_of_mem pv (Finset.mem_univ _))
    have hnnil : ¬(treePath hG (pv (proj u)) u).1.Nil := fun h => hne (Walk.Nil.eq h)
    exact Walk.adj_snd hnnil
  have hroot_not_Pset : ∀ {u : V}, u ∉ Pset → root u ∉ Pset := by
    intro u hu hrP
    have hmem : root u ∈ (treePath hG u (pv (proj u))).1.support := by
      rw [treePath_reverse hG (pv (proj u)) u, Walk.support_reverse, List.mem_reverse]
      exact hroot_mem_support hu
    have heq := hproj_spec u (root u) hmem hrP
    exact (hroot_adj_pv hu).ne heq.symm
  have hproj_root : ∀ {u : V}, u ∉ Pset → proj (root u) = proj u := fun hu =>
    hproj_adj_pv (hroot_not_Pset hu) (hroot_adj_pv hu).symm
  have hroot_of_adj_pv : ∀ {y : V} {i : Fin (d + 1)}, y ∉ Pset → G.Adj y (pv i) → root y = y := by
    intro y i hy hadj
    have hpi : proj y = i := hproj_adj_pv hy hadj
    have hadj' : G.Adj (pv (proj y)) y := hpi ▸ hadj.symm
    have hpath : (Walk.cons hadj' Walk.nil).IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨Walk.IsPath.nil, by simp [hadj'.ne]⟩
    simp only [root, hy, ↓reduceIte]
    rw [← treePath_eq_of_isPath hG _ hpath]
    rfl
  have htail_of_cons : ∀ {a b : V} (w : G.Walk a b), w.IsPath → ¬w.Nil →
      ∀ x ∈ (treePath hG w.snd b).1.support, x ∈ w.support ∧ x ≠ a := by
    intro a b w hw hnn
    cases w with
    | nil => exact absurd Walk.Nil.nil hnn
    | @cons _ m _ hadj w' =>
      have hw' := (Walk.cons_isPath_iff hadj w').mp hw
      have heq : w' = (treePath hG m b).1 := treePath_eq_of_isPath hG w' hw'.1
      have hsup : ∀ {c : V}, c = m → (treePath hG c b).1.support = w'.support := by
        rintro _ rfl
        exact congrArg Walk.support heq.symm
      intro x hx
      rw [hsup (by simp)] at hx
      exact ⟨List.mem_cons_of_mem _ hx, fun h => hw'.2 (h ▸ hx)⟩
  have hpath_to_root_disj : ∀ {u : V}, u ∉ Pset →
      ∀ x ∈ (treePath hG (root u) u).1.support, x ∉ Pset := by
    intro u hu x hx hxP
    have hne : pv (proj u) ≠ u := fun h => hu (h ▸ Finset.mem_image_of_mem pv (Finset.mem_univ _))
    have hnnil : ¬(treePath hG (pv (proj u)) u).1.Nil := fun h => hne (Walk.Nil.eq h)
    have hru : root u = (treePath hG (pv (proj u)) u).1.snd := by simp [root, hu]
    rw [hru] at hx
    obtain ⟨hx_mem, hx_ne⟩ := htail_of_cons (treePath hG (pv (proj u)) u).1 (treePath hG _ _).2 hnnil x hx
    have hx_rev : x ∈ (treePath hG u (pv (proj u))).1.support := by
      rw [treePath_reverse hG (pv (proj u)) u, Walk.support_reverse, List.mem_reverse]
      exact hx_mem
    exact hx_ne (hproj_spec u x hx_rev hxP)
  -- Uniqueness of (proj, root) for any path to a branch root avoiding Pset
  have hroot_unique : ∀ {u y : V}, y ∉ Pset → G.Adj (pv (proj y)) y →
      (∀ x ∈ (treePath hG y u).1.support, x ∉ Pset) → proj u = proj y ∧ root u = y := by
    intro u y _ hadj hdisj
    have hnot_mem : pv (proj y) ∉ (treePath hG y u).1.support := fun h =>
      hdisj _ h (Finset.mem_image_of_mem pv (Finset.mem_univ _))
    have hcons_path : (Walk.cons hadj (treePath hG y u).1).IsPath :=
      (treePath hG y u).2.cons hnot_mem
    have hu_not_P : u ∉ Pset := hdisj u (Walk.end_mem_support _)
    have hproj_eq : proj u = proj y := by
      refine hproj_unique ?_
      rw [treePath_reverse hG (pv (proj y)) u, ← treePath_eq_of_isPath hG _ hcons_path,
        Walk.support_reverse]
      intro x hx hxP
      rw [List.mem_reverse, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rfl
      · exact absurd hxP (hdisj x hx')
    refine ⟨hproj_eq, ?_⟩
    have hadj' : G.Adj (pv (proj u)) y := hproj_eq ▸ hadj
    have hnot_mem' : pv (proj u) ∉ (treePath hG y u).1.support := hproj_eq ▸ hnot_mem
    have hcons_path' : (Walk.cons hadj' (treePath hG y u).1).IsPath :=
      (treePath hG y u).2.cons hnot_mem'
    simp only [root, hu_not_P, ↓reduceIte]
    rw [← treePath_eq_of_isPath hG _ hcons_path']
    simp
  -- Adjacency off Pset preserves proj and root
  have hroot_eq_of_adj : ∀ {u₁ u₂ : V}, u₁ ∉ Pset → u₂ ∉ Pset → G.Adj u₁ u₂ →
      proj u₁ = proj u₂ ∧ root u₁ = root u₂ := by
    intro u₁ u₂ hu₁ hu₂ hadj
    let y := root u₂
    have hyP : y ∉ Pset := hroot_not_Pset hu₂
    have hy_adj : G.Adj (pv (proj y)) y := by
      rw [hproj_root hu₂]
      exact hroot_adj_pv hu₂
    have hdisj2 := hpath_to_root_disj hu₂
    have hdisj1 : ∀ x ∈ (treePath hG y u₁).1.support, x ∉ Pset := by
      intro x hx
      have hsub := treePath_subset_of_walk hG
        ((treePath hG y u₂).1.append (Walk.cons hadj.symm Walk.nil)) hx
      rw [Walk.support_append, List.mem_append] at hsub
      rcases hsub with hx2 | hx1
      · exact hdisj2 x hx2
      · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hx1
        exact hx1 ▸ hu₁
    have h1 := hroot_unique hyP hy_adj hdisj1
    rw [hproj_root hu₂] at h1
    exact h1
  -- Branch roots and branches
  let Y_at : Fin (d + 1) → Finset V := fun i => G.neighborFinset (pv i) \ Pset
  let B : V → Finset V := fun y => Finset.univ.filter (fun u => u ∉ Pset ∧ root u = y)
  have hY_mem_iff : ∀ {i : Fin (d + 1)} {y : V},
      y ∈ Y_at i ↔ y ∉ Pset ∧ G.Adj y (pv i) := by
    intro i y
    simp only [Y_at, Finset.mem_sdiff, mem_neighborFinset, and_comm, adj_comm]
  have hB_mem_iff : ∀ {y u : V}, u ∈ B y ↔ u ∉ Pset ∧ root u = y := by
    intro y u
    simp [B]
  have hmem_B_self : ∀ {i : Fin (d + 1)} {y : V}, y ∈ Y_at i → y ∈ B y := by
    intro i y hy
    obtain ⟨hyP, hadj⟩ := hY_mem_iff.mp hy
    exact hB_mem_iff.mpr ⟨hyP, hroot_of_adj_pv hyP hadj⟩
  have hneighbor_in_B : ∀ {y z x : V}, z ∈ B y → z ≠ y → G.Adj z x → x ∈ B y := by
    intro y z x hz hzy hadj
    obtain ⟨hzP, hzroot⟩ := hB_mem_iff.mp hz
    have hxP : x ∉ Pset := by
      intro hxP
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxP
      exact hzy ((hroot_of_adj_pv hzP hadj).symm.trans hzroot)
    exact hB_mem_iff.mpr ⟨hxP, ((hroot_eq_of_adj hzP hxP hadj).2.symm.trans hzroot)⟩
  have hdegP_eq_zero_of_ne_root : ∀ {y z : V}, z ∈ B y → z ≠ y → degP z = 0 := by
    intro y z hz hzy
    obtain ⟨hzP, hzroot⟩ := hB_mem_iff.mp hz
    rw [show degP z = (G.neighborFinset z ∩ Pset).card from rfl, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [Finset.mem_inter, mem_neighborFinset] at hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv.2
    exact hzy ((hroot_of_adj_pv hzP hv.1).symm.trans hzroot)
  -- Surplus functions σ and τ and exact double-counting identity
  let σ : V → ℕ := fun x => 2 - degP x
  let degD : Fin (d + 1) → ℕ := fun i => (G.neighborFinset (pv i) ∩ D).card
  let τ : Fin (d + 1) → ℕ := fun i => degD i - 1
  have hσ_add : ∀ x : V, degP x + σ x = 2 := fun x => Nat.add_sub_of_le (hdegP_le_two x)
  have hσ_off_ge_one : ∀ {x : V}, x ∉ Pset → 1 ≤ σ x := by
    intro x hx
    have := hdegP_off_le hx
    dsimp only [σ]
    omega
  have hσ_eq_two : ∀ {y z : V}, z ∈ B y → z ≠ y → σ z = 2 := by
    intro y z hz hzy
    simp only [σ, hdegP_eq_zero_of_ne_root hz hzy, Nat.sub_zero]
  have hdegD_pos : ∀ i : Fin (d + 1), 1 ≤ degD i := by
    intro i
    obtain ⟨w, hwD, hadj⟩ := hD (pv i)
    exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hadj, Finset.mem_coe.mp hwD⟩⟩
  have hτ_add : ∀ i : Fin (d + 1), τ i + 1 = degD i := fun i =>
    Nat.sub_add_cancel (hdegD_pos i)
  have hdouble_count : ∑ x ∈ D, degP x = ∑ i : Fin (d + 1), degD i := by
    have h1 : ∑ x ∈ D, degP x = ∑ x ∈ D, ∑ v ∈ Pset, if G.Adj x v then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show degP x = (G.neighborFinset x ∩ Pset).card from rfl, Finset.card_eq_sum_ones,
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v
      simp [mem_neighborFinset, and_comm]
    have h2 : ∑ i : Fin (d + 1), degD i = ∑ v ∈ Pset, ∑ x ∈ D, if G.Adj x v then 1 else 0 := by
      rw [Finset.sum_image (fun a _ b _ h => hpv_inj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show degD i = (G.neighborFinset (pv i) ∩ D).card from rfl, Finset.card_eq_sum_ones,
        ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp [mem_neighborFinset, adj_comm, and_comm]
    rw [h1, h2, Finset.sum_comm]
  have hsurplus_id : 2 * D.card = (d + 1) + (∑ i : Fin (d + 1), τ i) + ∑ x ∈ D, σ x := by
    have hL : ∑ x ∈ D, (degP x + σ x) = 2 * D.card := by
      simp [hσ_add, mul_comm]
    have hR : ∑ i : Fin (d + 1), (τ i + 1) = (∑ i : Fin (d + 1), τ i) + (d + 1) := by
      rw [Finset.sum_add_distrib]
      simp
    rw [Finset.sum_add_distrib, hdouble_count] at hL
    have hdegD_sum : ∑ i : Fin (d + 1), degD i = (∑ i : Fin (d + 1), τ i) + (d + 1) := by
      rw [← hR]
      exact Finset.sum_congr rfl fun i _ => (hτ_add i).symm
    omega
  -- Partition of D \ Pset into branches B y over i : Fin (d + 1) and y ∈ Y_at i
  have hsigma_branches :
      ∑ i : Fin (d + 1), ∑ y ∈ Y_at i, ∑ x ∈ D ∩ B y, σ x ≤ ∑ x ∈ D, σ x := by
    have hdisj_i : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1)))
        (fun i => (Y_at i).biUnion (fun y => D ∩ B y)) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_biUnion, Finset.mem_inter, hB_mem_iff] at hx₁ hx₂
      obtain ⟨y₁, hy₁, -, -, hrx₁⟩ := hx₁
      obtain ⟨y₂, hy₂, -, -, hrx₂⟩ := hx₂
      have hy_eq : y₁ = y₂ := hrx₁.symm.trans hrx₂
      subst hy_eq
      have h1 := hproj_adj_pv (hY_mem_iff.mp hy₁).1 (hY_mem_iff.mp hy₁).2
      have h2 := hproj_adj_pv (hY_mem_iff.mp hy₂).1 (hY_mem_iff.mp hy₂).2
      exact hne (h1.symm.trans h2)
    have hdisj_y : ∀ i : Fin (d + 1),
        Set.PairwiseDisjoint (Y_at i : Set V) (fun y => D ∩ B y) := by
      intro i y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_inter, hB_mem_iff] at hx₁ hx₂
      exact hne (hx₁.2.2.symm.trans hx₂.2.2)
    have hsub : (Finset.univ : Finset (Fin (d + 1))).biUnion
        (fun i => (Y_at i).biUnion (fun y => D ∩ B y)) ⊆ D := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter] at hx
      obtain ⟨-, -, -, hxD, -⟩ := hx
      exact hxD
    calc ∑ i : Fin (d + 1), ∑ y ∈ Y_at i, ∑ x ∈ D ∩ B y, σ x
        = ∑ i : Fin (d + 1), ∑ x ∈ (Y_at i).biUnion (fun y => D ∩ B y), σ x :=
          Finset.sum_congr rfl fun i _ => (Finset.sum_biUnion (hdisj_y i)).symm
      _ = ∑ x ∈ (Finset.univ : Finset (Fin (d + 1))).biUnion
            (fun i => (Y_at i).biUnion (fun y => D ∩ B y)), σ x :=
          (Finset.sum_biUnion hdisj_i).symm
      _ ≤ ∑ x ∈ D, σ x := Finset.sum_le_sum_of_subset hsub
  -- Components of G[S]
  let Comp := (G.induce S).ConnectedComponent
  have : Finite Comp :=
    Finite.of_surjective (G.induce S).connectedComponentMk
      (fun c => c.ind (fun v => ⟨v, rfl⟩))
  let : Fintype Comp := Fintype.ofFinite Comp
  have hcard_Comp : Nat.card Comp = (Finset.univ : Finset Comp).card := by
    rw [Nat.card_eq_fintype_card, Finset.card_univ]
  let VC : Comp → Set V := fun C =>
    {u : V | ∃ hu : u ∈ S, (G.induce S).connectedComponentMk ⟨u, hu⟩ = C}
  have hVC_sub_S : ∀ {C : Comp} {u : V}, u ∈ VC C → u ∈ S := fun h => h.1
  have hVC_disj : ∀ {C₁ C₂ : Comp} {u : V}, u ∈ VC C₁ → u ∈ VC C₂ → C₁ = C₂ := by
    intro C₁ C₂ u h1 h2
    exact h1.2.symm.trans h2.2
  have hVC_adj : ∀ {C : Comp} {u v : V}, u ∈ VC C → v ∈ S → G.Adj u v → v ∈ VC C := by
    rintro C u v ⟨hu, hC⟩ hv hadj
    refine ⟨hv, ?_⟩
    rw [← hC, ConnectedComponent.eq]
    exact Adj.reachable (by exact hadj.symm)
  have hVC_nonempty : ∀ C : Comp, ∃ u : V, u ∈ VC C := fun C =>
    C.ind (fun ⟨u, hu⟩ => ⟨u, hu, rfl⟩)
  -- Every component contains a degree-2 vertex and a vertex of D
  have hVC_has_deg2 : ∀ C : Comp, ∃ u ∈ VC C, G.degree u = 2 := by
    intro C
    obtain ⟨w, hw⟩ := hVC_nonempty C
    rcases hVC_sub_S hw with hw2 | ⟨u, hu2, hadj⟩
    · exact ⟨w, hw, hw2⟩
    · exact ⟨u, hVC_adj hw (Or.inl hu2) hadj, hu2⟩
  have hVC_has_D : ∀ C : Comp, ∃ x ∈ D, x ∈ VC C := by
    intro C
    obtain ⟨u, huC, hu2⟩ := hVC_has_deg2 C
    obtain ⟨x, hxD, hadj⟩ := hD u
    have hxS : x ∈ S := Or.inr ⟨u, hu2, hadj.symm⟩
    exact ⟨x, Finset.mem_coe.mp hxD, hVC_adj huC hxS hadj⟩
  -- Partition Comp into on-path and off-path components
  let isOnPath : Comp → Prop := fun C => ∃ i : Fin (d + 1), pv i ∈ VC C
  let CompOn : Finset Comp := Finset.univ.filter isOnPath
  let CompOff : Finset Comp := Finset.univ.filter (fun C => ¬isOnPath C)
  have hComp_split : (Finset.univ : Finset Comp).card = CompOff.card + CompOn.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not isOnPath).symm
  -- Off-path components sit inside a unique branch B y
  have hOff_disj_Pset : ∀ {C : Comp}, C ∈ CompOff → ∀ {u : V}, u ∈ VC C → u ∉ Pset := by
    intro C hC u hu huP
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huP
    exact (Finset.mem_filter.mp hC).2 ⟨i, hu⟩
  have hOff_same_root : ∀ {C : Comp}, C ∈ CompOff →
      ∀ {u₁ u₂ : V}, u₁ ∈ VC C → u₂ ∈ VC C → root u₁ = root u₂ := by
    intro C hC u₁ u₂ hu₁ hu₂
    obtain ⟨h1S, h1C⟩ := hu₁
    obtain ⟨h2S, h2C⟩ := hu₂
    have hreach : (G.induce S).Reachable ⟨u₁, h1S⟩ ⟨u₂, h2S⟩ :=
      ConnectedComponent.eq.mp (h1C.trans h2C.symm)
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ {a b : ↑S} (q : (G.induce S).Walk a b),
        (G.induce S).connectedComponentMk a = C → root a.1 = root b.1 := by
      intro a b q
      induction q with
      | nil => intro _; rfl
      | @cons a m b hadj q' ih =>
        intro haC
        have hmC : (G.induce S).connectedComponentMk m = C := by
          rw [← haC, ConnectedComponent.eq]
          exact Adj.reachable hadj.symm
        have haP : a.1 ∉ Pset := hOff_disj_Pset hC ⟨a.2, haC⟩
        have hmP : m.1 ∉ Pset := hOff_disj_Pset hC ⟨m.2, hmC⟩
        exact (hroot_eq_of_adj haP hmP hadj).2.trans (ih hmC)
    exact hwalk w h1C
  let compRoot : Comp → V := fun C => root (hVC_nonempty C).choose
  have hOff_sub_B : ∀ {C : Comp}, C ∈ CompOff → ∀ {u : V}, u ∈ VC C → u ∈ B (compRoot C) := by
    intro C hC u hu
    refine hB_mem_iff.mpr ⟨hOff_disj_Pset hC hu, ?_⟩
    exact hOff_same_root hC hu (hVC_nonempty C).choose_spec
  let Off : V → Finset Comp := fun y => CompOff.filter (fun C => compRoot C = y)
  have hOff_card_sum : CompOff.card = ∑ i : Fin (d + 1), ∑ y ∈ Y_at i, (Off y).card := by
    have hdisj_i : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1)))
        (fun i => (Y_at i).biUnion Off) := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro C h1 h2
      simp only [Finset.mem_biUnion, Off, Finset.mem_filter] at h1 h2
      obtain ⟨y₁, hy₁, -, hr1⟩ := h1
      obtain ⟨y₂, hy₂, -, hr2⟩ := h2
      have hy : y₁ = y₂ := hr1.symm.trans hr2
      subst hy
      have h1' := hproj_adj_pv (hY_mem_iff.mp hy₁).1 (hY_mem_iff.mp hy₁).2
      have h2' := hproj_adj_pv (hY_mem_iff.mp hy₂).1 (hY_mem_iff.mp hy₂).2
      exact hne (h1'.symm.trans h2')
    have hdisj_y : ∀ i : Fin (d + 1), Set.PairwiseDisjoint (Y_at i : Set V) Off := by
      intro i y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro C h1 h2
      simp only [Off, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hunion : (Finset.univ : Finset (Fin (d + 1))).biUnion (fun i => (Y_at i).biUnion Off) =
        CompOff := by
      ext C
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Off, Finset.mem_filter]
      constructor
      · rintro ⟨-, -, -, hC, -⟩
        exact hC
      · intro hC
        let u := (hVC_nonempty C).choose
        have huC : u ∈ VC C := (hVC_nonempty C).choose_spec
        have huP : u ∉ Pset := hOff_disj_Pset hC huC
        refine ⟨proj u, root u, ?_, hC, rfl⟩
        exact hY_mem_iff.mpr ⟨hroot_not_Pset huP, (hroot_adj_pv huP).symm⟩
    rw [← hunion, Finset.card_biUnion hdisj_i]
    exact Finset.sum_congr rfl fun i _ => Finset.card_biUnion (hdisj_y i)
  -- Pick one representative xC ∈ D ∩ VC C for each component C
  let xC : Comp → V := fun C => (hVC_has_D C).choose
  have hxC_D : ∀ C : Comp, xC C ∈ D := fun C => (hVC_has_D C).choose_spec.1
  have hxC_VC : ∀ C : Comp, xC C ∈ VC C := fun C => (hVC_has_D C).choose_spec.2
  have hxC_inj : Function.Injective xC := fun C₁ C₂ h =>
    hVC_disj (hxC_VC C₁) (h ▸ hxC_VC C₂)
  -- Branch nonnegativity: (Off y).card ≤ ∑ x ∈ D ∩ B y, σ x
  have hOff_le_sigma : ∀ (y : V), (Off y).card ≤ ∑ x ∈ D ∩ B y, σ x := by
    intro y
    have hsub : (Off y).image xC ⊆ D ∩ B y := by
      intro x hx
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hCoff, hrootC⟩ := Finset.mem_filter.mp hC
      exact Finset.mem_inter.mpr ⟨hxC_D C, hrootC ▸ hOff_sub_B hCoff (hxC_VC C)⟩
    calc (Off y).card
        = ∑ _C ∈ Off y, 1 := by simp
      _ ≤ ∑ C ∈ Off y, σ (xC C) := by
          refine Finset.sum_le_sum fun C hC => ?_
          exact hσ_off_ge_one (hOff_disj_Pset (Finset.mem_filter.mp hC).1 (hxC_VC C))
      _ = ∑ x ∈ (Off y).image xC, σ x :=
          (Finset.sum_image (fun a _ b _ h => hxC_inj h)).symm
      _ ≤ ∑ x ∈ D ∩ B y, σ x := Finset.sum_le_sum_of_subset hsub
  let E_br : V → ℕ := fun y => (∑ x ∈ D ∩ B y, σ x) - (Off y).card
  let E : Fin (d + 1) → ℕ := fun i => ∑ y ∈ Y_at i, E_br y
  have hE_br_add : ∀ y : V, (Off y).card + E_br y = ∑ x ∈ D ∩ B y, σ x := fun y =>
    Nat.add_sub_of_le (hOff_le_sigma y)
  have hcore_bound : (d + 1) + CompOff.card + ∑ i : Fin (d + 1), (E i + τ i) ≤ 2 * D.card := by
    have hsplit : CompOff.card + ∑ i : Fin (d + 1), E i =
        ∑ i : Fin (d + 1), ∑ y ∈ Y_at i, ∑ x ∈ D ∩ B y, σ x := by
      rw [hOff_card_sum]
      simp only [E, ← Finset.sum_add_distrib, hE_br_add]
    have hsum_comm : ∑ i : Fin (d + 1), (E i + τ i) =
        (∑ i : Fin (d + 1), E i) + ∑ i : Fin (d + 1), τ i := Finset.sum_add_distrib
    omega
  -- Universal Non-Leaf Branch Lemma: if B y has another vertex z ≠ y, then E_br y ≥ 1
  have hnonleaf_branch : ∀ {i : Fin (d + 1)} {y : V}, y ∈ Y_at i →
      (∃ z ∈ B y, z ≠ y) → 1 ≤ E_br y := by
    intro i y hy ⟨z₀, hz₀, hz₀_ne⟩
    suffices h : (Off y).card + 1 ≤ ∑ x ∈ D ∩ B y, σ x by
      dsimp only [E_br]; omega
    by_cases hOff_empty : Off y = ∅
    · rw [hOff_empty, Finset.card_empty, zero_add]
      obtain ⟨x, hxD, hadj⟩ := hD z₀
      have hxB : x ∈ B y := hneighbor_in_B hz₀ hz₀_ne hadj
      have hxP : x ∉ Pset := (hB_mem_iff.mp hxB).1
      calc 1 ≤ σ x := hσ_off_ge_one hxP
        _ = ∑ v ∈ ({x} : Finset V), σ v := by simp
        _ ≤ ∑ v ∈ D ∩ B y, σ v :=
            Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr
              (Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hxD, hxB⟩))
    · have hOff_pos : 1 ≤ (Off y).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hOff_empty)
      by_cases hy_in : ∃ C₀ ∈ Off y, y ∈ VC C₀
      · obtain ⟨C₀, hC₀, hyC₀⟩ := hy_in
        have hC₀_off : C₀ ∈ CompOff := (Finset.mem_filter.mp hC₀).1
        have hC₀_root : compRoot C₀ = y := (Finset.mem_filter.mp hC₀).2
        obtain ⟨hyP, hy_adj⟩ := hY_mem_iff.mp hy
        -- y cannot have degree 2, else pv i ∈ S would lie in VC C₀
        have hy_deg_ne2 : G.degree y ≠ 2 := by
          intro hdeg2
          have hpvS : pv i ∈ S := Or.inr ⟨y, hdeg2, hy_adj.symm⟩
          have hpvC₀ : pv i ∈ VC C₀ := hVC_adj hyC₀ hpvS hy_adj
          exact (Finset.mem_filter.mp hC₀_off).2 ⟨i, hpvC₀⟩
        -- So y has a degree-2 neighbor u ∈ VC C₀
        have hu_ex : ∃ u : V, G.degree u = 2 ∧ G.Adj y u := by
          rcases hVC_sub_S hyC₀ with hy2 | ⟨u, hu2, hadj⟩
          · exact absurd hy2 hy_deg_ne2
          · exact ⟨u, hu2, hadj⟩
        obtain ⟨u, hu2, hyu⟩ := hu_ex
        have huC₀ : u ∈ VC C₀ := hVC_adj hyC₀ (Or.inl hu2) hyu
        -- u has a second neighbor z ≠ y
        have hz_ex : ∃ z : V, G.Adj u z ∧ z ≠ y := by
          have hcard : ((G.neighborFinset u).erase y).card = 1 := by
            rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u y).mpr hyu.symm),
              card_neighborFinset_eq_degree, hu2]
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset u).erase y).card)
          rw [Finset.mem_erase, G.mem_neighborFinset] at hz
          exact ⟨z, hz.2, hz.1⟩
        obtain ⟨z, huz, hzy⟩ := hz_ex
        have hzS : z ∈ S := Or.inr ⟨u, hu2, huz.symm⟩
        have hzC₀ : z ∈ VC C₀ := hVC_adj huC₀ hzS huz
        have hzB : z ∈ B y := hC₀_root ▸ hOff_sub_B hC₀_off hzC₀
        have hnot_adj_zy : ¬G.Adj z y := fun hzy_adj =>
          not_adj_of_common_neighbor hG hyu huz hzy_adj.symm
        -- Pick x' ∈ D adjacent to z
        obtain ⟨x', hx'D, hzx'⟩ := hD z
        have hx'B : x' ∈ B y := hneighbor_in_B hzB hzy hzx'
        have hx'_ne_y : x' ≠ y := fun h => hnot_adj_zy (h ▸ hzx')
        have hx'_not_other : ∀ C ∈ Off y, C ≠ C₀ → x' ≠ xC C := by
          intro C hC hne heq
          have hx'C : x' ∈ VC C := heq ▸ hxC_VC C
          have hx'C₀ : x' ∈ VC C₀ := hVC_adj hzC₀ (hVC_sub_S hx'C) hzx'
          exact hne (hVC_disj hx'C hx'C₀)
        let others := (Off y).erase C₀
        let Tset : Finset V := insert x' (others.image xC)
        have hx'_not_img : x' ∉ others.image xC := by
          simp only [Finset.mem_image, others, Finset.mem_erase]
          rintro ⟨C, ⟨hne, hC⟩, hEq⟩
          exact hx'_not_other C hC hne hEq.symm
        have hT_sub : Tset ⊆ D ∩ B y := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hx'D, hx'B⟩
          · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
            have hC' := (Finset.mem_erase.mp hC).2
            obtain ⟨hCoff, hrootC⟩ := Finset.mem_filter.mp hC'
            exact Finset.mem_inter.mpr ⟨hxC_D C, hrootC ▸ hOff_sub_B hCoff (hxC_VC C)⟩
        have hT_sigma : ∀ x ∈ Tset, σ x = 2 := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hσ_eq_two hx'B hx'_ne_y
          · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨hne, hC'⟩ := Finset.mem_erase.mp hC
            obtain ⟨hCoff, hrootC⟩ := Finset.mem_filter.mp hC'
            have hxCB : xC C ∈ B y := hrootC ▸ hOff_sub_B hCoff (hxC_VC C)
            have hxC_ne_y : xC C ≠ y := fun h => hne (hVC_disj (h ▸ hxC_VC C) hyC₀)
            exact hσ_eq_two hxCB hxC_ne_y
        have hT_card : Tset.card = (Off y).card := by
          rw [Finset.card_insert_of_notMem hx'_not_img,
            Finset.card_image_of_injective _ hxC_inj, Finset.card_erase_of_mem hC₀]
          omega
        calc (Off y).card + 1
            ≤ 2 * (Off y).card := by omega
          _ = 2 * Tset.card := by rw [hT_card]
          _ = ∑ _x ∈ Tset, 2 := by simp [mul_comm]
          _ = ∑ x ∈ Tset, σ x := Finset.sum_congr rfl fun x hx => (hT_sigma x hx).symm
          _ ≤ ∑ x ∈ D ∩ B y, σ x := Finset.sum_le_sum_of_subset hT_sub
      · push Not at hy_in
        have hsub : (Off y).image xC ⊆ D ∩ B y := by
          intro x hx
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hCoff, hrootC⟩ := Finset.mem_filter.mp hC
          exact Finset.mem_inter.mpr ⟨hxC_D C, hrootC ▸ hOff_sub_B hCoff (hxC_VC C)⟩
        calc (Off y).card + 1
            ≤ 2 * (Off y).card := by omega
          _ = ∑ _C ∈ Off y, 2 := by simp [mul_comm]
          _ = ∑ C ∈ Off y, σ (xC C) := by
              refine Finset.sum_congr rfl fun C hC => ?_
              obtain ⟨hCoff, hrootC⟩ := Finset.mem_filter.mp hC
              have hxCB : xC C ∈ B y := hrootC ▸ hOff_sub_B hCoff (hxC_VC C)
              have hxC_ne_y : xC C ≠ y := fun h => hy_in C hC (h ▸ hxC_VC C)
              exact (hσ_eq_two hxCB hxC_ne_y).symm
          _ = ∑ x ∈ (Off y).image xC, σ x :=
              (Finset.sum_image (fun a _ b _ h => hxC_inj h)).symm
          _ ≤ ∑ x ∈ D ∩ B y, σ x := Finset.sum_le_sum_of_subset hsub
  -- Leaf-only implication: if pv i has an off-path branch and E i = 0, then pv i ∈ D
  have hpv_mem_D_of_E_zero : ∀ {i : Fin (d + 1)}, (Y_at i).Nonempty → E i = 0 → pv i ∈ D := by
    intro i ⟨y, hy⟩ hEi
    have hEbr : E_br y = 0 :=
      Nat.eq_zero_of_le_zero (hEi ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy)
    have hleaf : ∀ z ∈ B y, z = y := by
      intro z hz
      by_contra hne
      have := hnonleaf_branch hy ⟨z, hz, hne⟩
      omega
    obtain ⟨hyP, hy_adj⟩ := hY_mem_iff.mp hy
    obtain ⟨x, hxD, hyx⟩ := hD y
    by_cases hxP : x ∈ Pset
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxP
      have hji : j = i := hoff_unique_pv hyP hyx hy_adj
      exact hji ▸ Finset.mem_coe.mp hxD
    · exfalso
      have hxB : x ∈ B y := by
        refine hB_mem_iff.mpr ⟨hxP, ?_⟩
        exact ((hroot_eq_of_adj hyP hxP hyx).2.symm.trans (hroot_of_adj_pv hyP hy_adj))
      exact hyx.ne.symm (hleaf x hxB)
  -- Case split on r = CompOn.card
  set r := CompOn.card with hr_def
  by_cases hr : r ≤ 1
  · rw [hcard_Comp, hComp_split]
    have hle := hcore_bound
    omega
  -- Main case: r ≥ 2 on-path components
  push Not at hr
  -- Interval [lo C, hi C] for each C ∈ CompOn
  let idxSet : Comp → Finset (Fin (d + 1)) := fun C =>
    Finset.univ.filter (fun i => pv i ∈ VC C)
  have hidxSet_ne : ∀ {C : Comp}, C ∈ CompOn → (idxSet C).Nonempty := by
    intro C hC
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hC).2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let lo : Comp → Fin (d + 1) := fun C =>
    if h : C ∈ CompOn then (idxSet C).min' (hidxSet_ne h) else ⟨0, by omega⟩
  let hi : Comp → Fin (d + 1) := fun C =>
    if h : C ∈ CompOn then (idxSet C).max' (hidxSet_ne h) else ⟨0, by omega⟩
  have hlo_mem : ∀ {C : Comp} (hC : C ∈ CompOn), pv (lo C) ∈ VC C := by
    intro C hC
    simp only [lo, hC, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem (idxSet C) (hidxSet_ne hC))).2
  have hhi_mem : ∀ {C : Comp} (hC : C ∈ CompOn), pv (hi C) ∈ VC C := by
    intro C hC
    simp only [hi, hC, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem (idxSet C) (hidxSet_ne hC))).2
  have hlo_le_hi : ∀ {C : Comp}, C ∈ CompOn → lo C ≤ hi C := by
    intro C hC
    simp only [lo, hi, hC, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.max'_mem (idxSet C) (hidxSet_ne hC))
  -- Contiguity: pv i ∈ VC C ↔ lo C ≤ i ≤ hi C
  have hmem_VC_iff_interval : ∀ {C : Comp}, C ∈ CompOn →
      ∀ i : Fin (d + 1), pv i ∈ VC C ↔ lo C ≤ i ∧ i ≤ hi C := by
    intro C hC i
    constructor
    · intro hmem
      have hi_idx : i ∈ idxSet C := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩
      simp only [lo, hi, hC, ↓reduceDIte]
      exact ⟨Finset.min'_le _ _ hi_idx, Finset.le_max' _ _ hi_idx⟩
    · rintro ⟨hli, hiu⟩
      have hloC := hlo_mem hC
      have hhiC := hhi_mem hC
      have hreach : (G.induce S).Reachable ⟨pv (lo C), hloC.1⟩ ⟨pv (hi C), hhiC.1⟩ :=
        ConnectedComponent.eq.mp (hloC.2.trans hhiC.2.symm)
      have hallS : ∀ x ∈ (treePath hG (pv (lo C)) (pv (hi C))).1.support, x ∈ S :=
        mem_support_of_induced_reachable hG hloC.1 hhiC.1 hreach
      have hsub_allS : ∀ k : Fin (d + 1), lo C ≤ k → k ≤ hi C → pv k ∈ S := fun k h1 h2 =>
        hallS (pv k) (((htreePath_pv (lo C) (hi C) (hlo_le_hi hC)).2 (pv k)).mpr
          ⟨k, h1, h2, rfl⟩)
      -- Walk along P from lo C to i inside S
      have hhi_lt : (hi C).1 < d + 1 := (hi C).2
      have hwalkS : ∀ (t : ℕ) (ht : (lo C).1 + t ≤ (hi C).1),
          pv ⟨(lo C).1 + t, by omega⟩ ∈ VC C := by
        intro t
        induction t with
        | zero =>
          intro _
          have : (⟨(lo C).1 + 0, by omega⟩ : Fin (d + 1)) = lo C := Fin.ext (by simp)
          rw [this]
          exact hloC
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          have hnextS : pv ⟨(lo C).1 + (t + 1), by omega⟩ ∈ S :=
            hsub_allS ⟨(lo C).1 + (t + 1), by omega⟩
              (show (lo C).1 ≤ (lo C).1 + (t + 1) by omega)
              (show (lo C).1 + (t + 1) ≤ (hi C).1 by omega)
          have hadj : G.Adj (pv ⟨(lo C).1 + t, by omega⟩)
              (pv ⟨(lo C).1 + (t + 1), by omega⟩) :=
            hpv_adj_succ ⟨(lo C).1 + t, by omega⟩ (by dsimp; omega)
          exact hVC_adj hprev hnextS hadj
      have h1 : (lo C).1 ≤ i.1 := hli
      have h2 : i.1 ≤ (hi C).1 := hiu
      have hi_eq : (⟨(lo C).1 + (i.1 - (lo C).1), by omega⟩ : Fin (d + 1)) = i :=
        Fin.ext (by dsimp; omega)
      rw [← hi_eq]
      exact hwalkS (i.1 - (lo C).1) (by omega)
  -- Distinct on-path components have strictly separated intervals (gap ≥ 1 vertex)
  have hlo_inj : Set.InjOn lo (CompOn : Set Comp) := by
    intro C₁ hC₁ C₂ hC₂ heq
    exact hVC_disj (hlo_mem hC₁) (heq ▸ hlo_mem hC₂)
  have hinterval_gap : ∀ {C₁ C₂ : Comp}, C₁ ∈ CompOn → C₂ ∈ CompOn →
      lo C₁ < lo C₂ → (hi C₁).1 + 2 ≤ (lo C₂).1 := by
    intro C₁ C₂ hC₁ hC₂ hlt
    have hne : C₁ ≠ C₂ := fun h => lt_irrefl _ (h ▸ hlt)
    have hhi_lt : hi C₁ < lo C₂ := by
      by_contra hnot
      push Not at hnot
      have hmem1 : pv (lo C₂) ∈ VC C₁ :=
        (hmem_VC_iff_interval hC₁ (lo C₂)).mpr ⟨le_of_lt hlt, hnot⟩
      exact hne (hVC_disj hmem1 (hlo_mem hC₂))
    by_contra hnot2
    have heq1 : (hi C₁).1 + 1 = (lo C₂).1 := by
      have : (hi C₁).1 < (lo C₂).1 := hhi_lt
      omega
    have hadj : G.Adj (pv (hi C₁)) (pv (lo C₂)) :=
      (hadj_pv_iff (hi C₁) (lo C₂)).mpr (Or.inl heq1)
    have hmem1 : pv (lo C₂) ∈ VC C₁ := hVC_adj (hhi_mem hC₁) (hlo_mem hC₂).1 hadj
    exact hne (hVC_disj hmem1 (hlo_mem hC₂))
  -- Sort CompOn in increasing order of lo via Finset.orderEmbOfFin
  let Lset : Finset (Fin (d + 1)) := CompOn.image lo
  have hLcard : Lset.card = r := Finset.card_image_of_injOn hlo_inj
  let e : Fin r ↪o Fin (d + 1) := Lset.orderEmbOfFin hLcard
  have hex_comp : ∀ k : Fin r, ∃ C ∈ CompOn, lo C = e k := by
    intro k
    have hk : e k ∈ Lset := Finset.orderEmbOfFin_mem Lset hLcard k
    exact Finset.mem_image.mp hk
  let comp : Fin r → Comp := fun k => (hex_comp k).choose
  have hcomp_on : ∀ k : Fin r, comp k ∈ CompOn := fun k => (hex_comp k).choose_spec.1
  have hcomp_lo : ∀ k : Fin r, lo (comp k) = e k := fun k => (hex_comp k).choose_spec.2
  let l : Fin r → Fin (d + 1) := fun k => lo (comp k)
  let u : Fin r → Fin (d + 1) := fun k => hi (comp k)
  have hcomp_inj : Function.Injective comp := by
    intro k₁ k₂ h
    apply e.injective
    rw [← hcomp_lo k₁, ← hcomp_lo k₂, h]
  have hcomp_surj : ∀ C ∈ CompOn, ∃ k : Fin r, comp k = C := by
    intro C hC
    have hmem : lo C ∈ Lset := Finset.mem_image_of_mem lo hC
    have hrange : lo C ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    obtain ⟨k, hk⟩ := hrange
    exact ⟨k, hlo_inj (hcomp_on k) hC ((hcomp_lo k).trans hk)⟩
  have hl_le_u : ∀ k : Fin r, l k ≤ u k := fun k => hlo_le_hi (hcomp_on k)
  have hl_strictMono : StrictMono l := fun a b hab => by
    change lo (comp a) < lo (comp b)
    rw [hcomp_lo a, hcomp_lo b]
    exact e.strictMono hab
  have hgap_step : ∀ {k₁ k₂ : Fin r}, k₁ < k₂ → (u k₁).1 + 2 ≤ (l k₂).1 := fun hlt =>
    hinterval_gap (hcomp_on _) (hcomp_on _) (hl_strictMono hlt)
  have hu_strictMono : StrictMono u := fun a b hab => by
    have h1 := hgap_step hab
    have h2 : (l b).1 ≤ (u b).1 := hl_le_u b
    exact show (u a).1 < (u b).1 by omega
  -- Boundary strictness: 0 < (u k).1 and (l k).1 < d for all k : Fin r
  have hzero_lt_u : ∀ k : Fin r, 0 < (u k).1 := by
    intro k
    by_contra h0
    have hu0 : u k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have h0C : pv ⟨0, by omega⟩ ∈ VC (comp k) := hu0 ▸ hhi_mem (hcomp_on k)
    rcases hVC_sub_S h0C with hdeg2 | ⟨w, hw2, hadj⟩
    · change G.degree (pv ⟨0, by omega⟩) = 2 at hdeg2
      rw [hdeg_zero] at hdeg2; omega
    · have hw1 : w = pv ⟨1, by omega⟩ := hpv_zero_neighbors w hadj
      subst hw1
      have h1C : pv ⟨1, by omega⟩ ∈ VC (comp k) := hVC_adj h0C (Or.inl hw2) hadj
      have h1le : (⟨1, by omega⟩ : Fin (d + 1)) ≤ u k :=
        ((hmem_VC_iff_interval (hcomp_on k) ⟨1, by omega⟩).mp h1C).2
      have : 1 ≤ (u k).1 := h1le
      omega
  have hl_lt_d : ∀ k : Fin r, (l k).1 < d := by
    intro k
    by_contra hd_not
    have hld_lt : (l k).1 < d + 1 := (l k).2
    have hld : l k = ⟨d, by omega⟩ := Fin.ext (by dsimp; omega)
    have hdC : pv ⟨d, by omega⟩ ∈ VC (comp k) := hld ▸ hlo_mem (hcomp_on k)
    rcases hVC_sub_S hdC with hdeg2 | ⟨w, hw2, hadj⟩
    · change G.degree (pv ⟨d, by omega⟩) = 2 at hdeg2
      rw [hdeg_last] at hdeg2; omega
    · have hwd : w = pv ⟨d - 1, by omega⟩ := hpv_last_neighbors w hadj
      subst hwd
      have hd1C : pv ⟨d - 1, by omega⟩ ∈ VC (comp k) := hVC_adj hdC (Or.inl hw2) hadj
      have hle : l k ≤ ⟨d - 1, by omega⟩ :=
        ((hmem_VC_iff_interval (hcomp_on k) ⟨d - 1, by omega⟩).mp hd1C).1
      have : (l k).1 ≤ d - 1 := hle
      omega
  -- Gap indexing helpers
  let j0 : Fin (r - 1) → Fin r := fun j => ⟨j.1, by omega⟩
  let j1 : Fin (r - 1) → Fin r := fun j => ⟨j.1 + 1, by omega⟩
  -- Gap vertices lie outside S
  have hgap_not_S : ∀ (j : Fin (r - 1)) (m : Fin (d + 1)),
      (u (j0 j)).1 < m.1 → m.1 < (l (j1 j)).1 → pv m ∉ S := by
    intro j m hlt1 hlt2 hmS
    let C := (G.induce S).connectedComponentMk ⟨pv m, hmS⟩
    have hmC : pv m ∈ VC C := ⟨hmS, rfl⟩
    have hCon : C ∈ CompOn := Finset.mem_filter.mpr ⟨Finset.mem_univ C, ⟨m, hmC⟩⟩
    obtain ⟨k, hk_eq⟩ := hcomp_surj C hCon
    rw [← hk_eq] at hmC hCon
    have ⟨hlm, hmu⟩ := (hmem_VC_iff_interval hCon m).mp hmC
    have hlm' : (l k).1 ≤ m.1 := hlm
    have hmu' : m.1 ≤ (u k).1 := hmu
    by_cases hk : k.1 ≤ j.1
    · have huk : (u k).1 ≤ (u (j0 j)).1 := by
        rcases eq_or_lt_of_le hk with heq | hlt
        · exact le_of_eq (congrArg (fun x => (u x).1) (Fin.ext heq))
        · exact le_of_lt (hu_strictMono (show k < j0 j from hlt))
      omega
    · have hlk : (l (j1 j)).1 ≤ (l k).1 := by
        have hle : j.1 + 1 ≤ k.1 := by omega
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact le_of_eq (congrArg (fun x => (l x).1) (Fin.ext heq))
        · exact le_of_lt (hl_strictMono (show j1 j < k from hlt))
      omega
  -- Every vertex in [u (j0 j), l (j1 j)] has an off-path branch (Y_at m is nonempty)
  have hY_nonempty_of_gap_window : ∀ (j : Fin (r - 1)) (m : Fin (d + 1)),
      (u (j0 j)).1 ≤ m.1 → m.1 ≤ (l (j1 j)).1 → (Y_at m).Nonempty := by
    intro j m hm1 hm2
    have hgap : (u (j0 j)).1 + 2 ≤ (l (j1 j)).1 :=
      hgap_step (k₁ := j0 j) (k₂ := j1 j) (show (j0 j).1 < (j1 j).1 by dsimp [j0, j1]; omega)
    have hm_pos : 0 < m.1 := lt_of_lt_of_le (hzero_lt_u (j0 j)) hm1
    have hm_ltd : m.1 < d := lt_of_le_of_lt hm2 (hl_lt_d (j1 j))
    have hdegP2 : (G.neighborFinset (pv m) ∩ Pset).card = 2 := hdegP_internal m hm_pos hm_ltd
    have hdeg_ne2 : G.degree (pv m) ≠ 2 := by
      intro hdeg2
      by_cases hmeq1 : m.1 = (u (j0 j)).1
      · have hnext : pv ⟨m.1 + 1, by omega⟩ ∉ S :=
          hgap_not_S j ⟨m.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        exact hnext (Or.inr ⟨pv m, hdeg2, (hpv_adj_succ m hm_ltd).symm⟩)
      · by_cases hmeq2 : m.1 = (l (j1 j)).1
        · have hprev : pv ⟨m.1 - 1, by omega⟩ ∉ S :=
            hgap_not_S j ⟨m.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hadj : G.Adj (pv ⟨m.1 - 1, by omega⟩) (pv m) :=
            (hadj_pv_iff ⟨m.1 - 1, by omega⟩ m).mpr (Or.inl (by dsimp; omega))
          exact hprev (Or.inr ⟨pv m, hdeg2, hadj⟩)
        · exact hgap_not_S j m (by omega) (by omega) (Or.inl hdeg2)
    have hcard_pos : 0 < (Y_at m).card := by
      have hsdiff : (G.neighborFinset (pv m) \ Pset).card +
          (G.neighborFinset (pv m) ∩ Pset).card = (G.neighborFinset (pv m)).card :=
        Finset.card_sdiff_add_card_inter _ _
      rw [card_neighborFinset_eq_degree] at hsdiff
      change 0 < (G.neighborFinset (pv m) \ Pset).card
      omega
    exact Finset.card_pos.mp hcard_pos
  -- Single-Vertex Interval Dichotomy
  let isSing : Fin r → Prop := fun k => 0 < k.1 ∧ k.1 + 1 < r ∧ l k = u k
  have hsing_dichotomy : ∀ (k : Fin r), isSing k → 2 ≤ E (l k) ∨ (1 ≤ E (l k) ∧ pv (l k) ∈ D) := by
    intro k ⟨hk_pos, hk_lt, hlu⟩
    set m := l k with hm_def
    have hm_pos : 0 < m.1 := by
      have := hzero_lt_u k; rw [← hlu] at this; exact this
    have hm_ltd : m.1 < d := hl_lt_d k
    let jl : Fin (r - 1) := ⟨k.1 - 1, by omega⟩
    let jr : Fin (r - 1) := ⟨k.1, by omega⟩
    have hjl1 : j1 jl = k := Fin.ext (by dsimp [j1, jl]; omega)
    have hjr0 : j0 jr = k := Fin.ext (by dsimp [j0, jr])
    have hgap_left : (u (j0 jl)).1 + 2 ≤ m.1 := by
      have := hgap_step (k₁ := j0 jl) (k₂ := j1 jl) (show (j0 jl).1 < (j1 jl).1 by dsimp [j0, j1]; omega)
      rwa [hjl1] at this
    have hgap_right : m.1 + 2 ≤ (l (j1 jr)).1 := by
      have := hgap_step (k₁ := j0 jr) (k₂ := j1 jr) (show (j0 jr).1 < (j1 jr).1 by dsimp [j0, j1]; omega)
      rwa [hjr0, ← hlu] at this
    have hleft_notS : pv ⟨m.1 - 1, by omega⟩ ∉ S :=
      hgap_not_S jl ⟨m.1 - 1, by omega⟩ (by dsimp; omega) (by rw [hjl1]; dsimp; omega)
    have hright_notS : pv ⟨m.1 + 1, by omega⟩ ∉ S :=
      hgap_not_S jr ⟨m.1 + 1, by omega⟩ (by rw [hjr0, ← hlu]; dsimp; omega) (by dsimp; omega)
    have hmC : pv m ∈ VC (comp k) := hlo_mem (hcomp_on k)
    have hm_deg_ne2 : G.degree (pv m) ≠ 2 := fun h2 =>
      hright_notS (Or.inr ⟨pv m, h2, (hpv_adj_succ m hm_ltd).symm⟩)
    -- pv m has a degree-2 neighbor y ∉ Pset
    have hy_ex : ∃ y : V, G.degree y = 2 ∧ G.Adj (pv m) y := by
      rcases hVC_sub_S hmC with h2 | ⟨y, hy2, hadj⟩
      · exact absurd h2 hm_deg_ne2
      · exact ⟨y, hy2, hadj⟩
    obtain ⟨y, hy2, hmy⟩ := hy_ex
    have hyP : y ∉ Pset := by
      intro hyP
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hyP
      rcases (hadj_pv_iff m j).mp hmy with h | h
      · have : j = ⟨m.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this] at hy2
        exact hright_notS (Or.inl hy2)
      · have : j = ⟨m.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this] at hy2
        exact hleft_notS (Or.inl hy2)
    have hy_Y : y ∈ Y_at m := hY_mem_iff.mpr ⟨hyP, hmy.symm⟩
    have hyB : y ∈ B y := hmem_B_self hy_Y
    have hyC : y ∈ VC (comp k) := hVC_adj hmC (Or.inl hy2) hmy
    -- y has a unique second neighbor z ≠ pv m, and z ∈ B y \ {y}, z ∈ VC (comp k)
    have hz_ex : ∃ z : V, G.Adj y z ∧ z ≠ pv m := by
      have hcard : ((G.neighborFinset y).erase (pv m)).card = 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y (pv m)).mpr hmy.symm),
          card_neighborFinset_eq_degree, hy2]
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset y).erase (pv m)).card)
      rw [Finset.mem_erase, G.mem_neighborFinset] at hz
      exact ⟨z, hz.2, hz.1⟩
    obtain ⟨z, hyz, hz_ne_m⟩ := hz_ex
    have hy_neighbors : ∀ w : V, G.Adj y w → w = pv m ∨ w = z := by
      intro w hwy
      have hpair : ({pv m, z} : Finset V) = G.neighborFinset y := by
        apply Finset.eq_of_subset_of_card_le
        · intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact (G.mem_neighborFinset y _).mpr hmy.symm
          · exact (G.mem_neighborFinset y _).mpr hyz
        · rw [card_neighborFinset_eq_degree, hy2, Finset.card_pair hz_ne_m.symm]
      have hw : w ∈ ({pv m, z} : Finset V) := hpair.symm ▸ (G.mem_neighborFinset y w).mpr hwy
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
    have hzP : z ∉ Pset := by
      intro hzP
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hzP
      exact hz_ne_m (congrArg pv (hoff_unique_pv hyP hyz hmy.symm))
    have hzB : z ∈ B y :=
      hB_mem_iff.mpr ⟨hzP, (hroot_eq_of_adj hyP hzP hyz).2.symm.trans (hroot_of_adj_pv hyP hmy.symm)⟩
    have hz_ne_y : z ≠ y := hyz.ne.symm
    have hzC : z ∈ VC (comp k) := hVC_adj hyC (Or.inr ⟨y, hy2, hyz.symm⟩) hyz
    -- Every C ∈ Off y is disjoint from comp k, hence xC C ≠ y, xC C ≠ z, σ (xC C) = 2
    have hOff_ne_k : ∀ C ∈ Off y, C ≠ comp k := by
      intro C hC heq
      have hCoff := (Finset.mem_filter.mp hC).1
      exact (Finset.mem_filter.mp hCoff).2 (Finset.mem_filter.mp (heq ▸ hcomp_on k)).2
    have hOff_img_sub : (Off y).image xC ⊆ D ∩ B y := by
      intro x hx
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hCoff, hrootC⟩ := Finset.mem_filter.mp hC
      exact Finset.mem_inter.mpr ⟨hxC_D C, hrootC ▸ hOff_sub_B hCoff (hxC_VC C)⟩
    have hOff_img_sigma : ∀ x ∈ (Off y).image xC, σ x = 2 := by
      intro x hx
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hCoff, hrootC⟩ := Finset.mem_filter.mp hC
      have hxCB : xC C ∈ B y := hrootC ▸ hOff_sub_B hCoff (hxC_VC C)
      have hxC_ne_y : xC C ≠ y := fun h => hOff_ne_k C hC (hVC_disj (h ▸ hxC_VC C) hyC)
      exact hσ_eq_two hxCB hxC_ne_y
    have hOff_img_sum : ∑ x ∈ (Off y).image xC, σ x = 2 * (Off y).card := by
      rw [Finset.sum_congr rfl hOff_img_sigma, Finset.sum_const,
        Finset.card_image_of_injective _ hxC_inj, smul_eq_mul, mul_comm]
    have hy_not_img : y ∉ (Off y).image xC := by
      simp only [Finset.mem_image]
      rintro ⟨C, hC, hEq⟩
      exact hOff_ne_k C hC (hVC_disj (hEq ▸ hxC_VC C) hyC)
    have hz_not_img : z ∉ (Off y).image xC := by
      simp only [Finset.mem_image]
      rintro ⟨C, hC, hEq⟩
      exact hOff_ne_k C hC (hVC_disj (hEq ▸ hxC_VC C) hzC)
    have hEbr_le_Em : E_br y ≤ E m :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy_Y
    by_cases hyD : y ∈ D
    · by_cases hzD : z ∈ D
      · -- Subcase: y ∈ D and z ∈ D ⇒ E_br y ≥ 3 ≥ 2
        left
        let Tset := insert y (insert z ((Off y).image xC))
        have hT_sub : Tset ⊆ D ∩ B y := by
          intro x hx
          simp only [Tset, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · exact Finset.mem_inter.mpr ⟨hyD, hyB⟩
          · exact Finset.mem_inter.mpr ⟨hzD, hzB⟩
          · exact hOff_img_sub hx
        have hsum_T : ∑ x ∈ Tset, σ x = σ y + σ z + 2 * (Off y).card := by
          have hy_not : y ∉ insert z ((Off y).image xC) := by
            simp [hz_ne_y.symm, hy_not_img]
          rw [Finset.sum_insert hy_not, Finset.sum_insert hz_not_img, hOff_img_sum]
          ring
        have hle := Finset.sum_le_sum_of_subset (f := σ) hT_sub
        have hσy : 1 ≤ σ y := hσ_off_ge_one hyP
        have hσz : σ z = 2 := hσ_eq_two hzB hz_ne_y
        have : 2 ≤ E_br y := by dsimp only [E_br]; omega
        omega
      · -- Subcase: y ∈ D and z ∉ D ⇒ E_br y ≥ 1 and pv m ∈ D
        right
        refine ⟨?_, ?_⟩
        · let Tset := insert y ((Off y).image xC)
          have hT_sub : Tset ⊆ D ∩ B y := by
            intro x hx
            rw [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact Finset.mem_inter.mpr ⟨hyD, hyB⟩
            · exact hOff_img_sub hx
          have hsum_T : ∑ x ∈ Tset, σ x = σ y + 2 * (Off y).card := by
            rw [Finset.sum_insert hy_not_img, hOff_img_sum]
          have hle := Finset.sum_le_sum_of_subset (f := σ) hT_sub
          have hσy : 1 ≤ σ y := hσ_off_ge_one hyP
          have : 1 ≤ E_br y := by dsimp only [E_br]; omega
          omega
        · obtain ⟨w, hwD, hwy⟩ := hD y
          rcases hy_neighbors w hwy with rfl | rfl
          · exact Finset.mem_coe.mp hwD
          · exact absurd (Finset.mem_coe.mp hwD) hzD
    · -- Subcase: y ∉ D ⇒ z's D-neighbor x' gives σ x' = 2 outside (Off y).image xC ⇒ E_br y ≥ 2
      left
      obtain ⟨x', hx'D, hzx'⟩ := hD z
      have hx'B : x' ∈ B y := hneighbor_in_B hzB hz_ne_y hzx'
      have hx'_ne_y : x' ≠ y := fun h => hyD (h ▸ Finset.mem_coe.mp hx'D)
      have hx'_not_img : x' ∉ (Off y).image xC := by
        simp only [Finset.mem_image]
        rintro ⟨C, hC, hEq⟩
        have hx'C : x' ∈ VC C := hEq ▸ hxC_VC C
        have hx'Ck : x' ∈ VC (comp k) := hVC_adj hzC (hVC_sub_S hx'C) hzx'
        exact hOff_ne_k C hC (hVC_disj hx'C hx'Ck)
      let Tset := insert x' ((Off y).image xC)
      have hT_sub : Tset ⊆ D ∩ B y := by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hx'D, hx'B⟩
        · exact hOff_img_sub hx
      have hsum_T : ∑ x ∈ Tset, σ x = σ x' + 2 * (Off y).card := by
        rw [Finset.sum_insert hx'_not_img, hOff_img_sum]
      have hle := Finset.sum_le_sum_of_subset (f := σ) hT_sub
      have hσx' : σ x' = 2 := hσ_eq_two hx'B hx'_ne_y
      have : 2 ≤ E_br y := by dsimp only [E_br]; omega
      omega
  -- Zero-overlap gap allocation over j : Fin (r - 1)
  let a : Fin (r - 1) → ℕ := fun j => if isSing (j0 j) then 1 else E (u (j0 j))
  let b : Fin (r - 1) → ℕ := fun j => if isSing (j1 j) then E (l (j1 j)) - 1 else E (l (j1 j))
  let Gset : Fin (r - 1) → Finset (Fin (d + 1)) := fun j =>
    Finset.univ.filter (fun m => (u (j0 j)).1 < m.1 ∧ m.1 < (l (j1 j)).1)
  -- Per-gap lower bound: a j + b j + ∑ m ∈ Gset j, (E m + τ m) ≥ 1
  have hgap_pos : ∀ j : Fin (r - 1),
      1 ≤ a j + b j + ∑ m ∈ Gset j, (E m + τ m) := by
    intro j
    by_contra h0
    have ha0 : a j = 0 := by omega
    have hb0 : b j = 0 := by omega
    have hg0 : ∑ m ∈ Gset j, (E m + τ m) = 0 := by omega
    have hgap : (u (j0 j)).1 + 2 ≤ (l (j1 j)).1 :=
      hgap_step (k₁ := j0 j) (k₂ := j1 j) (show (j0 j).1 < (j1 j).1 by dsimp [j0, j1]; omega)
    -- Left boundary pv (u (j0 j)) ∈ D
    have hL_D : pv (u (j0 j)) ∈ D := by
      have hnot_sing : ¬isSing (j0 j) := by
        intro hs
        simp [a, hs] at ha0
      have hEu0 : E (u (j0 j)) = 0 := by simpa [a, hnot_sing] using ha0
      exact hpv_mem_D_of_E_zero (hY_nonempty_of_gap_window j (u (j0 j)) le_rfl (by omega)) hEu0
    -- Right boundary pv (l (j1 j)) ∈ D
    have hR_D : pv (l (j1 j)) ∈ D := by
      by_cases hs : isSing (j1 j)
      · have hsub0 : E (l (j1 j)) - 1 = 0 := by simpa [b, hs] using hb0
        rcases hsing_dichotomy (j1 j) hs with h2 | ⟨-, hmem⟩
        · omega
        · exact hmem
      · have hEl0 : E (l (j1 j)) = 0 := by simpa [b, hs] using hb0
        exact hpv_mem_D_of_E_zero (hY_nonempty_of_gap_window j (l (j1 j)) (by omega) le_rfl) hEl0
    -- Every vertex in Gset j has E m = 0 (hence pv m ∈ D) and τ m = 0
    have hG_zero : ∀ m ∈ Gset j, E m = 0 ∧ τ m = 0 := by
      intro m hm
      have hsum0 := Nat.eq_zero_of_le_zero
        (hg0 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm)
      omega
    have hl1_lt : (l (j1 j)).1 < d + 1 := (l (j1 j)).2
    let m1 : Fin (d + 1) := ⟨(u (j0 j)).1 + 1, by omega⟩
    let m2 : Fin (d + 1) := ⟨(u (j0 j)).1 + 2, by omega⟩
    have hm1_val : m1.1 = (u (j0 j)).1 + 1 := rfl
    have hm2_val : m2.1 = (u (j0 j)).1 + 2 := rfl
    have hm1_G : m1 ∈ Gset j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have hτ_m1 : τ m1 = 0 := (hG_zero m1 hm1_G).2
    have hm2_D : pv m2 ∈ D := by
      by_cases hlt : m2.1 < (l (j1 j)).1
      · have hm2_G : m2 ∈ Gset j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hlt⟩
        exact hpv_mem_D_of_E_zero
          (hY_nonempty_of_gap_window j m2 (by omega) (by omega)) (hG_zero m2 hm2_G).1
      · have heq : m2 = l (j1 j) := Fin.ext (by omega)
        exact heq ▸ hR_D
    have hpair_sub : ({pv (u (j0 j)), pv m2} : Finset V) ⊆ G.neighborFinset (pv m1) ∩ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((hadj_pv_iff m1 (u (j0 j))).mpr (Or.inr hm1_val.symm)),
            hL_D⟩
      · exact Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((hadj_pv_iff m1 m2).mpr (Or.inl (by omega))), hm2_D⟩
    have hne_pair : pv (u (j0 j)) ≠ pv m2 := fun h => by
      have := congrArg Fin.val (hpv_inj h)
      omega
    have hdegD_ge2 : 2 ≤ degD m1 := by
      calc 2 = ({pv (u (j0 j)), pv m2} : Finset V).card := (Finset.card_pair hne_pair).symm
        _ ≤ (G.neighborFinset (pv m1) ∩ D).card := Finset.card_le_card hpair_sub
    have := hτ_add m1
    omega
  -- Pairwise disjointness of Gset j
  have hGset_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (r - 1))) : Set (Fin (r - 1)))
      Gset := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    obtain ⟨-, hu₁, hl₁⟩ := Finset.mem_filter.mp hm₁
    obtain ⟨-, hu₂, hl₂⟩ := Finset.mem_filter.mp hm₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hle : (l (j1 j₁)).1 ≤ (u (j0 j₂)).1 := by
        have hk : (j1 j₁).1 ≤ (j0 j₂).1 := by dsimp [j0, j1]; omega
        rcases eq_or_lt_of_le hk with heq | hlt'
        · have heq' : j1 j₁ = j0 j₂ := Fin.ext heq
          rw [heq']; exact hl_le_u _
        · have h1 := hgap_step (show j1 j₁ < j0 j₂ from hlt')
          have h2 : (l (j1 j₁)).1 ≤ (u (j1 j₁)).1 := hl_le_u _
          have h3 : (l (j0 j₂)).1 ≤ (u (j0 j₂)).1 := hl_le_u _
          omega
      omega
    · have hle : (l (j1 j₂)).1 ≤ (u (j0 j₁)).1 := by
        have hk : (j1 j₂).1 ≤ (j0 j₁).1 := by dsimp [j0, j1]; omega
        rcases eq_or_lt_of_le hk with heq | hlt'
        · have heq' : j1 j₂ = j0 j₁ := Fin.ext heq
          rw [heq']; exact hl_le_u _
        · have h1 := hgap_step (show j1 j₂ < j0 j₁ from hlt')
          have h2 : (l (j1 j₂)).1 ≤ (u (j1 j₂)).1 := hl_le_u _
          have h3 : (l (j0 j₁)).1 ≤ (u (j0 j₁)).1 := hl_le_u _
          omega
      omega
  -- Upper bound on total gap allocation: ∑ j, (a j + b j + ∑ m ∈ Gset j, (E m + τ m)) ≤ ∑ m, (E m + τ m)
  have halloc_le : ∑ j : Fin (r - 1), (a j + b j + ∑ m ∈ Gset j, (E m + τ m)) ≤
      ∑ m : Fin (d + 1), (E m + τ m) := by
    have hτ_le : ∑ j : Fin (r - 1), ∑ m ∈ Gset j, τ m ≤ ∑ m : Fin (d + 1), τ m := by
      rw [← Finset.sum_biUnion hGset_disj]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hE_le : (∑ j : Fin (r - 1), a j) + (∑ j : Fin (r - 1), b j) +
        (∑ j : Fin (r - 1), ∑ m ∈ Gset j, E m) ≤ ∑ m : Fin (d + 1), E m := by
      let wa : Fin (d + 1) → ℕ := fun m => ∑ j : Fin (r - 1), if m = u (j0 j) then a j else 0
      let wb : Fin (d + 1) → ℕ := fun m => ∑ j : Fin (r - 1), if m = l (j1 j) then b j else 0
      let wg : Fin (d + 1) → ℕ := fun m => ∑ j : Fin (r - 1), if m ∈ Gset j then E m else 0
      have hwa_sum : ∑ m : Fin (d + 1), wa m = ∑ j : Fin (r - 1), a j := by
        dsimp only [wa]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by simp
      have hwb_sum : ∑ m : Fin (d + 1), wb m = ∑ j : Fin (r - 1), b j := by
        dsimp only [wb]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by simp
      have hwg_sum : ∑ m : Fin (d + 1), wg m = ∑ j : Fin (r - 1), ∑ m ∈ Gset j, E m := by
        dsimp only [wg]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by simp [Finset.sum_ite_mem]
      rw [← hwa_sum, ← hwb_sum, ← hwg_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      have hu_inj : Function.Injective (fun j : Fin (r - 1) => u (j0 j)) := fun x y h => by
        have := congrArg Fin.val (hu_strictMono.injective h)
        dsimp [j0] at this
        exact Fin.ext this
      have hl_inj : Function.Injective (fun j : Fin (r - 1) => l (j1 j)) := fun x y h => by
        have := congrArg Fin.val (hl_strictMono.injective h)
        dsimp [j1] at this
        exact Fin.ext (by omega)
      have hwa_eval : ∀ j : Fin (r - 1), m = u (j0 j) → wa m = a j := fun j hj => by
        dsimp only [wa]
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro j' _ hne
          split_ifs with h
          · exact absurd (hu_inj (hj.symm.trans h)).symm hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ j) h
      have hwb_eval : ∀ j : Fin (r - 1), m = l (j1 j) → wb m = b j := fun j hj => by
        dsimp only [wb]
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro j' _ hne
          split_ifs with h
          · exact absurd (hl_inj (hj.symm.trans h)).symm hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ j) h
      have hwg_eval : ∀ j : Fin (r - 1), m ∈ Gset j → wg m = E m := fun j hj => by
        dsimp only [wg]
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro j' _ hne
          have hnot : m ∉ Gset j' :=
            Finset.disjoint_left.mp (hGset_disj (Finset.mem_univ j) (Finset.mem_univ j') hne.symm) hj
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ j) h
      by_cases hmg : ∃ j : Fin (r - 1), m ∈ Gset j
      · obtain ⟨j, hj⟩ := hmg
        have hm_notS : pv m ∉ S :=
          hgap_not_S j m (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
        have hwa0 : wa m = 0 := Finset.sum_eq_zero fun j' _ => by
          split_ifs with h
          · exfalso; exact hm_notS (h ▸ (hhi_mem (hcomp_on (j0 j'))).1)
          · rfl
        have hwb0 : wb m = 0 := Finset.sum_eq_zero fun j' _ => by
          split_ifs with h
          · exfalso; exact hm_notS (h ▸ (hlo_mem (hcomp_on (j1 j'))).1)
          · rfl
        rw [hwa0, hwb0, hwg_eval j hj]
        omega
      · push Not at hmg
        have hwg0 : wg m = 0 := Finset.sum_eq_zero fun j _ => by simp [hmg j]
        rw [hwg0, add_zero]
        by_cases hma : ∃ j : Fin (r - 1), m = u (j0 j)
        · obtain ⟨j, hj⟩ := hma
          by_cases hmb : ∃ j' : Fin (r - 1), m = l (j1 j')
          · obtain ⟨j', hj'⟩ := hmb
            have hm1 : pv m ∈ VC (comp (j0 j)) := by rw [hj]; exact hhi_mem (hcomp_on (j0 j))
            have hm2 : pv m ∈ VC (comp (j1 j')) := by rw [hj']; exact hlo_mem (hcomp_on (j1 j'))
            have hcomp_eq : comp (j0 j) = comp (j1 j') := hVC_disj hm1 hm2
            have hidx_eq : j0 j = j1 j' := hcomp_inj hcomp_eq
            have hsing : isSing (j0 j) := by
              refine ⟨?_, ?_, ?_⟩
              · have := congrArg Fin.val hidx_eq
                dsimp only [j0, j1] at this ⊢
                omega
              · dsimp only [j0]; omega
              · calc l (j0 j) = l (j1 j') := congrArg l hidx_eq
                  _ = m := hj'.symm
                  _ = u (j0 j) := hj
            have hsing' : isSing (j1 j') := hidx_eq ▸ hsing
            have hEm_pos : 1 ≤ E m := by
              have hEm_eq : m = l (j0 j) := by rw [hj, ← hsing.2.2]
              rw [hEm_eq]
              rcases hsing_dichotomy (j0 j) hsing with h2 | ⟨h1, -⟩ <;> omega
            rw [hwa_eval j hj, hwb_eval j' hj']
            simp only [a, b, hsing, hsing', ↓reduceIte, ← hj']
            omega
          · push Not at hmb
            have hwb0 : wb m = 0 := Finset.sum_eq_zero fun j' _ => by simp [hmb j']
            rw [hwa_eval j hj, hwb0, add_zero]
            dsimp only [a]
            split_ifs with hs
            · have hEm_eq : m = l (j0 j) := by rw [hj, ← hs.2.2]
              rw [hEm_eq]
              rcases hsing_dichotomy (j0 j) hs with h2 | ⟨h1, -⟩ <;> omega
            · rw [hj]
        · push Not at hma
          have hwa0 : wa m = 0 := Finset.sum_eq_zero fun j _ => by simp [hma j]
          rw [hwa0, zero_add]
          by_cases hmb : ∃ j' : Fin (r - 1), m = l (j1 j')
          · obtain ⟨j', hj'⟩ := hmb
            rw [hwb_eval j' hj']
            dsimp only [b]
            rw [hj']
            split_ifs
            · omega
            · exact le_rfl
          · push Not at hmb
            have hwb0 : wb m = 0 := Finset.sum_eq_zero fun j' _ => by simp [hmb j']
            rw [hwb0]
            exact Nat.zero_le _
    calc ∑ j : Fin (r - 1), (a j + b j + ∑ m ∈ Gset j, (E m + τ m))
        = (∑ j : Fin (r - 1), a j) + (∑ j : Fin (r - 1), b j) +
            (∑ j : Fin (r - 1), ∑ m ∈ Gset j, E m) +
            (∑ j : Fin (r - 1), ∑ m ∈ Gset j, τ m) := by
          simp only [Finset.sum_add_distrib]
          ring
      _ ≤ (∑ m : Fin (d + 1), E m) + ∑ m : Fin (d + 1), τ m := Nat.add_le_add hE_le hτ_le
      _ = ∑ m : Fin (d + 1), (E m + τ m) := Finset.sum_add_distrib.symm
  -- Final assembly
  have hr_sub_le : r - 1 ≤ ∑ m : Fin (d + 1), (E m + τ m) := by
    calc r - 1
        = ∑ _j : Fin (r - 1), 1 := by simp
      _ ≤ ∑ j : Fin (r - 1), (a j + b j + ∑ m ∈ Gset j, (E m + τ m)) :=
          Finset.sum_le_sum fun j _ => hgap_pos j
      _ ≤ ∑ m : Fin (d + 1), (E m + τ m) := halloc_le
  rw [hcard_Comp, hComp_split]
  have hle := hcore_bound
  omega

private lemma averageEccentricity_le_diam {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    G.averageEccentricity ≤ (G.diam : ℝ) := by
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  have hcoe : (G.diam : ℕ∞) = G.ediam := G.natCast_diam_eq_ediam_iff.mpr hediam
  have hecc_le : ∀ v : V, ((G.eccent v).toNat : ℝ) ≤ (G.diam : ℝ) := by
    intro v
    exact_mod_cast ENat.toNat_le_of_le_natCast (hcoe.symm ▸ G.eccent_le_ediam)
  have hsum : ∑ v : V, ((G.eccent v).toNat : ℝ) ≤ (Fintype.card V : ℝ) * (G.diam : ℝ) := by
    calc ∑ v : V, ((G.eccent v).toNat : ℝ)
        ≤ ∑ _v : V, (G.diam : ℝ) := Finset.sum_le_sum fun v _ => hecc_le v
      _ = (Fintype.card V : ℝ) * (G.diam : ℝ) := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  unfold SimpleGraph.averageEccentricity
  rw [div_le_iff₀ hcard_pos, Nat.cast_sum]
  linarith

end CoreProof

/-! ### Main theorems -/

section MainTheorems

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
  obtain ⟨D, hD, hcard⟩ := exists_min_totalDominating G hG.connected
  rw [← hcard]
  exact strong_diameter_bound_of_totalDominating G hG D hD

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
  intro S
  have hstrong : (Nat.card (G.induce S).ConnectedComponent : ℝ) + (G.diam : ℝ) ≤
      2 * (G.totalDominationNumber : ℝ) := by
    exact_mod_cast strong_diameter_bound G hG
  have hecc : G.averageEccentricity ≤ (G.diam : ℝ) :=
    averageEccentricity_le_diam G hG.connected
  linarith

end MainTheorems

/-! ### Kernel-checked sanity tests on small trees ($K_2$, $P_4$, $K_{1,3}$) -/

section SanityTests

/-- The path graph $P_n$ on `Fin n` (adjacent vertices differ by `1`). -/
private def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

private instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun i j =>
  inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

/-- The star graph $K_{1,3}$ on `Fin 4` centered at `0`. -/
private def starK13 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private instance : DecidableRel starK13.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

/-- Sanity check on $K_2 = P_2$: `verticesOfDegree 2 = ∅`, `c = 0`, `diam = 1`, `γ_t = 2`. -/
private lemma sanity_K2 :
    let G := pathGraph 2
    let S := G.closedNeighborhoodOf (G.verticesOfDegree 2)
    Nat.card (G.induce S).ConnectedComponent = 0 ∧
    G.diam = 1 ∧
    G.totalDominationNumber = 2 := by
  intro G S
  have hS_empty : S = ∅ := by
    ext v
    simp only [S, closedNeighborhoodOf, openNeighborhoodOf, verticesOfDegree,
      Set.mem_union, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_exists,
      not_and]
    fin_cases v <;> decide
  have hc0 : Nat.card (G.induce S).ConnectedComponent = 0 := by
    have : IsEmpty (G.induce S).ConnectedComponent :=
      ⟨fun c => c.ind (fun ⟨v, hv⟩ => by rw [hS_empty] at hv; exact hv)⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  have hadj01 : G.Adj (0 : Fin 2) 1 := by decide
  have hconn : G.Connected := by
    refine ⟨fun a b => ?_⟩
    fin_cases a <;> fin_cases b
    · exact Reachable.refl _
    · exact Adj.reachable hadj01
    · exact Adj.reachable hadj01.symm
    · exact Reachable.refl _
  have hdiam1 : G.diam = 1 := by
    have h01 : G.dist (0 : Fin 2) 1 = 1 := by
      have hle : G.dist (0 : Fin 2) 1 ≤ 1 := G.dist_le (Walk.cons hadj01 Walk.nil)
      have hne : G.dist (0 : Fin 2) 1 ≠ 0 := fun h => by
        have := (hconn.dist_eq_zero_iff).mp h; contradiction
      omega
    have hle : G.diam ≤ 1 := by
      obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
      rw [← hab]
      fin_cases a <;> fin_cases b
      · simp
      · change G.dist (0 : Fin 2) 1 ≤ 1; omega
      · change G.dist (1 : Fin 2) 0 ≤ 1; rw [G.dist_comm]; omega
      · simp
    have hge : 1 ≤ G.diam := by
      rw [← h01]
      exact G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hconn)
    omega
  have hγ2 : G.totalDominationNumber = 2 := by
    apply le_antisymm
    · refine Nat.sInf_le ⟨Finset.univ, ⟨?_, by decide⟩⟩
      intro v
      fin_cases v
      · exact ⟨1, Finset.mem_univ _, hadj01⟩
      · exact ⟨0, Finset.mem_univ _, hadj01.symm⟩
    · refine le_csInf ⟨2, Finset.univ, ⟨fun v => by
        fin_cases v
        · exact ⟨1, Finset.mem_univ _, hadj01⟩
        · exact ⟨0, Finset.mem_univ _, hadj01.symm⟩, by decide⟩⟩ ?_
      rintro n ⟨D, hD, rfl⟩
      obtain ⟨w0, hw0, hadj0⟩ := hD 0
      obtain ⟨w1, hw1, hadj1⟩ := hD 1
      have hw0' : w0 = 1 := by fin_cases w0 <;> simp_all [G, pathGraph]
      have hw1' : w1 = 0 := by fin_cases w1 <;> simp_all [G, pathGraph]
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ D := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hw1' ▸ Finset.mem_coe.mp hw1
        · exact hw0' ▸ Finset.mem_coe.mp hw0
      calc 2 = ({0, 1} : Finset (Fin 2)).card := by decide
        _ ≤ D.card := Finset.card_le_card hsub
  exact ⟨hc0, hdiam1, hγ2⟩

/-- Sanity check & sharpness on $P_4$: `c = 1`, `diam = 3`, `γ_t = 2`, attaining
$c(G[S]) + \operatorname{diam}(G) = 2\gamma_t(G) = 4$. -/
private lemma sanity_P4_sharp :
    let G := pathGraph 4
    let S := G.closedNeighborhoodOf (G.verticesOfDegree 2)
    Nat.card (G.induce S).ConnectedComponent = 1 ∧
    G.diam = 3 ∧
    G.totalDominationNumber = 2 ∧
    Nat.card (G.induce S).ConnectedComponent + G.diam = 2 * G.totalDominationNumber := by
  intro G S
  have hS_univ : S = Set.univ := by
    ext v
    simp only [S, closedNeighborhoodOf, openNeighborhoodOf, verticesOfDegree,
      Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    fin_cases v
    · exact Or.inr ⟨1, by decide, by decide⟩
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨2, by decide, by decide⟩
  have hadj01 : G.Adj (0 : Fin 4) 1 := by decide
  have hadj12 : G.Adj (1 : Fin 4) 2 := by decide
  have hadj23 : G.Adj (2 : Fin 4) 3 := by decide
  have hconnS : (G.induce S).Connected := by
    have : Nonempty ↑S := ⟨⟨0, hS_univ ▸ Set.mem_univ 0⟩⟩
    refine ⟨fun a b => ?_⟩
    have hto0 : ∀ x : ↑S, (G.induce S).Reachable ⟨0, hS_univ ▸ Set.mem_univ 0⟩ x := by
      rintro ⟨x, hx⟩
      have h01 : (G.induce S).Adj ⟨0, hS_univ ▸ Set.mem_univ 0⟩ ⟨1, hS_univ ▸ Set.mem_univ 1⟩ :=
        hadj01
      have h12 : (G.induce S).Adj ⟨1, hS_univ ▸ Set.mem_univ 1⟩ ⟨2, hS_univ ▸ Set.mem_univ 2⟩ :=
        hadj12
      have h23 : (G.induce S).Adj ⟨2, hS_univ ▸ Set.mem_univ 2⟩ ⟨3, hS_univ ▸ Set.mem_univ 3⟩ :=
        hadj23
      fin_cases x
      · exact Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (hto0 a).symm.trans (hto0 b)
  have hc1 : Nat.card (G.induce S).ConnectedComponent = 1 := by
    have : Unique (G.induce S).ConnectedComponent :=
      ⟨⟨(G.induce S).connectedComponentMk ⟨0, hS_univ ▸ Set.mem_univ 0⟩⟩, fun c =>
        c.ind (fun v => ConnectedComponent.eq.mpr (hconnS v _))⟩
    exact Nat.card_unique
  have hconn : G.Connected := by
    refine ⟨fun a b => ?_⟩
    have h := hconnS ⟨a, hS_univ ▸ Set.mem_univ a⟩ ⟨b, hS_univ ▸ Set.mem_univ b⟩
    obtain ⟨w⟩ := h
    exact ⟨w.map (SimpleGraph.Embedding.induce S).toHom⟩
  have hdist_ge : ∀ a b : Fin 4, (a.1 : ℤ) - (b.1 : ℤ) ≤ (G.dist a b : ℤ) := by
    intro a b
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a b
    rw [← hw]
    have hstep : ∀ {x y : Fin 4} (q : G.Walk x y), (x.1 : ℤ) - (y.1 : ℤ) ≤ (q.length : ℤ) := by
      intro x y q
      induction q with
      | nil => simp
      | @cons x m y hadj q' ih =>
        have hdiff : (x.1 : ℤ) - (m.1 : ℤ) ≤ 1 := by
          rcases hadj with h | h <;> omega
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    exact hstep w
  have hdiam3 : G.diam = 3 := by
    have h03 : G.dist (0 : Fin 4) 3 = 3 := by
      have hle : G.dist (0 : Fin 4) 3 ≤ 3 :=
        G.dist_le (Walk.cons hadj01 (Walk.cons hadj12 (Walk.cons hadj23 Walk.nil)))
      have hge : (3 : ℤ) ≤ (G.dist (3 : Fin 4) 0 : ℤ) := by
        simpa using hdist_ge 3 0
      rw [G.dist_comm] at hge
      omega
    have hle : G.diam ≤ 3 := by
      obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
      rw [← hab]
      have h01 : G.dist (0 : Fin 4) 1 ≤ 1 := G.dist_le (Walk.cons hadj01 Walk.nil)
      have h12 : G.dist (1 : Fin 4) 2 ≤ 1 := G.dist_le (Walk.cons hadj12 Walk.nil)
      have h23 : G.dist (2 : Fin 4) 3 ≤ 1 := G.dist_le (Walk.cons hadj23 Walk.nil)
      have h02 : G.dist (0 : Fin 4) 2 ≤ 2 :=
        G.dist_le (Walk.cons hadj01 (Walk.cons hadj12 Walk.nil))
      have h13 : G.dist (1 : Fin 4) 3 ≤ 2 :=
        G.dist_le (Walk.cons hadj12 (Walk.cons hadj23 Walk.nil))
      fin_cases a <;> fin_cases b
      · simp
      · change G.dist (0 : Fin 4) 1 ≤ 3; omega
      · change G.dist (0 : Fin 4) 2 ≤ 3; omega
      · change G.dist (0 : Fin 4) 3 ≤ 3; omega
      · change G.dist (1 : Fin 4) 0 ≤ 3; rw [G.dist_comm]; omega
      · simp
      · change G.dist (1 : Fin 4) 2 ≤ 3; omega
      · change G.dist (1 : Fin 4) 3 ≤ 3; omega
      · change G.dist (2 : Fin 4) 0 ≤ 3; rw [G.dist_comm]; omega
      · change G.dist (2 : Fin 4) 1 ≤ 3; rw [G.dist_comm]; omega
      · simp
      · change G.dist (2 : Fin 4) 3 ≤ 3; omega
      · change G.dist (3 : Fin 4) 0 ≤ 3; rw [G.dist_comm]; omega
      · change G.dist (3 : Fin 4) 1 ≤ 3; rw [G.dist_comm]; omega
      · change G.dist (3 : Fin 4) 2 ≤ 3; rw [G.dist_comm]; omega
      · simp
    have hge : 3 ≤ G.diam := by
      rw [← h03]
      exact G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hconn)
    omega
  have hγ2 : G.totalDominationNumber = 2 := by
    apply le_antisymm
    · refine Nat.sInf_le ⟨{1, 2}, ⟨?_, by decide⟩⟩
      intro v
      fin_cases v
      · exact ⟨1, by simp, hadj01⟩
      · exact ⟨2, by simp, hadj12⟩
      · exact ⟨1, by simp, hadj12.symm⟩
      · exact ⟨2, by simp, hadj23.symm⟩
    · refine le_csInf ⟨2, {1, 2}, ⟨fun v => by
        fin_cases v
        · exact ⟨1, by simp, hadj01⟩
        · exact ⟨2, by simp, hadj12⟩
        · exact ⟨1, by simp, hadj12.symm⟩
        · exact ⟨2, by simp, hadj23.symm⟩, by decide⟩⟩ ?_
      rintro n ⟨D, hD, rfl⟩
      obtain ⟨w0, hw0, hadj0⟩ := hD 0
      obtain ⟨w3, hw3, hadj3⟩ := hD 3
      have hw0' : w0 = 1 := by fin_cases w0 <;> simp_all [G, pathGraph]
      have hw3' : w3 = 2 := by fin_cases w3 <;> simp_all [G, pathGraph]
      have hsub : ({1, 2} : Finset (Fin 4)) ⊆ D := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hw0' ▸ Finset.mem_coe.mp hw0
        · exact hw3' ▸ Finset.mem_coe.mp hw3
      calc 2 = ({1, 2} : Finset (Fin 4)).card := by decide
        _ ≤ D.card := Finset.card_le_card hsub
  exact ⟨hc1, hdiam3, hγ2, by omega⟩

/-- Sanity check on $K_{1,3}$: `verticesOfDegree 2 = ∅`, `c = 0`, `γ_t = 2`. -/
private lemma sanity_K13 :
    let G := starK13
    let S := G.closedNeighborhoodOf (G.verticesOfDegree 2)
    Nat.card (G.induce S).ConnectedComponent = 0 ∧
    G.totalDominationNumber = 2 := by
  intro G S
  have hS_empty : S = ∅ := by
    ext v
    simp only [S, closedNeighborhoodOf, openNeighborhoodOf, verticesOfDegree,
      Set.mem_union, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_exists,
      not_and]
    fin_cases v <;> decide
  have hc0 : Nat.card (G.induce S).ConnectedComponent = 0 := by
    have : IsEmpty (G.induce S).ConnectedComponent :=
      ⟨fun c => c.ind (fun ⟨v, hv⟩ => by rw [hS_empty] at hv; exact hv)⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  have hγ2 : G.totalDominationNumber = 2 := by
    apply le_antisymm
    · refine Nat.sInf_le ⟨{0, 1}, ⟨?_, by decide⟩⟩
      intro v
      fin_cases v
      · exact ⟨1, by simp, by decide⟩
      · exact ⟨0, by simp, by decide⟩
      · exact ⟨0, by simp, by decide⟩
      · exact ⟨0, by simp, by decide⟩
    · refine le_csInf ⟨2, {0, 1}, ⟨fun v => by
        fin_cases v
        · exact ⟨1, by simp, by decide⟩
        · exact ⟨0, by simp, by decide⟩
        · exact ⟨0, by simp, by decide⟩
        · exact ⟨0, by simp, by decide⟩, by decide⟩⟩ ?_
      rintro n ⟨D, hD, rfl⟩
      obtain ⟨w1, hw1, hadj1⟩ := hD 1
      obtain ⟨w0, hw0, hadj0⟩ := hD 0
      have hw1' : w1 = 0 := by fin_cases w1 <;> simp_all [G, starK13]
      have hw0_ne : w0 ≠ 0 := by intro h; subst h; exact hadj0.ne rfl
      have hsub : ({0, w0} : Finset (Fin 4)) ⊆ D := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hw1' ▸ Finset.mem_coe.mp hw1
        · exact Finset.mem_coe.mp hw0
      calc 2 = ({0, w0} : Finset (Fin 4)).card := (Finset.card_pair hw0_ne.symm).symm
        _ ≤ D.card := Finset.card_le_card hsub
  exact ⟨hc0, hγ2⟩

end SanityTests

end WrittenOnTheWallII.GraphConjecture242
