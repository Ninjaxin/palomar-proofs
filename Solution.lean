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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic

/-!
# Disproof of Conjecture 3.1 of Lau (arXiv:2612.16288v1) and Unboundedness of $\chi_{lat}$

In Section 3 of G.-C. Lau,
*Cut-and-merge constructions for graphs with small local antimagic (total) chromatic number II:
Graphs with pendant vertices*,
[arXiv:2612.16288v1](https://arxiv.org/abs/2612.16288) (Dec 2026),
Conjecture 3.1 asserts:

> Every connected unicyclic tripartite graph $G$ satisfies $\chi_{lat}(G) = 3$.
> More generally, if $G$ is a disjoint union of finitely many connected unicyclic
> tripartite graphs, then $\chi_{lat}(G) = 3$.

We disprove Conjecture 3.1 in two sharp ways:

1. **Exact small counterexample family (`sunlet_chiLat_eq_four`, `conjecture_3_1_false_order_12`):**
   For every integer $k \ge 3$, let $G_k = C_3 \odot \overline{K_k}$ be the connected unicyclic
   tripartite graph of order $3k + 3$ and size $3k + 3$ formed by attaching $k$ pendant leaves
   to each vertex of a triangle $C_3$. We prove that $\chi_{lat}(G_k) = 4$ for every $k \ge 3$.
   In particular, $G_3$ is a $12$-vertex connected unicyclic tripartite graph with
   $\chi_{lat}(G_3) = 4 \ne 3$.

2. **Unboundedness theorem (`chiLat_unbounded_on_connected_unicyclic_tripartite`):**
   Not only can $\chi_{lat}(G)$ exceed $3$, it is unbounded over connected unicyclic tripartite
   graphs: for every $K \in \mathbb{N}$, there exists a finite connected unicyclic tripartite
   graph $U$ (obtained by attaching a single tree to one vertex of $C_3$) with
   $\chi_{lat}(U) \ge K$.

## Proof overview

- **Universal subset-sum bounds (`two_mul_sum_val_ge`, `two_mul_sum_val_le`).**
  For any total bijection $h : V(G) \cup E(G) \to \{1, \dots, N\}$ and any $m$-element subset
  $S \subseteq V(G) \cup E(G)$,
  $$m(m + 1) \le 2 \sum_{x \in S} h(x) \le m(2N + 1 - m).$$
- **Proof that $\chi_{lat}(G_k) = 4$ for $k \ge 3$.**
  If $h$ induces at most $3$ distinct vertex weights on $G_k$, the triangle vertices
  $u_a, u_b, u_c$ must exhaust all $3$ weights, say $w_h(u_a) < w_h(u_b) < w_h(u_c)$.
  Every leaf $x$ attached to $u_a$ is adjacent to $u_a$ and therefore has weight
  $w_h(x) \ge w_h(u_b)$. Eliminating the common sum of the $k$ leaf-edge labels incident to
  $u_a$ between $\sum_{x \in L(u_a)} w_h(x)$ and $w_h(u_a) + w_h(u_b)$ yields a strict
  contradiction for every $k \ge 3$. Pairing each leaf and its incident edge to constant sum
  $6k + 7$ gives an explicit local antimagic total $4$-coloring, establishing $\chi_{lat}(G_k) = 4$.
- **Proof of unboundedness (`towerGraph`).**
  Attach a path $v_0, v_1, \dots, v_{r-1}$ to one vertex of $C_3$, and attach
  $d_i = 40^{2^r - 2^{r - (i+1)}}$ pendant leaves to $v_i$. Then $N = 2|V| < 4 d_{r-1}$, so
  under *every* total bijection $h$, the upper bound $(\deg + 1)N$ for $u_0, u_1, u_2$ and $v_i$
  lies strictly below the lower bound $(\deg + 1)(\deg + 2)/2$ for $v_{i+1}$. Thus every local
  antimagic total labeling induces at least $r + 3$ distinct weights, and assigning the $7$
  smallest labels to $u_0, u_1, u_2$ and their incident edges yields a valid local antimagic
  total labeling, whence $\chi_{lat}(U_r) \ge r + 3$.
-/

@[expose] public section

namespace LocalAntimagicTotalUnicyclic

open SimpleGraph

/-! ### Part 1: Verbatim definitions of local antimagic total chromatic number -/

/-- The finset of edges of `G` incident to a vertex `u`. -/
def incidentEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e => u ∈ (e : Sym2 V)

/-- A total labeling of a finite simple graph `G` is a bijection
$h : V(G) \cup E(G) \to \{1, 2, \dots, |V(G)| + |E(G)|\}$, encoded as an equivalence
`V ⊕ G.edgeSet ≃ Fin (|V| + |E|)` shifted by `+1`. -/
structure TotalLabeling {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- Bijection from vertices and edges to `0, ..., p + q - 1`. -/
  label : V ⊕ G.edgeSet ≃ Fin (Fintype.card V + G.edgeFinset.card)

/-- The 1-indexed label $h(x) \in \{1, \dots, |V(G)| + |E(G)|\}$ assigned to a vertex or edge. -/
def TotalLabeling.val {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : TotalLabeling G) (x : V ⊕ G.edgeSet) : ℕ :=
  (h.label x).val + 1

/-- The induced weight $w_h(u) = h(u) + \sum_{e \ni u} h(e)$ of a vertex `u`. -/
def TotalLabeling.weight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : TotalLabeling G) (u : V) : ℕ :=
  h.val (Sum.inl u) + ∑ e ∈ incidentEdgeFinset G u, h.val (Sum.inr e)

/-- A total labeling `h` is *local antimagic total* if adjacent vertices receive distinct weights. -/
def TotalLabeling.IsLocalAntimagicTotal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : TotalLabeling G) : Prop :=
  ∀ u v : V, G.Adj u v → h.weight u ≠ h.weight v

/-- The number $w_h(G)$ of distinct vertex weights induced by a total labeling `h`. -/
def TotalLabeling.numColors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : TotalLabeling G) : ℕ :=
  (Finset.univ.image h.weight).card

/-- The local antimagic total chromatic number $\chi_{lat}(G)$: the minimum number of distinct
vertex weights over all local antimagic total labelings of `G`. -/
noncomputable def chiLat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {c : ℕ | ∃ h : TotalLabeling G, h.IsLocalAntimagicTotal ∧ h.numColors = c}

/-- A finite simple graph `G` is *connected, unicyclic, and tripartite* if it is connected,
has $|E(G)| = |V(G)|$, deleting a single edge yields a spanning tree (so $G$ has a unique cycle),
and its chromatic number equals $3$. -/
structure IsConnectedUnicyclicTripartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  /-- `G` is connected. -/
  connected : G.Connected
  /-- `G` has cyclomatic number $1$: $|E(G)| = |V(G)|$. -/
  card_edges_eq_card_verts : G.edgeFinset.card = Fintype.card V
  /-- `G` contains an edge whose deletion produces a spanning tree. -/
  exists_cycle_edge_delete_isTree : ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsTree
  /-- `G` is tripartite ($\chi(G) = 3$). -/
  chromaticNumber_eq_three : G.chromaticNumber = 3

/-- Vertex type of the generalized sunlet graph $G_k = C_3 \odot \overline{K_k}$:
`Sum.inl i` is hub $u_i$ of the triangle $C_3$, and `Sum.inr (i, j)` is the $j$-th pendant
leaf attached to $u_i$. -/
abbrev SunletVert (k : ℕ) : Type := Fin 3 ⊕ (Fin 3 × Fin k)

/-- The generalized sunlet graph $G_k = C_3 \odot \overline{K_k}$: a triangle $C_3$ with $k$
pendant leaves attached to each of its three vertices. -/
def sunletGraph (k : ℕ) : SimpleGraph (SunletVert k) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl i, Sum.inr (j, _) => i = j
    | Sum.inr (i, _), Sum.inl j => i = j
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h =>
    match u, v, h with
    | Sum.inl _, Sum.inl _, h => h.symm
    | Sum.inl _, Sum.inr (_, _), h => h.symm
    | Sum.inr (_, _), Sum.inl _, h => h.symm
    | Sum.inr _, Sum.inr _, h => h⟩
  loopless := ⟨fun u h =>
    match u, h with
    | Sum.inl _, h => h rfl
    | Sum.inr _, h => h⟩

instance (k : ℕ) : DecidableRel (sunletGraph k).Adj := fun u v =>
  match u, v with
  | Sum.inl i, Sum.inl j => inferInstanceAs (Decidable (i ≠ j))
  | Sum.inl i, Sum.inr (j, _) => inferInstanceAs (Decidable (i = j))
  | Sum.inr (i, _), Sum.inl j => inferInstanceAs (Decidable (i = j))
  | Sum.inr _, Sum.inr _ => isFalse False.elim

/-- The leaf count $d_i = 40^{2^r - 2^{r - (i+1)}}$ attached to hub $v_i$ ($0 \le i < r$). -/
def towerDeg (r : ℕ) (i : Fin r) : ℕ :=
  40 ^ (2 ^ r - 2 ^ (r - (i.val + 1)))

/-- Vertex type of the tower-on-triangle graph $U_r$:
`Sum.inl a` is a triangle vertex $u_a$, `Sum.inr (Sum.inl i)` is spine hub $v_i$,
and `Sum.inr (Sum.inr ⟨i, j⟩)` is the $j$-th pendant leaf attached to $v_i$. -/
abbrev TowerVert (r : ℕ) : Type :=
  Fin 3 ⊕ Fin r ⊕ (Σ i : Fin r, Fin (towerDeg r i))

/-- The connected unicyclic tripartite graph $U_r$: a triangle $C_3 = \{u_0, u_1, u_2\}$
with a path $u_2 - v_0 - v_1 - \dots - v_{r-1}$ attached to $u_2$, and `towerDeg r i` pendant
leaves attached to each $v_i$. -/
def towerGraph (r : ℕ) : SimpleGraph (TowerVert r) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => a ≠ b
    | Sum.inl a, Sum.inr (Sum.inl i) => a = 2 ∧ i.val = 0
    | Sum.inr (Sum.inl i), Sum.inl a => a = 2 ∧ i.val = 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr p) => i = p.1
    | Sum.inr (Sum.inr p), Sum.inr (Sum.inl i) => i = p.1
    | _, _ => False
  symm := ⟨fun u v h =>
    match u, v, h with
    | Sum.inl _, Sum.inl _, h => h.symm
    | Sum.inl _, Sum.inr (Sum.inl _), h => h
    | Sum.inr (Sum.inl _), Sum.inl _, h => h
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), h => h.symm
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _), h => h
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _), h => h
    | Sum.inl _, Sum.inr (Sum.inr _), h => h
    | Sum.inr (Sum.inr _), Sum.inl _, h => h
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _), h => h⟩
  loopless := ⟨fun u h =>
    match u, h with
    | Sum.inl _, h => h rfl
    | Sum.inr (Sum.inl i), Or.inl h => Nat.succ_ne_self i.val h
    | Sum.inr (Sum.inl i), Or.inr h => Nat.succ_ne_self i.val h
    | Sum.inr (Sum.inr _), h => h⟩

instance (r : ℕ) : DecidableRel (towerGraph r).Adj := fun u v =>
  match u, v with
  | Sum.inl a, Sum.inl b => inferInstanceAs (Decidable (a ≠ b))
  | Sum.inl a, Sum.inr (Sum.inl i) => inferInstanceAs (Decidable (a = 2 ∧ i.val = 0))
  | Sum.inr (Sum.inl i), Sum.inl a => inferInstanceAs (Decidable (a = 2 ∧ i.val = 0))
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) =>
      inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr p) => inferInstanceAs (Decidable (i = p.1))
  | Sum.inr (Sum.inr p), Sum.inr (Sum.inl i) => inferInstanceAs (Decidable (i = p.1))
  | Sum.inl _, Sum.inr (Sum.inr _) => isFalse False.elim
  | Sum.inr (Sum.inr _), Sum.inl _ => isFalse False.elim
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => isFalse False.elim


/-! ### Universal subset-sum bounds for total labelings -/

private lemma two_mul_sum_finset_ge {T : Finset ℕ} (hpos : ∀ a ∈ T, 1 ≤ a) :
    T.card * (T.card + 1) ≤ 2 * ∑ a ∈ T, a := by
  induction hn : T.card generalizing T with
  | zero => simp
  | succ m ih =>
    have hne : T.Nonempty := Finset.card_pos.1 (by omega)
    let M := T.max' hne
    have hM_mem : M ∈ T := Finset.max'_mem T hne
    have hsub : T ⊆ Finset.Icc 1 M := fun a ha =>
      Finset.mem_Icc.2 ⟨hpos a ha, Finset.le_max' T a ha⟩
    have hM_ge : m + 1 ≤ M := by
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc, hn] at hcard
      omega
    have hT'_card : (T.erase M).card = m := by
      rw [Finset.card_erase_of_mem hM_mem, hn]
      omega
    have hT'_pos : ∀ a ∈ T.erase M, 1 ≤ a := fun a ha => hpos a (Finset.mem_of_mem_erase ha)
    have hih := ih hT'_pos hT'_card
    have hsum : ∑ a ∈ T, a = M + ∑ a ∈ T.erase M, a := (Finset.add_sum_erase T id hM_mem).symm
    rw [hsum]
    nlinarith

lemma TotalLabeling.val_injective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : TotalLabeling G) :
    Function.Injective h.val := by
  intro x y hxy
  unfold TotalLabeling.val at hxy
  exact h.label.injective (Fin.ext (by omega))

lemma TotalLabeling.one_le_val {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : TotalLabeling G) (x : V ⊕ G.edgeSet) :
    1 ≤ h.val x := by
  unfold TotalLabeling.val
  omega

lemma TotalLabeling.val_le_total {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : TotalLabeling G) (x : V ⊕ G.edgeSet) :
    h.val x ≤ Fintype.card V + G.edgeFinset.card := by
  unfold TotalLabeling.val
  exact (h.label x).isLt

lemma two_mul_sum_val_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : TotalLabeling G) (S : Finset (V ⊕ G.edgeSet)) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, h.val x := by
  have hinj : Set.InjOn h.val S := fun x _ y _ hxy => h.val_injective hxy
  have hcard : (S.image h.val).card = S.card := Finset.card_image_of_injOn hinj
  have hsum : ∑ a ∈ S.image h.val, a = ∑ x ∈ S, h.val x := Finset.sum_image hinj
  have hpos : ∀ a ∈ S.image h.val, 1 ≤ a := by
    intro a ha
    rcases Finset.mem_image.1 ha with ⟨x, _, rfl⟩
    exact h.one_le_val x
  have hle := two_mul_sum_finset_ge hpos
  rwa [hcard, hsum] at hle

lemma two_mul_sum_val_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : TotalLabeling G) (S : Finset (V ⊕ G.edgeSet)) :
    2 * ∑ x ∈ S, h.val x ≤
      S.card * (2 * (Fintype.card V + G.edgeFinset.card) + 1 - S.card) := by
  set N := Fintype.card V + G.edgeFinset.card
  let f : V ⊕ G.edgeSet → ℕ := fun x => N + 1 - h.val x
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hx := h.val_le_total x
    have hy := h.val_le_total y
    have hval : h.val x = h.val y := by
      dsimp only [f] at hxy
      omega
    exact h.val_injective hval
  have hinj : Set.InjOn f S := fun x _ y _ hxy => hfinj hxy
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injOn hinj
  have hsum_img : ∑ a ∈ S.image f, a = ∑ x ∈ S, f x := Finset.sum_image hinj
  have hpos : ∀ a ∈ S.image f, 1 ≤ a := by
    intro a ha
    rcases Finset.mem_image.1 ha with ⟨x, _, rfl⟩
    have hx := h.val_le_total x
    dsimp only [f]
    omega
  have hge := two_mul_sum_finset_ge hpos
  rw [hcard, hsum_img] at hge
  have hadd : ∑ x ∈ S, f x + ∑ x ∈ S, h.val x = S.card * (N + 1) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ x ∈ S, f x + h.val x = N + 1 := fun x _ => by
      have hx := h.val_le_total x
      dsimp only [f]
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hS_le : S.card ≤ N := by
    calc S.card ≤ Fintype.card (V ⊕ G.edgeSet) := Finset.card_le_univ S
      _ = Fintype.card V + Fintype.card G.edgeSet := Fintype.card_sum
      _ = N := by rw [← G.edgeFinset_card]
  zify [show S.card ≤ 2 * N + 1 by omega]
  have hgeZ : (S.card : ℤ) * ((S.card : ℤ) + 1) ≤ 2 * (∑ x ∈ S, f x : ℕ) := by exact_mod_cast hge
  have haddZ : (∑ x ∈ S, f x : ℕ) + (∑ x ∈ S, h.val x : ℕ) = (S.card : ℤ) * ((N : ℤ) + 1) := by
    exact_mod_cast hadd
  nlinarith

lemma sum_val_le_card_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : TotalLabeling G) (S : Finset (V ⊕ G.edgeSet)) :
    ∑ x ∈ S, h.val x ≤ S.card * (Fintype.card V + G.edgeFinset.card) := by
  calc ∑ x ∈ S, h.val x ≤ ∑ _x ∈ S, (Fintype.card V + G.edgeFinset.card) :=
        Finset.sum_le_sum fun x _ => h.val_le_total x
    _ = S.card * (Fintype.card V + G.edgeFinset.card) := by rw [Finset.sum_const, smul_eq_mul]

/-- The vertex-plus-incident-edges set of `u` inside `V ⊕ G.edgeSet`. -/
def starSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : Finset (V ⊕ G.edgeSet) :=
  insert (Sum.inl u) ((incidentEdgeFinset G u).map ⟨Sum.inr, Sum.inr_injective⟩)

lemma weight_eq_sum_starSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : TotalLabeling G) (u : V) :
    h.weight u = ∑ x ∈ starSet G u, h.val x := by
  unfold TotalLabeling.weight starSet
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  rfl

lemma card_starSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (starSet G u).card = (incidentEdgeFinset G u).card + 1 := by
  unfold starSet
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]

lemma weight_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : TotalLabeling G) (u : V) :
    ((incidentEdgeFinset G u).card + 1) * ((incidentEdgeFinset G u).card + 2) ≤ 2 * h.weight u := by
  rw [weight_eq_sum_starSet]
  have hge := two_mul_sum_val_ge h (starSet G u)
  rwa [card_starSet] at hge

lemma weight_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : TotalLabeling G) (u : V) :
    h.weight u ≤ ((incidentEdgeFinset G u).card + 1) * (Fintype.card V + G.edgeFinset.card) := by
  rw [weight_eq_sum_starSet]
  have hle := sum_val_le_card_mul h (starSet G u)
  rwa [card_starSet] at hle

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨n, hn⟩
  interval_cases n <;> simp

/-! ### Part 2: Exact counterexample family $G_k = C_3 \odot \overline{K_k}$ ($k \ge 3$) -/

lemma card_sunletVert (k : ℕ) : Fintype.card (SunletVert k) = 3 + 3 * k := by
  simp [SunletVert]

/-- The triangle edge opposite to `i` (connecting `i` and `i + 1` in `Fin 3`). -/
def sunletTriEdge (k : ℕ) (i : Fin 3) : (sunletGraph k).edgeSet :=
  ⟨s(Sum.inl i, Sum.inl (i + 1)), by
    change i ≠ i + 1
    rcases fin3_cases i with rfl | rfl | rfl <;> decide⟩

/-- The pendant edge connecting hub `i` to its `j`-th leaf. -/
def sunletLeafEdge (k : ℕ) (i : Fin 3) (j : Fin k) : (sunletGraph k).edgeSet :=
  ⟨s(Sum.inl i, Sum.inr (i, j)), by
    change i = i
    rfl⟩

/-- Explicit bijection between `SunletVert k` and the edge set of `sunletGraph k`. -/
def sunletEdgeEquiv (k : ℕ) : SunletVert k ≃ (sunletGraph k).edgeSet where
  toFun
    | Sum.inl i => sunletTriEdge k i
    | Sum.inr (i, j) => sunletLeafEdge k i j
  invFun e := by
    refine Sym2.lift ⟨fun u v => ?_, ?_⟩ e.1
    · exact match u, v with
        | Sum.inl i, Sum.inl j =>
          if i + 1 = j then Sum.inl i else Sum.inl j
        | Sum.inl _, Sum.inr p => Sum.inr p
        | Sum.inr p, Sum.inl _ => Sum.inr p
        | Sum.inr _, Sum.inr _ => Sum.inl 0
    · intro u v
      rcases u with i | p <;> rcases v with j | q
      · rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl <;> rfl
      · rfl
      · rfl
      · rfl
  left_inv := by
    rintro (i | ⟨i, j⟩)
    · rcases fin3_cases i with rfl | rfl | rfl <;> rfl
    · rfl
  right_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with i | ⟨i, a⟩ <;> rcases v with j | ⟨j, b⟩
      · have hij : i ≠ j := he
        rcases fin3_cases i with rfl | rfl | rfl <;>
        rcases fin3_cases j with rfl | rfl | rfl
        · exact absurd rfl hij
        · rfl
        · apply Subtype.ext; exact Sym2.eq_swap
        · apply Subtype.ext; exact Sym2.eq_swap
        · exact absurd rfl hij
        · rfl
        · rfl
        · apply Subtype.ext; exact Sym2.eq_swap
        · exact absurd rfl hij
      · have hij : i = j := he
        subst hij; rfl
      · have hij : i = j := he
        subst hij
        apply Subtype.ext
        exact Sym2.eq_swap
      · exact False.elim he

lemma card_sunletEdges (k : ℕ) : (sunletGraph k).edgeFinset.card = 3 + 3 * k := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (sunletEdgeEquiv k), card_sunletVert]

lemma sunletGraph_connected (k : ℕ) : (sunletGraph k).Connected := by
  refine ⟨fun u v => ?_⟩
  have hto0 : ∀ w : SunletVert k, (sunletGraph k).Reachable w (Sum.inl 0) := by
    rintro (i | ⟨i, j⟩)
    · by_cases hi : i = 0
      · subst hi; exact Reachable.refl _
      · exact Adj.reachable (show (sunletGraph k).Adj (Sum.inl i) (Sum.inl 0) from hi)
    · have h1 : (sunletGraph k).Adj (Sum.inr (i, j)) (Sum.inl i) := rfl
      have h2 : (sunletGraph k).Reachable (Sum.inl i) (Sum.inl 0) := by
        by_cases hi : i = 0
        · subst hi; exact Reachable.refl _
        · exact Adj.reachable (show (sunletGraph k).Adj (Sum.inl i) (Sum.inl 0) from hi)
      exact h1.reachable.trans h2
  exact (hto0 u).trans (hto0 v).symm

lemma sunletGraph_isConnectedUnicyclicTripartite (k : ℕ) :
    IsConnectedUnicyclicTripartite (sunletGraph k) where
  connected := sunletGraph_connected k
  card_edges_eq_card_verts := by rw [card_sunletEdges, card_sunletVert]
  exists_cycle_edge_delete_isTree := by
    let e₀ : Sym2 (SunletVert k) := s(Sum.inl 0, Sum.inl 1)
    have he₀ : e₀ ∈ (sunletGraph k).edgeSet := by
      change (0 : Fin 3) ≠ 1
      decide
    refine ⟨e₀, he₀, ?_⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · refine ⟨fun u v => ?_⟩
      let T := (sunletGraph k).deleteEdges {e₀}
      have h02 : T.Adj (Sum.inl 0) (Sum.inl 2) := by
        refine ⟨show (0 : Fin 3) ≠ 2 by decide, ?_⟩
        intro h
        rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj {e₀}).1 h).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp at h1 h2
      have h12 : T.Adj (Sum.inl 1) (Sum.inl 2) := by
        refine ⟨show (1 : Fin 3) ≠ 2 by decide, ?_⟩
        intro h
        rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj {e₀}).1 h).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp at h1 h2
      have hto2 : ∀ w : SunletVert k, T.Reachable w (Sum.inl 2) := by
        rintro (i | ⟨i, j⟩)
        · rcases fin3_cases i with rfl | rfl | rfl
          · exact h02.reachable
          · exact h12.reachable
          · exact Reachable.refl _
        · have hleaf : T.Adj (Sum.inr (i, j)) (Sum.inl i) := by
            refine ⟨rfl, ?_⟩
            intro h
            rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj {e₀}).1 h).1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              cases h1
          have hhub : T.Reachable (Sum.inl i) (Sum.inl 2) := by
            rcases fin3_cases i with rfl | rfl | rfl
            · exact h02.reachable
            · exact h12.reachable
            · exact Reachable.refl _
          exact hleaf.reachable.trans hhub
      exact (hto2 u).trans (hto2 v).symm
    · classical
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      have hdel : ((sunletGraph k).deleteEdges {e₀}).edgeFinset =
          (sunletGraph k).edgeFinset.erase e₀ := by
        ext e
        simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
      have he₀_mem : e₀ ∈ (sunletGraph k).edgeFinset := SimpleGraph.mem_edgeFinset.2 he₀
      rw [hdel, Finset.card_erase_of_mem he₀_mem, card_sunletEdges, card_sunletVert]
      omega
  chromaticNumber_eq_three := by
    rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl,
      SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
    refine ⟨?_, ?_⟩
    · refine ⟨SimpleGraph.Coloring.mk
        (fun u => match u with | Sum.inl i => i | Sum.inr (i, _) => i + 1) ?_⟩
      intro u v huv
      rcases u with i | ⟨i, a⟩ <;> rcases v with j | ⟨j, b⟩
      · exact huv
      · change i = j at huv; subst huv; dsimp only; rcases fin3_cases i with rfl | rfl | rfl <;> decide
      · change i = j at huv; subst huv; dsimp only; rcases fin3_cases i with rfl | rfl | rfl <;> decide
      · exact False.elim huv
    · rintro ⟨C⟩
      have h01 : C (Sum.inl 0) ≠ C (Sum.inl 1) := C.valid (show (0 : Fin 3) ≠ 1 by decide)
      have h12 : C (Sum.inl 1) ≠ C (Sum.inl 2) := C.valid (show (1 : Fin 3) ≠ 2 by decide)
      have h02 : C (Sum.inl 0) ≠ C (Sum.inl 2) := C.valid (show (0 : Fin 3) ≠ 2 by decide)
      omega

/-- Exact weight formula for a leaf of `sunletGraph k`. -/
lemma sunlet_weight_leaf {k : ℕ} (h : TotalLabeling (sunletGraph k)) (i : Fin 3) (j : Fin k) :
    h.weight (Sum.inr (i, j)) =
      h.val (Sum.inl (Sum.inr (i, j))) + h.val (Sum.inr (sunletLeafEdge k i j)) := by
  unfold TotalLabeling.weight
  have hinc : incidentEdgeFinset (sunletGraph k) (Sum.inr (i, j)) = {sunletLeafEdge k i j} := by
    ext ⟨e, he⟩
    simp only [incidentEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Subtype.mk.injEq, sunletLeafEdge]
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with a | ⟨a, x⟩ <;> rcases v with b | ⟨b, y⟩
      · simp [Sym2.mem_iff]
      · have hab : a = b := he
        subst hab
        simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq, false_or]
        constructor
        · rintro ⟨rfl, rfl⟩; rfl
        · intro hEq
          rcases Sym2.eq_iff.1 hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · simpa using h2.symm
          · cases h1
      · have hab : a = b := he
        subst hab
        simp only [Sym2.mem_iff, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, or_false]
        constructor
        · rintro ⟨rfl, rfl⟩; exact Sym2.eq_swap
        · intro hEq
          rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · cases h1
          · simpa using h1.symm
      · exact False.elim he
  rw [hinc, Finset.sum_singleton]

/-- Exact weight formula for a hub `u_i` of `sunletGraph k`. -/
lemma sunlet_weight_hub {k : ℕ} (h : TotalLabeling (sunletGraph k)) (i : Fin 3) :
    h.weight (Sum.inl i) =
      h.val (Sum.inl (Sum.inl i)) +
        h.val (Sum.inr (sunletTriEdge k i)) +
        h.val (Sum.inr (sunletTriEdge k (i + 2))) +
        ∑ j : Fin k, h.val (Sum.inr (sunletLeafEdge k i j)) := by
  unfold TotalLabeling.weight
  let E_leaf : Finset (sunletGraph k).edgeSet :=
    Finset.univ.image fun j : Fin k => sunletLeafEdge k i j
  have hinc : incidentEdgeFinset (sunletGraph k) (Sum.inl i) =
      insert (sunletTriEdge k i) (insert (sunletTriEdge k (i + 2)) E_leaf) := by
    ext ⟨e, he⟩
    simp only [incidentEdgeFinset, E_leaf, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_image]
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with a | ⟨a, x⟩ <;> rcases v with b | ⟨b, y⟩
      · have hab : a ≠ b := he
        simp only [Sym2.mem_iff, Sum.inl.injEq, sunletTriEdge, sunletLeafEdge, Subtype.mk.injEq]
        constructor
        · intro hmem
          rcases hmem with rfl | rfl
          · rcases fin3_cases i with rfl | rfl | rfl <;>
            rcases fin3_cases b with rfl | rfl | rfl
            · exact absurd rfl hab
            · exact Or.inl rfl
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact absurd rfl hab
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact absurd rfl hab
          · rcases fin3_cases a with rfl | rfl | rfl <;>
            rcases fin3_cases i with rfl | rfl | rfl
            · exact absurd rfl hab
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl Sym2.eq_swap
            · exact Or.inl Sym2.eq_swap
            · exact absurd rfl hab
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl Sym2.eq_swap
            · exact absurd rfl hab
        · rintro (hEq | hEq | ⟨j, hEq⟩)
          · rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · left; exact (Sum.inl.inj h1).symm
            · right; exact (Sum.inl.inj h2).symm
          · rcases Sym2.eq_iff.1 hEq with ⟨_, h2⟩ | ⟨h1, _⟩
            · right
              have : b = i + 2 + 1 := Sum.inl.inj h2
              rw [this]; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
            · left
              have : a = i + 2 + 1 := Sum.inl.inj h1
              rw [this]; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
          · rcases Sym2.eq_iff.1 hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
      · have hab : a = b := he
        subst hab
        simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false, sunletTriEdge,
          sunletLeafEdge, Subtype.mk.injEq]
        constructor
        · rintro rfl
          exact Or.inr (Or.inr ⟨y, rfl⟩)
        · rintro (hEq | hEq | ⟨j, hEq⟩)
          · rcases Sym2.eq_iff.1 hEq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          · rcases Sym2.eq_iff.1 hEq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          · rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Sum.inl.inj h1
            · cases h2
      · have hab : a = b := he
        subst hab
        simp only [Sym2.mem_iff, reduceCtorEq, Sum.inl.injEq, false_or, sunletTriEdge,
          sunletLeafEdge, Subtype.mk.injEq]
        constructor
        · rintro rfl
          exact Or.inr (Or.inr ⟨x, Sym2.eq_swap⟩)
        · rintro (hEq | hEq | ⟨j, hEq⟩)
          · rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rcases Sym2.eq_iff.1 hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · exact Sum.inl.inj h1
      · exact False.elim he
  have htri_ne : sunletTriEdge k i ≠ sunletTriEdge k (i + 2) := by
    intro hEq
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val hEq)
    rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  have htri1_notMem : sunletTriEdge k i ∉ E_leaf := by
    simp only [E_leaf, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hEq
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val hEq)
    rcases h' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  have htri2_notMem : sunletTriEdge k (i + 2) ∉ E_leaf := by
    simp only [E_leaf, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hEq
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val hEq)
    rcases h' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  have hleaf_inj : Function.Injective (fun j : Fin k => sunletLeafEdge k i j) := by
    intro j₁ j₂ hEq
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val hEq)
    rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
    · simpa using h2
    · cases h1
  rw [hinc, Finset.sum_insert (by simp [htri_ne, htri1_notMem]),
    Finset.sum_insert htri2_notMem, Finset.sum_image (fun _ _ _ _ h => hleaf_inj h)]
  omega

/-- Lower bound: for every $k \ge 3$, every local antimagic total labeling of $G_k$
induces at least $4$ distinct vertex weights. -/
theorem sunlet_four_le_numColors {k : ℕ} (hk : 3 ≤ k)
    (h : TotalLabeling (sunletGraph k)) (hlat : h.IsLocalAntimagicTotal) :
    4 ≤ h.numColors := by
  by_contra hlt
  have hle3 : h.numColors ≤ 3 := by omega
  -- The three triangle hub weights are pairwise distinct.
  have h01 : h.weight (Sum.inl 0) ≠ h.weight (Sum.inl 1) := hlat _ _ (show (0 : Fin 3) ≠ 1 by decide)
  have h12 : h.weight (Sum.inl 1) ≠ h.weight (Sum.inl 2) := hlat _ _ (show (1 : Fin 3) ≠ 2 by decide)
  have h02 : h.weight (Sum.inl 0) ≠ h.weight (Sum.inl 2) := hlat _ _ (show (0 : Fin 3) ≠ 2 by decide)
  -- Order the three hub vertices a, b, c so that w(a) < w(b) < w(c).
  have hord : ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      h.weight (Sum.inl a) < h.weight (Sum.inl b) ∧
      h.weight (Sum.inl b) < h.weight (Sum.inl c) := by
    rcases lt_or_gt_of_ne h01 with h01' | h10'
    · rcases lt_or_gt_of_ne h12 with h12' | h21'
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h01', h12'⟩
      · rcases lt_or_gt_of_ne h02 with h02' | h20'
        · exact ⟨0, 2, 1, by decide, by decide, by decide, h02', h21'⟩
        · exact ⟨2, 0, 1, by decide, by decide, by decide, h20', h01'⟩
    · rcases lt_or_gt_of_ne h02 with h02' | h20'
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h10', h02'⟩
      · rcases lt_or_gt_of_ne h12 with h12' | h21'
        · exact ⟨1, 2, 0, by decide, by decide, by decide, h12', h20'⟩
        · exact ⟨2, 1, 0, by decide, by decide, by decide, h21', h10'⟩
  rcases hord with ⟨a, b, c, hab, hbc, hac, hwab, hwbc⟩
  -- Since numColors ≤ 3, the 3 hub weights exhaust all vertex weights.
  let W3 : Finset ℕ := {h.weight (Sum.inl a), h.weight (Sum.inl b), h.weight (Sum.inl c)}
  have hW3_card : W3.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · omega
    · simp; omega
  have hW3_sub : W3 ⊆ Finset.univ.image h.weight := by
    intro x hx
    simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hW_eq : Finset.univ.image h.weight = W3 :=
    (Finset.eq_of_subset_of_card_le hW3_sub (by rw [hW3_card]; exact hle3)).symm
  -- Every leaf attached to hub a has weight ≠ w(a), hence weight ≥ w(b).
  have hleaf_ge : ∀ j : Fin k, h.weight (Sum.inl b) ≤ h.weight (Sum.inr (a, j)) := by
    intro j
    have hmem : h.weight (Sum.inr (a, j)) ∈ W3 := by
      rw [← hW_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hne : h.weight (Sum.inr (a, j)) ≠ h.weight (Sum.inl a) :=
      (hlat (Sum.inl a) (Sum.inr (a, j)) rfl).symm
    simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  -- Define the disjoint sets E_a, V_a, and R in V ⊕ E.
  let E_a : Finset (SunletVert k ⊕ (sunletGraph k).edgeSet) :=
    Finset.univ.image fun j : Fin k => Sum.inr (sunletLeafEdge k a j)
  let V_a : Finset (SunletVert k ⊕ (sunletGraph k).edgeSet) :=
    Finset.univ.image fun j : Fin k => Sum.inl (Sum.inr (a, j))
  let E_b : Finset (SunletVert k ⊕ (sunletGraph k).edgeSet) :=
    Finset.univ.image fun j : Fin k => Sum.inr (sunletLeafEdge k b j)
  let T_all : Finset (SunletVert k ⊕ (sunletGraph k).edgeSet) :=
    Finset.univ.image fun i : Fin 3 => Sum.inr (sunletTriEdge k i)
  let R : Finset (SunletVert k ⊕ (sunletGraph k).edgeSet) :=
    insert (Sum.inl (Sum.inl a)) (insert (Sum.inl (Sum.inl b)) (T_all ∪ E_b))
  have hinj_leafE : ∀ x : Fin 3,
      Function.Injective (fun j : Fin k => (Sum.inr (sunletLeafEdge k x j) :
        SunletVert k ⊕ (sunletGraph k).edgeSet)) := by
    intro x j₁ j₂ hEq
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val (Sum.inr.inj hEq))
    rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
    · simpa using h2
    · cases h1
  have hinj_leafV :
      Function.Injective (fun j : Fin k => (Sum.inl (Sum.inr (a, j)) :
        SunletVert k ⊕ (sunletGraph k).edgeSet)) := by
    intro j₁ j₂ hEq; simpa using hEq
  have hinj_tri :
      Function.Injective (fun i : Fin 3 => (Sum.inr (sunletTriEdge k i) :
        SunletVert k ⊕ (sunletGraph k).edgeSet)) := by
    intro i₁ i₂ hEq
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val (Sum.inr.inj hEq))
    rcases fin3_cases i₁ with rfl | rfl | rfl <;>
    rcases fin3_cases i₂ with rfl | rfl | rfl <;>
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2 ⊢
  have hEa_card : E_a.card = k := by
    rw [Finset.card_image_of_injective _ (hinj_leafE a), Finset.card_fin]
  have hVa_card : V_a.card = k := by
    rw [Finset.card_image_of_injective _ hinj_leafV, Finset.card_fin]
  have hEb_card : E_b.card = k := by
    rw [Finset.card_image_of_injective _ (hinj_leafE b), Finset.card_fin]
  have hTall_card : T_all.card = 3 := by
    rw [Finset.card_image_of_injective _ hinj_tri, Finset.card_fin]
  have hdisj_TEb : Disjoint T_all E_b := by
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    rcases Finset.mem_image.1 hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨j, _, hEq⟩
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val (Sum.inr.inj hEq))
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  have hdisj_EaEb : Disjoint E_a E_b := by
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    rcases Finset.mem_image.1 hx1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨j₂, _, hEq⟩
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val (Sum.inr.inj hEq))
    rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab (Sum.inl.inj h1).symm
    · cases h1
  have hdisj_EaT : Disjoint E_a T_all := by
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    rcases Finset.mem_image.1 hx1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨i, _, hEq⟩
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val (Sum.inr.inj hEq))
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  have hdisj_EaR : Disjoint E_a R := by
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    rcases Finset.mem_image.1 hx1 with ⟨j, _, rfl⟩
    simp only [R, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or] at hx2
    rcases hx2 with hT | hEb
    · exact Finset.disjoint_left.1 hdisj_EaT (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hT
    · exact Finset.disjoint_left.1 hdisj_EaEb (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hEb
  have hR_card : R.card = k + 5 := by
    have h1 : Sum.inl (Sum.inl a) ∉ insert (Sum.inl (Sum.inl b)) (T_all ∪ E_b) := by
      simp [T_all, E_b, hab]
    have h2 : Sum.inl (Sum.inl b) ∉ T_all ∪ E_b := by
      simp [T_all, E_b]
    rw [show R = insert (Sum.inl (Sum.inl a)) (insert (Sum.inl (Sum.inl b)) (T_all ∪ E_b)) from rfl,
      Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_union_of_disjoint hdisj_TEb, hTall_card, hEb_card]
    omega
  -- Identify the shared triangle edge between a and b, and the sum of the 4 triangle edge terms.
  have htri_sum : ∃ e_ab : (sunletGraph k).edgeSet,
      h.val (Sum.inr (sunletTriEdge k a)) + h.val (Sum.inr (sunletTriEdge k (a + 2))) +
        (h.val (Sum.inr (sunletTriEdge k b)) + h.val (Sum.inr (sunletTriEdge k (b + 2)))) =
        (∑ x ∈ T_all, h.val x) + h.val (Sum.inr e_ab) := by
    have hTall_sum : ∑ x ∈ T_all, h.val x =
        h.val (Sum.inr (sunletTriEdge k 0)) +
          h.val (Sum.inr (sunletTriEdge k 1)) +
          h.val (Sum.inr (sunletTriEdge k 2)) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj_tri h), Fin.sum_univ_three]
    rw [hTall_sum]
    have h02' : (0 : Fin 3) + 2 = 2 := rfl
    have h12' : (1 : Fin 3) + 2 = 0 := rfl
    have h22' : (2 : Fin 3) + 2 = 1 := rfl
    rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact ⟨sunletTriEdge k 0, by rw [h02', h12']; omega⟩
    · exact ⟨sunletTriEdge k 2, by rw [h02', h22']; omega⟩
    · exact ⟨sunletTriEdge k 0, by rw [h12', h02']; omega⟩
    · exact absurd rfl hab
    · exact ⟨sunletTriEdge k 1, by rw [h12', h22']; omega⟩
    · exact ⟨sunletTriEdge k 2, by rw [h22', h02']; omega⟩
    · exact ⟨sunletTriEdge k 1, by rw [h22', h12']; omega⟩
    · exact absurd rfl hab
  rcases htri_sum with ⟨e_ab, htri_eq⟩
  -- Express w(a) + w(b) and ∑ j, w(leaf a j) in terms of sums over E_a, V_a, R.
  have hsum_R : ∑ x ∈ R, h.val x =
      h.val (Sum.inl (Sum.inl a)) + h.val (Sum.inl (Sum.inl b)) +
        (∑ x ∈ T_all, h.val x) + ∑ x ∈ E_b, h.val x := by
    have h1 : Sum.inl (Sum.inl a) ∉ insert (Sum.inl (Sum.inl b)) (T_all ∪ E_b) := by
      simp [T_all, E_b, hab]
    have h2 : Sum.inl (Sum.inl b) ∉ T_all ∪ E_b := by
      simp [T_all, E_b]
    rw [show R = insert (Sum.inl (Sum.inl a)) (insert (Sum.inl (Sum.inl b)) (T_all ∪ E_b)) from rfl,
      Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_union hdisj_TEb]
    omega
  have hsum_Ea : ∑ x ∈ E_a, h.val x = ∑ j : Fin k, h.val (Sum.inr (sunletLeafEdge k a j)) :=
    Finset.sum_image (fun _ _ _ _ h => hinj_leafE a h)
  have hsum_Eb : ∑ x ∈ E_b, h.val x = ∑ j : Fin k, h.val (Sum.inr (sunletLeafEdge k b j)) :=
    Finset.sum_image (fun _ _ _ _ h => hinj_leafE b h)
  have hsum_Va : ∑ x ∈ V_a, h.val x = ∑ j : Fin k, h.val (Sum.inl (Sum.inr (a, j))) :=
    Finset.sum_image (fun _ _ _ _ h => hinj_leafV h)
  have hwab_sum : h.weight (Sum.inl a) + h.weight (Sum.inl b) =
      ∑ x ∈ E_a, h.val x + ∑ x ∈ R, h.val x + h.val (Sum.inr e_ab) := by
    rw [sunlet_weight_hub h a, sunlet_weight_hub h b, hsum_R, hsum_Ea, hsum_Eb]
    omega
  have hleaf_sum : k * h.weight (Sum.inl b) ≤
      ∑ x ∈ E_a, h.val x + ∑ x ∈ V_a, h.val x := by
    calc k * h.weight (Sum.inl b)
        = ∑ _j : Fin k, h.weight (Sum.inl b) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin k, h.weight (Sum.inr (a, j)) := Finset.sum_le_sum fun j _ => hleaf_ge j
      _ = ∑ j : Fin k, (h.val (Sum.inl (Sum.inr (a, j))) + h.val (Sum.inr (sunletLeafEdge k a j))) :=
          Finset.sum_congr rfl fun j _ => sunlet_weight_leaf h a j
      _ = ∑ x ∈ E_a, h.val x + ∑ x ∈ V_a, h.val x := by
          rw [Finset.sum_add_distrib, ← hsum_Va, ← hsum_Ea]; omega
  -- Apply the universal bounds to E_a ∪ R, R, and V_a.
  have hEaR_ge : (2 * k + 5) * (2 * k + 6) ≤ 2 * (∑ x ∈ E_a, h.val x + ∑ x ∈ R, h.val x) := by
    have hge := two_mul_sum_val_ge h (E_a ∪ R)
    rw [Finset.card_union_of_disjoint hdisj_EaR, Finset.sum_union hdisj_EaR,
      hEa_card, hR_card] at hge
    have h1 : k + (k + 5) = 2 * k + 5 := by omega
    rw [h1] at hge
    exact hge
  have hR_ge : (k + 5) * (k + 6) ≤ 2 * ∑ x ∈ R, h.val x := by
    have hge := two_mul_sum_val_ge h R
    rwa [hR_card] at hge
  have hVa_le : 2 * ∑ x ∈ V_a, h.val x ≤ k * (11 * k + 13) := by
    have hle := two_mul_sum_val_le h V_a
    rw [hVa_card, card_sunletVert, card_sunletEdges] at hle
    have h1 : 2 * (3 + 3 * k + (3 + 3 * k)) + 1 - k = 11 * k + 13 := by omega
    rwa [h1] at hle
  have he_ab_pos : 1 ≤ h.val (Sum.inr e_ab) := h.one_le_val _
  -- Lower bound on 2 * w(b) from w(a) + w(b) ≤ 2 * w(b) - 1.
  have hwb_lower : 2 * k ^ 2 + 11 * k + 17 ≤ 2 * h.weight (Sum.inl b) := by
    have h1 : (2 * k + 5) * (2 * k + 6) + 2 ≤ 2 * (h.weight (Sum.inl a) + h.weight (Sum.inl b)) := by
      rw [hwab_sum]; omega
    have h2 : 4 * h.weight (Sum.inl b) ≥ 2 * (h.weight (Sum.inl a) + h.weight (Sum.inl b)) + 2 := by
      omega
    nlinarith
  -- Eliminate ∑ x ∈ E_a, h.val x to reach a contradiction for every k ≥ 3.
  have helim : (k - 2) * (2 * h.weight (Sum.inl b)) + 2 + 2 * ∑ x ∈ R, h.val x +
      2 * h.val (Sum.inr e_ab) ≤ 2 * ∑ x ∈ V_a, h.val x := by
    have hstep1 : 2 * (k * h.weight (Sum.inl b)) ≤
        2 * ∑ x ∈ E_a, h.val x + 2 * ∑ x ∈ V_a, h.val x := by omega
    have hstep2 : 2 * ∑ x ∈ E_a, h.val x + 2 * ∑ x ∈ R, h.val x + 2 * h.val (Sum.inr e_ab) + 2 ≤
        4 * h.weight (Sum.inl b) := by omega
    have hmul : (k - 2) * (2 * h.weight (Sum.inl b)) + 4 * h.weight (Sum.inl b) =
        2 * (k * h.weight (Sum.inl b)) := by
      zify [show 2 ≤ k by omega]; ring
    omega
  have hprod : (k - 2) * (2 * k ^ 2 + 11 * k + 17) ≤ (k - 2) * (2 * h.weight (Sum.inl b)) :=
    Nat.mul_le_mul_left (k - 2) hwb_lower
  have hfinal : (k - 2) * (2 * k ^ 2 + 11 * k + 17) + (k + 5) * (k + 6) + 4 ≤
      k * (11 * k + 13) := by omega
  zify [show 2 ≤ k by omega] at hfinal
  nlinarith

/-- Explicit local antimagic total 4-coloring of `sunletGraph k` ($k \ge 1$). -/
noncomputable def sunletFourLabeling (k : ℕ) : TotalLabeling (sunletGraph k) where
  label :=
    let toF : SunletVert k ⊕ SunletVert k → Fin (Fintype.card (SunletVert k) + (sunletGraph k).edgeFinset.card) :=
      fun x =>
        match x with
        | Sum.inl (Sum.inl i) =>
          ⟨3 * k + i.val, by rw [card_sunletVert, card_sunletEdges]; omega⟩
        | Sum.inl (Sum.inr (i, j)) =>
          ⟨6 * k + 5 - (i.val * k + j.val), by rw [card_sunletVert, card_sunletEdges]; omega⟩
        | Sum.inr (Sum.inl i) =>
          ⟨3 * k + 3 + i.val, by rw [card_sunletVert, card_sunletEdges]; omega⟩
        | Sum.inr (Sum.inr (i, j)) =>
          ⟨i.val * k + j.val, by
            rw [card_sunletVert, card_sunletEdges]
            have : i.val * k + j.val < 3 * k := by
              have hi : i.val ≤ 2 := by omega
              have hj : j.val < k := j.isLt
              nlinarith
            omega⟩
    have htoF_inj : Function.Injective toF := by
      intro x y hxy
      have hv := congrArg Fin.val hxy
      rcases x with (ix | ⟨ix, jx⟩) | (ix | ⟨ix, jx⟩) <;>
      rcases y with (iy | ⟨iy, jy⟩) | (iy | ⟨iy, jy⟩) <;>
      dsimp only [toF] at hv
      · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by omega))
      · exfalso
        have : iy.val * k + jy.val < 3 * k := by nlinarith [iy.isLt, jy.isLt]
        omega
      · exfalso; omega
      · exfalso
        have : iy.val * k + jy.val < 3 * k := by nlinarith [iy.isLt, jy.isLt]
        omega
      · exfalso
        have : ix.val * k + jx.val < 3 * k := by nlinarith [ix.isLt, jx.isLt]
        omega
      · have h1 : ix.val * k + jx.val < 3 * k := by nlinarith [ix.isLt, jx.isLt]
        have h2 : iy.val * k + jy.val < 3 * k := by nlinarith [iy.isLt, jy.isLt]
        have heq : ix.val * k + jx.val = iy.val * k + jy.val := by omega
        have hi : ix.val = iy.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [jx.isLt, jy.isLt]
        have hj : jx.val = jy.val := by rw [hi] at heq; omega
        exact congrArg (Sum.inl ∘ Sum.inr) (Prod.ext (Fin.ext hi) (Fin.ext hj))
      · exfalso
        have : ix.val * k + jx.val < 3 * k := by nlinarith [ix.isLt, jx.isLt]
        omega
      · exfalso
        have : ix.val * k + jx.val < 3 * k := by nlinarith [ix.isLt, jx.isLt]
        have : iy.val * k + jy.val < 3 * k := by nlinarith [iy.isLt, jy.isLt]
        omega
      · exfalso; omega
      · exfalso
        have : iy.val * k + jy.val < 3 * k := by nlinarith [iy.isLt, jy.isLt]
        omega
      · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
      · exfalso
        have : iy.val * k + jy.val < 3 * k := by nlinarith [iy.isLt, jy.isLt]
        omega
      · exfalso
        have : ix.val * k + jx.val < 3 * k := by nlinarith [ix.isLt, jx.isLt]
        omega
      · exfalso
        have : ix.val * k + jx.val < 3 * k := by nlinarith [ix.isLt, jx.isLt]
        have : iy.val * k + jy.val < 3 * k := by nlinarith [iy.isLt, jy.isLt]
        omega
      · exfalso
        have : ix.val * k + jx.val < 3 * k := by nlinarith [ix.isLt, jx.isLt]
        omega
      · have heq : ix.val * k + jx.val = iy.val * k + jy.val := hv
        have hi : ix.val = iy.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [jx.isLt, jy.isLt]
        have hj : jx.val = jy.val := by rw [hi] at heq; omega
        exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext (Fin.ext hi) (Fin.ext hj))
    have hcard : Fintype.card (SunletVert k ⊕ SunletVert k) =
        Fintype.card (Fin (Fintype.card (SunletVert k) + (sunletGraph k).edgeFinset.card)) := by
      rw [Fintype.card_sum, Fintype.card_fin, card_sunletVert, card_sunletEdges]
    have eMid : SunletVert k ⊕ SunletVert k ≃
        Fin (Fintype.card (SunletVert k) + (sunletGraph k).edgeFinset.card) :=
      Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).2 ⟨htoF_inj, hcard⟩)
    (Equiv.sumCongr (Equiv.refl (SunletVert k)) (sunletEdgeEquiv k).symm).trans eMid

lemma sunletFourLabeling_val_hub (k : ℕ) (i : Fin 3) :
    (sunletFourLabeling k).val (Sum.inl (Sum.inl i)) = 3 * k + i.val + 1 := rfl

lemma sunletFourLabeling_val_leaf (k : ℕ) (i : Fin 3) (j : Fin k) :
    (sunletFourLabeling k).val (Sum.inl (Sum.inr (i, j))) = 6 * k + 6 - (i.val * k + j.val) := by
  have h1 : i.val * k + j.val < 3 * k := by nlinarith [i.isLt, j.isLt]
  simp only [TotalLabeling.val, sunletFourLabeling, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.refl_apply, Equiv.ofBijective_apply]
  omega

lemma sunletFourLabeling_val_triEdge (k : ℕ) (i : Fin 3) :
    (sunletFourLabeling k).val (Sum.inr (sunletTriEdge k i)) = 3 * k + 4 + i.val := by
  have hinv : (sunletEdgeEquiv k).symm (sunletTriEdge k i) = Sum.inl i :=
    (sunletEdgeEquiv k).left_inv (Sum.inl i)
  simp only [TotalLabeling.val, sunletFourLabeling, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inr, hinv, Equiv.ofBijective_apply]
  omega

lemma sunletFourLabeling_val_leafEdge (k : ℕ) (i : Fin 3) (j : Fin k) :
    (sunletFourLabeling k).val (Sum.inr (sunletLeafEdge k i j)) = i.val * k + j.val + 1 := by
  have hinv : (sunletEdgeEquiv k).symm (sunletLeafEdge k i j) = Sum.inr (i, j) :=
    (sunletEdgeEquiv k).left_inv (Sum.inr (i, j))
  simp only [TotalLabeling.val, sunletFourLabeling, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inr, hinv, Equiv.ofBijective_apply]

lemma sunletFourLabeling_valid {k : ℕ} (hk : 1 ≤ k) :
    (sunletFourLabeling k).IsLocalAntimagicTotal ∧ (sunletFourLabeling k).numColors ≤ 4 := by
  set h := sunletFourLabeling k
  have hleaf_w : ∀ (i : Fin 3) (j : Fin k), h.weight (Sum.inr (i, j)) = 6 * k + 7 := by
    intro i j
    rw [sunlet_weight_leaf, sunletFourLabeling_val_leaf, sunletFourLabeling_val_leafEdge]
    have hlt : i.val * k + j.val < 3 * k := by nlinarith [i.isLt, j.isLt]
    omega
  have hsum_j : ∀ i : Fin 3,
      ∑ j : Fin k, h.val (Sum.inr (sunletLeafEdge k i j)) =
        i.val * k ^ 2 + ∑ j : Fin k, (j.val + 1) := by
    intro i
    have hterm : ∀ j : Fin k, h.val (Sum.inr (sunletLeafEdge k i j)) = i.val * k + (j.val + 1) := by
      intro j; rw [sunletFourLabeling_val_leafEdge]; omega
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, smul_eq_mul]
    ring
  have hsum_pos : 1 ≤ ∑ j : Fin k, (j.val + 1) := by
    have h1 : ∑ _j : Fin k, 1 ≤ ∑ j : Fin k, (j.val + 1) :=
      Finset.sum_le_sum fun j _ => by omega
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have hw0 : h.weight (Sum.inl 0) = 9 * k + 11 + ∑ j : Fin k, (j.val + 1) := by
    rw [sunlet_weight_hub, sunletFourLabeling_val_hub, sunletFourLabeling_val_triEdge,
      sunletFourLabeling_val_triEdge, hsum_j]
    norm_num; omega
  have hw1 : h.weight (Sum.inl 1) = 9 * k + 11 + k ^ 2 + ∑ j : Fin k, (j.val + 1) := by
    rw [sunlet_weight_hub, sunletFourLabeling_val_hub, sunletFourLabeling_val_triEdge,
      sunletFourLabeling_val_triEdge, hsum_j]
    norm_num; omega
  have hw2 : h.weight (Sum.inl 2) = 9 * k + 14 + 2 * k ^ 2 + ∑ j : Fin k, (j.val + 1) := by
    rw [sunlet_weight_hub, sunletFourLabeling_val_hub, sunletFourLabeling_val_triEdge,
      sunletFourLabeling_val_triEdge, hsum_j]
    norm_num; omega
  have hlt0 : 6 * k + 7 < h.weight (Sum.inl 0) := by omega
  have hlt1 : h.weight (Sum.inl 0) < h.weight (Sum.inl 1) := by nlinarith
  have hlt2 : h.weight (Sum.inl 1) < h.weight (Sum.inl 2) := by nlinarith
  refine ⟨?_, ?_⟩
  · intro u v huv
    rcases u with i | ⟨i, a⟩ <;> rcases v with j | ⟨j, b⟩
    · rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;> simp_all <;> omega
    · rw [hleaf_w]
      rcases fin3_cases i with rfl | rfl | rfl <;> omega
    · rw [hleaf_w]
      rcases fin3_cases j with rfl | rfl | rfl <;> omega
    · exact False.elim huv
  · have hsub : Finset.univ.image h.weight ⊆
        {6 * k + 7, h.weight (Sum.inl 0), h.weight (Sum.inl 1), h.weight (Sum.inl 2)} := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨u, _, rfl⟩
      rcases u with i | ⟨i, j⟩
      · rcases fin3_cases i with rfl | rfl | rfl <;> simp
      · rw [hleaf_w]; simp
    calc h.numColors ≤ ({6 * k + 7, h.weight (Sum.inl 0), h.weight (Sum.inl 1),
          h.weight (Sum.inl 2)} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 4 := by
        exact le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
            (Nat.add_le_add_right (Finset.card_le_two) 1)) 1)

/-- **Exact value for the generalized sunlet family**: for every $k \ge 3$,
$G_k = C_3 \odot \overline{K_k}$ is a connected unicyclic tripartite graph with
$\chi_{lat}(G_k) = 4$. -/
theorem sunlet_chiLat_eq_four {k : ℕ} (hk : 3 ≤ k) :
    chiLat (sunletGraph k) = 4 := by
  have hvalid := sunletFourLabeling_valid (show 1 ≤ k by omega)
  have hne : {c : ℕ | ∃ h : TotalLabeling (sunletGraph k),
      h.IsLocalAntimagicTotal ∧ h.numColors = c}.Nonempty :=
    ⟨(sunletFourLabeling k).numColors, sunletFourLabeling k, hvalid.1, rfl⟩
  apply le_antisymm
  · exact le_trans (Nat.sInf_le ⟨sunletFourLabeling k, hvalid.1, rfl⟩) hvalid.2
  · exact le_csInf hne fun c ⟨h, hlat, hc⟩ => hc ▸ sunlet_four_le_numColors hk h hlat

/-- **Concrete 12-vertex disproof of Conjecture 3.1 of Lau (arXiv:2612.16288v1)**:
`sunletGraph 3` has order $12$ and size $12$, is connected, unicyclic, and tripartite
($\chi = 3$), yet satisfies $\chi_{lat}(G_3) = 4 \ne 3$. -/
theorem conjecture_3_1_false_order_12 :
    Fintype.card (SunletVert 3) = 12 ∧
    IsConnectedUnicyclicTripartite (sunletGraph 3) ∧
    chiLat (sunletGraph 3) = 4 :=
  ⟨by rw [card_sunletVert], sunletGraph_isConnectedUnicyclicTripartite 3,
    sunlet_chiLat_eq_four (by decide)⟩

/-! ### Part 3: Unboundedness of $\chi_{lat}$ on connected unicyclic tripartite graphs -/

lemma card_towerVert (r : ℕ) :
    Fintype.card (TowerVert r) = 3 + r + ∑ i : Fin r, towerDeg r i := by
  simp [TowerVert]
  omega

/-- Triangle edge `s(u_a, u_{a+1})` of `towerGraph r`. -/
def towerTriEdge (r : ℕ) (a : Fin 3) : (towerGraph r).edgeSet :=
  ⟨s(Sum.inl a, Sum.inl (a + 1)), by
    change a ≠ a + 1
    rcases fin3_cases a with rfl | rfl | rfl <;> decide⟩

/-- Spine edge leading into hub `v_i`: `s(u_2, v_0)` if `i = 0`, else `s(v_{i-1}, v_i)`. -/
def towerSpineEdge (r : ℕ) (i : Fin r) : (towerGraph r).edgeSet :=
  if h0 : i.val = 0 then
    ⟨s(Sum.inl 2, Sum.inr (Sum.inl i)), by
      change (2 : Fin 3) = 2 ∧ i.val = 0
      exact ⟨rfl, h0⟩⟩
  else
    ⟨s(Sum.inr (Sum.inl ⟨i.val - 1, by omega⟩), Sum.inr (Sum.inl i)), by
      change (i.val - 1) + 1 = i.val ∨ i.val + 1 = i.val - 1
      left; omega⟩

/-- Pendant leaf edge `s(v_i, leaf ⟨i, j⟩)` of `towerGraph r`. -/
def towerLeafEdge (r : ℕ) (p : Σ i : Fin r, Fin (towerDeg r i)) : (towerGraph r).edgeSet :=
  ⟨s(Sum.inr (Sum.inl p.1), Sum.inr (Sum.inr p)), by
    change p.1 = p.1
    rfl⟩

/-- Explicit bijection `TowerVert r ≃ (towerGraph r).edgeSet`. -/
def towerEdgeEquiv (r : ℕ) : TowerVert r ≃ (towerGraph r).edgeSet where
  toFun
    | Sum.inl a => towerTriEdge r a
    | Sum.inr (Sum.inl i) => towerSpineEdge r i
    | Sum.inr (Sum.inr p) => towerLeafEdge r p
  invFun e := by
    refine Sym2.lift ⟨fun u v => ?_, ?_⟩ e.1
    · exact match u, v with
        | Sum.inl a, Sum.inl b =>
          if a + 1 = b then Sum.inl a else Sum.inl b
        | Sum.inl _, Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inl i), Sum.inl _ => Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) =>
          if i.val < j.val then Sum.inr (Sum.inl j) else Sum.inr (Sum.inl i)
        | Sum.inr (Sum.inl _), Sum.inr (Sum.inr p) => Sum.inr (Sum.inr p)
        | Sum.inr (Sum.inr p), Sum.inr (Sum.inl _) => Sum.inr (Sum.inr p)
        | _, _ => Sum.inl 0
    · intro u v
      rcases u with a | i | p <;> rcases v with b | j | q
      · rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl <;> rfl
      · rfl
      · rfl
      · rfl
      · dsimp only
        by_cases h1 : i.val < j.val
        · have h2 : ¬ j.val < i.val := by omega
          simp [h1, h2]
        · by_cases h2 : j.val < i.val
          · simp [h1, h2]
          · have hij : i = j := Fin.ext (by omega)
            subst hij; simp
      · rfl
      · rfl
      · rfl
      · rfl
  left_inv := by
    rintro (a | i | p)
    · rcases fin3_cases a with rfl | rfl | rfl <;> rfl
    · dsimp only [towerSpineEdge]
      split_ifs with h0
      · rfl
      · rw [Sym2.lift_mk]
        dsimp only
        have hlt : i.val - 1 < i.val := by omega
        simp only [hlt, ↓reduceIte]
    · rfl
  right_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with a | i | p <;> rcases v with b | j | q
      · have hab : a ≠ b := he
        rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl
        · exact absurd rfl hab
        · rfl
        · apply Subtype.ext; exact Sym2.eq_swap
        · apply Subtype.ext; exact Sym2.eq_swap
        · exact absurd rfl hab
        · rfl
        · rfl
        · apply Subtype.ext; exact Sym2.eq_swap
        · exact absurd rfl hab
      · rcases he with ⟨rfl, hj0⟩
        apply Subtype.ext
        dsimp only [towerSpineEdge]
        simp [hj0]
      · exact False.elim he
      · rcases he with ⟨rfl, hi0⟩
        apply Subtype.ext
        dsimp only [towerSpineEdge]
        simp [hi0, Sym2.eq_swap]
      · have he' : i.val + 1 = j.val ∨ j.val + 1 = i.val := he
        rcases he' with h1 | h2
        · have hlt : i.val < j.val := by omega
          have hne : j.val ≠ 0 := by omega
          dsimp only
          rw [Sym2.lift_mk]
          dsimp only
          simp only [hlt, ↓reduceIte]
          apply Subtype.ext
          dsimp only [towerSpineEdge]
          simp only [hne, ↓reduceDIte]
          have hij : (⟨j.val - 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
          rw [hij]
        · have hlt : ¬ i.val < j.val := by omega
          have hne : i.val ≠ 0 := by omega
          dsimp only
          rw [Sym2.lift_mk]
          dsimp only
          simp only [hlt, ↓reduceIte]
          apply Subtype.ext
          dsimp only [towerSpineEdge]
          simp only [hne, ↓reduceDIte]
          have hij : (⟨i.val - 1, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
          rw [hij, Sym2.eq_swap]
      · change i = q.1 at he
        subst he; rfl
      · exact False.elim he
      · change j = p.1 at he
        subst he
        apply Subtype.ext; exact Sym2.eq_swap
      · exact False.elim he

lemma card_towerEdges (r : ℕ) :
    (towerGraph r).edgeFinset.card = 3 + r + ∑ i : Fin r, towerDeg r i := by
  rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (towerEdgeEquiv r), card_towerVert]

lemma towerGraph_isConnectedUnicyclicTripartite (r : ℕ) :
    IsConnectedUnicyclicTripartite (towerGraph r) := by
  let e₀ : Sym2 (TowerVert r) := s(Sum.inl 0, Sum.inl 1)
  have he₀ : e₀ ∈ (towerGraph r).edgeSet := by
    change (0 : Fin 3) ≠ 1
    decide
  let T := (towerGraph r).deleteEdges {e₀}
  have hT_conn : T.Connected := by
    refine ⟨fun u v => ?_⟩
    have h02 : T.Adj (Sum.inl 0) (Sum.inl 2) := by
      refine ⟨show (0 : Fin 3) ≠ 2 by decide, ?_⟩
      intro h
      rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj {e₀}).1 h).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp at h1 h2
    have h12 : T.Adj (Sum.inl 1) (Sum.inl 2) := by
      refine ⟨show (1 : Fin 3) ≠ 2 by decide, ?_⟩
      intro h
      rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj {e₀}).1 h).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp at h1 h2
    have hhub : ∀ (m : ℕ) (hm : m < r), T.Reachable (Sum.inr (Sum.inl ⟨m, hm⟩)) (Sum.inl 2) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hadj : T.Adj (Sum.inr (Sum.inl ⟨0, hm⟩)) (Sum.inl 2) := by
          refine ⟨⟨rfl, rfl⟩, ?_⟩
          intro h
          rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj {e₀}).1 h).1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            cases h1
        exact hadj.reachable
      | succ m ih =>
        intro hm
        have hadj : T.Adj (Sum.inr (Sum.inl ⟨m + 1, hm⟩)) (Sum.inr (Sum.inl ⟨m, by omega⟩)) := by
          refine ⟨Or.inr rfl, ?_⟩
          intro h
          rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj {e₀}).1 h).1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            cases h1
        exact hadj.reachable.trans (ih (by omega))
    have hto2 : ∀ w : TowerVert r, T.Reachable w (Sum.inl 2) := by
      rintro (a | ⟨m, hm⟩ | ⟨⟨m, hm⟩, j⟩)
      · rcases fin3_cases a with rfl | rfl | rfl
        · exact h02.reachable
        · exact h12.reachable
        · exact Reachable.refl _
      · exact hhub m hm
      · have hleaf : T.Adj (Sum.inr (Sum.inr ⟨⟨m, hm⟩, j⟩)) (Sum.inr (Sum.inl ⟨m, hm⟩)) := by
          refine ⟨rfl, ?_⟩
          intro h
          rcases Sym2.eq_iff.1 ((SimpleGraph.fromEdgeSet_adj {e₀}).1 h).1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            cases h1
        exact hleaf.reachable.trans (hhub m hm)
    exact (hto2 u).trans (hto2 v).symm
  have hG_conn : (towerGraph r).Connected := hT_conn.mono (SimpleGraph.deleteEdges_le _)
  refine ⟨hG_conn, by rw [card_towerEdges, card_towerVert], ?_, ?_⟩
  · refine ⟨e₀, he₀, ?_⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT_conn, ?_⟩
    classical
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    have hdel : T.edgeFinset = (towerGraph r).edgeFinset.erase e₀ := by
      ext e
      simp [T, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
    have he₀_mem : e₀ ∈ (towerGraph r).edgeFinset := SimpleGraph.mem_edgeFinset.2 he₀
    rw [hdel, Finset.card_erase_of_mem he₀_mem, card_towerEdges, card_towerVert]
    omega
  · rw [show (3 : ℕ∞) = ((2 : ℕ) : ℕ∞) + 1 by rfl,
      SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
    refine ⟨?_, ?_⟩
    · refine ⟨SimpleGraph.Coloring.mk
        (fun u => match u with
          | Sum.inl a => a
          | Sum.inr (Sum.inl i) => if i.val % 2 = 0 then 0 else 1
          | Sum.inr (Sum.inr p) => if p.1.val % 2 = 0 then 1 else 0) ?_⟩
      intro u v huv
      rcases u with a | i | p <;> rcases v with b | j | q
      · exact huv
      · rcases huv with ⟨rfl, hj0⟩; simp [hj0]
      · exact False.elim huv
      · rcases huv with ⟨rfl, hi0⟩; simp [hi0]
      · rcases huv with h | h <;> dsimp only <;> split_ifs <;> simp_all <;> omega
      · change i = q.1 at huv; subst huv; dsimp only; split_ifs <;> decide
      · exact False.elim huv
      · change j = p.1 at huv; subst huv; dsimp only; split_ifs <;> decide
      · exact False.elim huv
    · rintro ⟨C⟩
      have h01 : C (Sum.inl 0) ≠ C (Sum.inl 1) := C.valid (show (0 : Fin 3) ≠ 1 by decide)
      have h12 : C (Sum.inl 1) ≠ C (Sum.inl 2) := C.valid (show (1 : Fin 3) ≠ 2 by decide)
      have h02 : C (Sum.inl 0) ≠ C (Sum.inl 2) := C.valid (show (0 : Fin 3) ≠ 2 by decide)
      omega

/-! ### Growth bounds for `towerDeg` and degree separation on `towerGraph r` -/

private lemma geom_sum_40 (M : ℕ) :
    39 * (∑ t ∈ Finset.range (M + 1), 40 ^ t) + 1 = 40 ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

private lemma two_mul_three_add_le_pow {r : ℕ} (hr : 1 ≤ r) :
    2 * (3 + r) ≤ 40 ^ (2 ^ r - 1) := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have h1 : 2 ^ m - 1 < 2 ^ (m + 1) - 1 := by
        have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ]; omega
      have hpow : 40 * 40 ^ (2 ^ m - 1) ≤ 40 ^ (2 ^ (m + 1) - 1) := by
        calc 40 * 40 ^ (2 ^ m - 1) = 40 ^ (2 ^ m - 1 + 1) := by rw [pow_succ']
          _ ≤ 40 ^ (2 ^ (m + 1) - 1) := Nat.pow_le_pow_right (by decide) h1
      omega

private lemma card_towerVert_lt_two_mul_max {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (TowerVert r) < 2 * 40 ^ (2 ^ r - 1) := by
  rw [card_towerVert]
  let iLast : Fin r := ⟨r - 1, by omega⟩
  have hlast_eq : towerDeg r iLast = 40 ^ (2 ^ r - 1) := by
    unfold towerDeg
    have h1 : r - (iLast.val + 1) = 0 := by dsimp only [iLast]; omega
    rw [h1, pow_zero]
  have hsplit : ∑ i : Fin r, towerDeg r i =
      towerDeg r iLast + ∑ i ∈ Finset.univ.erase iLast, towerDeg r i :=
    (Finset.add_sum_erase Finset.univ (towerDeg r) (Finset.mem_univ iLast)).symm
  rw [hsplit, hlast_eq]
  -- Bound ∑_{i ≠ iLast} towerDeg r i by ∑_{t < 2^r - 1} 40^t via the injective exponent map.
  let expMap : Fin r → ℕ := fun i => 2 ^ r - 2 ^ (r - (i.val + 1))
  have hexp_inj : Set.InjOn expMap (Finset.univ.erase iLast) := by
    intro i _ j _ hij
    dsimp only [expMap] at hij
    have hi_le : 2 ^ (r - (i.val + 1)) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have hj_le : 2 ^ (r - (j.val + 1)) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_eq : 2 ^ (r - (i.val + 1)) = 2 ^ (r - (j.val + 1)) := by omega
    have hsub_eq : r - (i.val + 1) = r - (j.val + 1) :=
      Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
    exact Fin.ext (by omega)
  have hexp_sub : (Finset.univ.erase iLast).image expMap ⊆ Finset.range (2 ^ r - 1) := by
    intro t ht
    rcases Finset.mem_image.1 ht with ⟨i, hi, rfl⟩
    have hne : i ≠ iLast := (Finset.mem_erase.1 hi).1
    have hilt : i.val + 1 < r := by
      have : i.val ≠ r - 1 := fun h => hne (Fin.ext h)
      omega
    have hge2 : 2 ≤ 2 ^ (r - (i.val + 1)) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r - (i.val + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 2 ^ (r - (i.val + 1)) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Finset.mem_range]
    dsimp only [expMap]
    omega
  have hsum_rest : 39 * (∑ i ∈ Finset.univ.erase iLast, towerDeg r i) < 40 ^ (2 ^ r - 1) := by
    have h1 : ∑ i ∈ Finset.univ.erase iLast, towerDeg r i =
        ∑ t ∈ (Finset.univ.erase iLast).image expMap, 40 ^ t :=
      (Finset.sum_image hexp_inj).symm
    have h2 : ∑ t ∈ (Finset.univ.erase iLast).image expMap, 40 ^ t ≤
        ∑ t ∈ Finset.range (2 ^ r - 1), 40 ^ t :=
      Finset.sum_le_sum_of_subset hexp_sub
    have hpow2 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    have hgeom : 39 * (∑ t ∈ Finset.range (2 ^ r - 1), 40 ^ t) + 1 = 40 ^ (2 ^ r - 1) := by
      have := geom_sum_40 (2 ^ r - 2)
      by_cases hr1 : r = 1
      · subst hr1; norm_num
      · have h2r : 2 ≤ 2 ^ r := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
        have hsub : 2 ^ r - 2 + 1 = 2 ^ r - 1 := by omega
        rwa [hsub] at this
    omega
  have h3r := two_mul_three_add_le_pow hr
  omega

/-- Degree upper bound for triangle vertices (`≤ 3`) and leaves (`≤ 1`) of `towerGraph r`. -/
lemma tower_card_inc_tri_le (r : ℕ) (a : Fin 3) :
    (incidentEdgeFinset (towerGraph r) (Sum.inl a)).card ≤ 3 := by
  let S : Finset (towerGraph r).edgeSet :=
    if h0 : 0 < r then
      {towerTriEdge r a, towerTriEdge r (a + 2), towerSpineEdge r ⟨0, h0⟩}
    else
      {towerTriEdge r a, towerTriEdge r (a + 2)}
  have hsub : incidentEdgeFinset (towerGraph r) (Sum.inl a) ⊆ S := by
    intro ⟨e, he⟩ hmem
    have ha_mem : Sum.inl a ∈ e := (Finset.mem_filter.1 hmem).2
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with x | i | p <;> rcases v with y | j | q
      · have hxy : x ≠ y := he
        have hor : a = x ∨ a = y := by simpa [Sym2.mem_iff] using ha_mem
        have htri : (⟨s(Sum.inl x, Sum.inl y), he⟩ : (towerGraph r).edgeSet) = towerTriEdge r a ∨
            (⟨s(Sum.inl x, Sum.inl y), he⟩ : (towerGraph r).edgeSet) = towerTriEdge r (a + 2) := by
          rcases hor with rfl | rfl
          · rcases fin3_cases a with rfl | rfl | rfl <;>
            rcases fin3_cases y with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact Or.inl rfl
            · exact Or.inr (Subtype.ext Sym2.eq_swap)
            · exact Or.inr (Subtype.ext Sym2.eq_swap)
            · exact absurd rfl hxy
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr (Subtype.ext Sym2.eq_swap)
            · exact absurd rfl hxy
          · rcases fin3_cases x with rfl | rfl | rfl <;>
            rcases fin3_cases a with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact Or.inr rfl
            · exact Or.inl (Subtype.ext Sym2.eq_swap)
            · exact Or.inl (Subtype.ext Sym2.eq_swap)
            · exact absurd rfl hxy
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (Subtype.ext Sym2.eq_swap)
            · exact absurd rfl hxy
        dsimp only [S]
        split_ifs
        · rcases htri with h | h <;> simp [h]
        · rcases htri with h | h <;> simp [h]
      · rcases he with ⟨rfl, hj0⟩
        have hr0 : 0 < r := j.pos
        have ha2 : a = 2 := by simpa [Sym2.mem_iff] using ha_mem
        subst ha2
        have hj_eq : j = ⟨0, hr0⟩ := Fin.ext hj0
        subst hj_eq
        dsimp only [S]
        simp only [hr0, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
        right; right
        apply Subtype.ext
        simp [towerSpineEdge]
      · exact False.elim he
      · rcases he with ⟨rfl, hi0⟩
        have hr0 : 0 < r := i.pos
        have ha2 : a = 2 := by simpa [Sym2.mem_iff] using ha_mem
        subst ha2
        have hi_eq : i = ⟨0, hr0⟩ := Fin.ext hi0
        subst hi_eq
        dsimp only [S]
        simp only [hr0, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
        right; right
        apply Subtype.ext
        simp [towerSpineEdge, Sym2.eq_swap]
      · exfalso; simp [Sym2.mem_iff] at ha_mem
      · exfalso; simp [Sym2.mem_iff] at ha_mem
      · exact False.elim he
      · exfalso; simp [Sym2.mem_iff] at ha_mem
      · exact False.elim he
  calc (incidentEdgeFinset (towerGraph r) (Sum.inl a)).card ≤ S.card := Finset.card_le_card hsub
    _ ≤ 3 := by
      dsimp only [S]
      split_ifs
      · exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
      · exact le_trans Finset.card_le_two (by decide)

lemma tower_card_inc_leaf_le (r : ℕ) (p : Σ i : Fin r, Fin (towerDeg r i)) :
    (incidentEdgeFinset (towerGraph r) (Sum.inr (Sum.inr p))).card ≤ 1 := by
  have hsub : incidentEdgeFinset (towerGraph r) (Sum.inr (Sum.inr p)) ⊆ {towerLeafEdge r p} := by
    intro ⟨e, he⟩ hmem
    have hp_mem : Sum.inr (Sum.inr p) ∈ e := (Finset.mem_filter.1 hmem).2
    rw [Finset.mem_singleton]
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with a | i | x <;> rcases v with b | j | y
      · simp [Sym2.mem_iff] at hp_mem
      · simp [Sym2.mem_iff] at hp_mem
      · exact False.elim he
      · simp [Sym2.mem_iff] at hp_mem
      · simp [Sym2.mem_iff] at hp_mem
      · change i = y.1 at he
        have hp : p = y := by simpa [Sym2.mem_iff] using hp_mem
        subst hp; subst he; rfl
      · exact False.elim he
      · change j = x.1 at he
        have hp : p = x := by simpa [Sym2.mem_iff] using hp_mem
        subst hp; subst he; exact Subtype.ext Sym2.eq_swap
      · exact False.elim he
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Degree lower and upper bounds for spine hub `v_i` of `towerGraph r`. -/
lemma tower_card_inc_hub_bounds (r : ℕ) (i : Fin r) :
    towerDeg r i ≤ (incidentEdgeFinset (towerGraph r) (Sum.inr (Sum.inl i))).card ∧
    (incidentEdgeFinset (towerGraph r) (Sum.inr (Sum.inl i))).card ≤ towerDeg r i + 2 := by
  let L : Finset (towerGraph r).edgeSet :=
    Finset.univ.image fun j : Fin (towerDeg r i) => towerLeafEdge r ⟨i, j⟩
  have hL_inj : Function.Injective (fun j : Fin (towerDeg r i) => towerLeafEdge r ⟨i, j⟩) := by
    intro j₁ j₂ hEq
    have h' := Sym2.eq_iff.1 (congrArg Subtype.val hEq)
    rcases h' with ⟨_, h2⟩ | ⟨h1, _⟩
    · have hp : (⟨i, j₁⟩ : Σ k : Fin r, Fin (towerDeg r k)) = ⟨i, j₂⟩ :=
        Sum.inr.inj (Sum.inr.inj h2)
      exact eq_of_heq (Sigma.mk.inj_iff.1 hp).2
    · cases h1
  have hL_card : L.card = towerDeg r i := by
    rw [Finset.card_image_of_injective _ hL_inj, Finset.card_fin]
  have hL_sub : L ⊆ incidentEdgeFinset (towerGraph r) (Sum.inr (Sum.inl i)) := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨j, _, rfl⟩
    simp [incidentEdgeFinset, towerLeafEdge]
  refine ⟨by rw [← hL_card]; exact Finset.card_le_card hL_sub, ?_⟩
  let S : Finset (towerGraph r).edgeSet :=
    if hnext : i.val + 1 < r then
      insert (towerSpineEdge r i) (insert (towerSpineEdge r ⟨i.val + 1, hnext⟩) L)
    else
      insert (towerSpineEdge r i) L
  have hsub : incidentEdgeFinset (towerGraph r) (Sum.inr (Sum.inl i)) ⊆ S := by
    intro ⟨e, he⟩ hmem
    have hi_mem : Sum.inr (Sum.inl i) ∈ e := (Finset.mem_filter.1 hmem).2
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with a | x | p <;> rcases v with b | y | q
      · simp [Sym2.mem_iff] at hi_mem
      · rcases he with ⟨rfl, hy0⟩
        have hiy : i = y := by simpa [Sym2.mem_iff] using hi_mem
        subst hiy
        have hEq : (⟨s(Sum.inl 2, Sum.inr (Sum.inl i)), ⟨rfl, hy0⟩⟩ : (towerGraph r).edgeSet) =
            towerSpineEdge r i := by
          apply Subtype.ext; simp [towerSpineEdge, hy0]
        dsimp only [S]; split_ifs <;> simp [hEq]
      · exact False.elim he
      · rcases he with ⟨rfl, hx0⟩
        have hix : i = x := by simpa [Sym2.mem_iff] using hi_mem
        subst hix
        have hEq : (⟨s(Sum.inr (Sum.inl i), Sum.inl 2), ⟨rfl, hx0⟩⟩ : (towerGraph r).edgeSet) =
            towerSpineEdge r i := by
          apply Subtype.ext; simp [towerSpineEdge, hx0, Sym2.eq_swap]
        dsimp only [S]; split_ifs <;> simp [hEq]
      · have hor : i = x ∨ i = y := by simpa [Sym2.mem_iff] using hi_mem
        rcases hor with rfl | rfl
        · rcases he with h1 | h2
          · have hnext : i.val + 1 < r := by omega
            have hy_eq : y = ⟨i.val + 1, hnext⟩ := Fin.ext h1.symm
            subst hy_eq
            have hEq : (⟨s(Sum.inr (Sum.inl i), Sum.inr (Sum.inl ⟨i.val + 1, hnext⟩)),
                Or.inl rfl⟩ : (towerGraph r).edgeSet) = towerSpineEdge r ⟨i.val + 1, hnext⟩ := by
              apply Subtype.ext
              dsimp only [towerSpineEdge]
              have hne : i.val + 1 ≠ 0 := by omega
              simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
            dsimp only [S]; simp [hnext, hEq]
          · have hne : i.val ≠ 0 := by omega
            have hlt : i.val - 1 < r := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
            have hy_eq : y = ⟨i.val - 1, hlt⟩ := Fin.ext (by dsimp only; omega)
            subst hy_eq
            have hEq : (⟨s(Sum.inr (Sum.inl i), Sum.inr (Sum.inl ⟨i.val - 1, hlt⟩)),
                Or.inr (by omega)⟩ : (towerGraph r).edgeSet) = towerSpineEdge r i := by
              apply Subtype.ext
              dsimp only [towerSpineEdge]
              simp only [hne, ↓reduceDIte, Sym2.eq_swap]
            dsimp only [S]; split_ifs <;> simp [hEq]
        · rcases he with h1 | h2
          · have hne : i.val ≠ 0 := by omega
            have hlt : i.val - 1 < r := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
            have hx_eq : x = ⟨i.val - 1, hlt⟩ := Fin.ext (by dsimp only; omega)
            subst hx_eq
            have hEq : (⟨s(Sum.inr (Sum.inl ⟨i.val - 1, hlt⟩), Sum.inr (Sum.inl i)),
                Or.inl (by omega)⟩ : (towerGraph r).edgeSet) = towerSpineEdge r i := by
              apply Subtype.ext
              dsimp only [towerSpineEdge]
              simp only [hne, ↓reduceDIte]
            dsimp only [S]; split_ifs <;> simp [hEq]
          · have hnext : i.val + 1 < r := by omega
            have hx_eq : x = ⟨i.val + 1, hnext⟩ := Fin.ext h2.symm
            subst hx_eq
            have hEq : (⟨s(Sum.inr (Sum.inl ⟨i.val + 1, hnext⟩), Sum.inr (Sum.inl i)),
                Or.inr rfl⟩ : (towerGraph r).edgeSet) = towerSpineEdge r ⟨i.val + 1, hnext⟩ := by
              apply Subtype.ext
              dsimp only [towerSpineEdge]
              have hne : i.val + 1 ≠ 0 := by omega
              simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
              exact Sym2.eq_swap
            dsimp only [S]; simp [hnext, hEq]
      · change x = q.1 at he
        have hix : i = x := by simpa [Sym2.mem_iff] using hi_mem
        subst hix
        have hLmem : (⟨s(Sum.inr (Sum.inl i), Sum.inr (Sum.inr q)), he⟩ :
            (towerGraph r).edgeSet) ∈ L := by
          rcases q with ⟨qi, qj⟩
          dsimp only at he
          subst he
          exact Finset.mem_image_of_mem _ (Finset.mem_univ qj)
        dsimp only [S]; split_ifs <;> simp [hLmem]
      · exact False.elim he
      · change y = p.1 at he
        have hiy : i = y := by simpa [Sym2.mem_iff] using hi_mem
        subst hiy
        have hLmem : (⟨s(Sum.inr (Sum.inr p), Sum.inr (Sum.inl i)), he⟩ :
            (towerGraph r).edgeSet) ∈ L := by
          rcases p with ⟨pi, pj⟩
          dsimp only at he
          subst he
          have hswap : (⟨s(Sum.inr (Sum.inr ⟨i, pj⟩), Sum.inr (Sum.inl i)), rfl⟩ :
              (towerGraph r).edgeSet) = towerLeafEdge r ⟨i, pj⟩ := Subtype.ext Sym2.eq_swap
          rw [hswap]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ pj)
        dsimp only [S]; split_ifs <;> simp [hLmem]
      · exact False.elim he
  calc (incidentEdgeFinset (towerGraph r) (Sum.inr (Sum.inl i))).card ≤ S.card :=
        Finset.card_le_card hsub
    _ ≤ towerDeg r i + 2 := by
      dsimp only [S]
      split_ifs
      · calc (insert _ (insert _ L)).card ≤ (insert _ L).card + 1 := Finset.card_insert_le _ _
          _ ≤ L.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = towerDeg r i + 2 := by rw [hL_card]
      · calc (insert _ L).card ≤ L.card + 1 := Finset.card_insert_le _ _
          _ ≤ towerDeg r i + 2 := by rw [hL_card]; omega

/-- Under *every* total bijection on `towerGraph r` ($r \ge 1$), every low-degree vertex
(triangle vertex or leaf) has weight strictly less than `v_0`. -/
lemma tower_weight_low_lt_hub0 {r : ℕ} (hr : 1 ≤ r) (h : TotalLabeling (towerGraph r))
    (u : TowerVert r) (hdeg : (incidentEdgeFinset (towerGraph r) u).card ≤ 3) :
    h.weight u < h.weight (Sum.inr (Sum.inl ⟨0, hr⟩)) := by
  have hN : Fintype.card (TowerVert r) + (towerGraph r).edgeFinset.card < 4 * 40 ^ (2 ^ r - 1) := by
    have hV := card_towerVert_lt_two_mul_max hr
    rw [card_towerEdges, ← card_towerVert]
    omega
  have hu_le : h.weight u ≤ 4 * (Fintype.card (TowerVert r) + (towerGraph r).edgeFinset.card) := by
    calc h.weight u ≤ ((incidentEdgeFinset (towerGraph r) u).card + 1) * _ := weight_upper_bound h u
      _ ≤ 4 * _ := Nat.mul_le_mul_right _ (by omega)
  have hv0_ge : (towerDeg r ⟨0, hr⟩) ^ 2 < 2 * h.weight (Sum.inr (Sum.inl ⟨0, hr⟩)) := by
    have hlow := weight_lower_bound h (Sum.inr (Sum.inl ⟨0, hr⟩))
    have hinc := (tower_card_inc_hub_bounds r ⟨0, hr⟩).1
    nlinarith
  have hsq : (towerDeg r ⟨0, hr⟩) ^ 2 = 40 * 40 ^ (2 ^ r - 1) := by
    unfold towerDeg
    rw [← pow_mul, ← pow_succ']
    congr 1
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hpos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
    dsimp only
    simp only [zero_add]
    omega
  omega

/-- Under *every* total bijection on `towerGraph r`, hub weights are strictly increasing
along the spine: $w_h(v_i) < w_h(v_{i+1})$. -/
lemma tower_weight_hub_lt_next {r : ℕ} (h : TotalLabeling (towerGraph r))
    (i : Fin r) (hnext : i.val + 1 < r) :
    h.weight (Sum.inr (Sum.inl i)) < h.weight (Sum.inr (Sum.inl ⟨i.val + 1, hnext⟩)) := by
  have hr : 1 ≤ r := by omega
  have hN : Fintype.card (TowerVert r) + (towerGraph r).edgeFinset.card < 4 * 40 ^ (2 ^ r - 1) := by
    have hV := card_towerVert_lt_two_mul_max hr
    rw [card_towerEdges, ← card_towerVert]
    omega
  have hdi_ge : 40 ≤ towerDeg r i := by
    unfold towerDeg
    have h1 : 1 ≤ 2 ^ r - 2 ^ (r - (i.val + 1)) := by
      have hlt : 2 ^ (r - (i.val + 1)) < 2 ^ r :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      omega
    calc 40 = 40 ^ 1 := by norm_num
      _ ≤ 40 ^ (2 ^ r - 2 ^ (r - (i.val + 1))) := Nat.pow_le_pow_right (by decide) h1
  have hvi_le : h.weight (Sum.inr (Sum.inl i)) ≤
      2 * towerDeg r i * (Fintype.card (TowerVert r) + (towerGraph r).edgeFinset.card) := by
    have hup := weight_upper_bound h (Sum.inr (Sum.inl i))
    have hinc := (tower_card_inc_hub_bounds r i).2
    have h3 : (incidentEdgeFinset (towerGraph r) (Sum.inr (Sum.inl i))).card + 1 ≤
        2 * towerDeg r i := by omega
    exact le_trans hup (Nat.mul_le_mul_right _ h3)
  have hvnext_ge : (towerDeg r ⟨i.val + 1, hnext⟩) ^ 2 <
      2 * h.weight (Sum.inr (Sum.inl ⟨i.val + 1, hnext⟩)) := by
    have hlow := weight_lower_bound h (Sum.inr (Sum.inl ⟨i.val + 1, hnext⟩))
    have hinc := (tower_card_inc_hub_bounds r ⟨i.val + 1, hnext⟩).1
    nlinarith
  have hsq : (towerDeg r ⟨i.val + 1, hnext⟩) ^ 2 = 40 * (towerDeg r i * 40 ^ (2 ^ r - 1)) := by
    unfold towerDeg
    rw [← pow_mul, ← pow_add, ← pow_succ']
    congr 1
    have h1 : 2 ^ (r - (i.val + 1)) = 2 * 2 ^ (r - (i.val + 2)) := by
      have heq : r - (i.val + 1) = (r - (i.val + 2)) + 1 := by omega
      rw [heq, pow_succ']
    have hle1 : 2 ^ (r - (i.val + 1)) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have hle2 : 2 ^ (r - (i.val + 2)) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
    dsimp only
    have h12 : i.val + 1 + 1 = i.val + 2 := by omega
    rw [h12]
    omega
  have hprod_lt : 2 * h.weight (Sum.inr (Sum.inl i)) <
      16 * (towerDeg r i * 40 ^ (2 ^ r - 1)) := by
    have h1 : 2 * h.weight (Sum.inr (Sum.inl i)) ≤
        4 * towerDeg r i * (Fintype.card (TowerVert r) + (towerGraph r).edgeFinset.card) := by
      linarith
    have h2 : 4 * towerDeg r i * (Fintype.card (TowerVert r) + (towerGraph r).edgeFinset.card) <
        4 * towerDeg r i * (4 * 40 ^ (2 ^ r - 1)) :=
      Nat.mul_lt_mul_of_pos_left hN (by omega)
    linarith
  omega

lemma tower_weight_hub_strictMono {r : ℕ} (h : TotalLabeling (towerGraph r)) :
    StrictMono (fun i : Fin r => h.weight (Sum.inr (Sum.inl i))) := by
  intro i j hij
  rcases i with ⟨a, ha⟩
  rcases j with ⟨b, hb⟩
  change a < b at hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction k with
  | zero => exact tower_weight_hub_lt_next h ⟨a, ha⟩ hb
  | succ m ih =>
    have hm : a + m + 1 < r := by omega
    exact lt_trans (ih hm (by omega)) (tower_weight_hub_lt_next h ⟨a + m + 1, hm⟩ hb)

/-- Lower bound: every local antimagic total labeling of `towerGraph r` ($r \ge 1$) induces at
least $r + 3$ distinct vertex weights. -/
theorem tower_numColors_ge {r : ℕ} (hr : 1 ≤ r)
    (h : TotalLabeling (towerGraph r)) (hlat : h.IsLocalAntimagicTotal) :
    r + 3 ≤ h.numColors := by
  let S : Finset (TowerVert r) :=
    (Finset.univ.image (Sum.inl : Fin 3 → TowerVert r)) ∪
      (Finset.univ.image (fun i : Fin r => (Sum.inr (Sum.inl i) : TowerVert r)))
  have hdisj : Disjoint (Finset.univ.image (Sum.inl : Fin 3 → TowerVert r))
      (Finset.univ.image (fun i : Fin r => (Sum.inr (Sum.inl i) : TowerVert r))) := by
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    rcases Finset.mem_image.1 hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨i, _, hEq⟩
    cases hEq
  have hS_card : S.card = r + 3 := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
      Finset.card_fin, Finset.card_fin]
    omega
  have hinj : Set.InjOn h.weight S := by
    intro u hu v hv hw
    simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hu hv
    rcases hu with ⟨a, rfl⟩ | ⟨i, rfl⟩ <;> rcases hv with ⟨b, rfl⟩ | ⟨j, rfl⟩
    · by_contra hne
      have hab : a ≠ b := fun hEq => hne (congrArg Sum.inl hEq)
      exact hlat (Sum.inl a) (Sum.inl b) hab hw
    · exfalso
      have h1 := tower_weight_low_lt_hub0 hr h (Sum.inl a) (tower_card_inc_tri_le r a)
      have h2 : h.weight (Sum.inr (Sum.inl ⟨0, hr⟩)) ≤ h.weight (Sum.inr (Sum.inl j)) :=
        (tower_weight_hub_strictMono h).monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
      omega
    · exfalso
      have h1 := tower_weight_low_lt_hub0 hr h (Sum.inl b) (tower_card_inc_tri_le r b)
      have h2 : h.weight (Sum.inr (Sum.inl ⟨0, hr⟩)) ≤ h.weight (Sum.inr (Sum.inl i)) :=
        (tower_weight_hub_strictMono h).monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
      omega
    · exact congrArg (Sum.inr ∘ Sum.inl) ((tower_weight_hub_strictMono h).injective hw)
  calc r + 3 = (S.image h.weight).card := by rw [Finset.card_image_of_injOn hinj, hS_card]
    _ ≤ (Finset.univ.image h.weight).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ S))

/-- Existence of a valid local antimagic total labeling of `towerGraph r` ($r \ge 1$), ensuring
that `chiLat (towerGraph r)` is the infimum of a nonempty set. -/
lemma tower_exists_localAntimagicTotal {r : ℕ} (hr : 1 ≤ r) :
    ∃ h : TotalLabeling (towerGraph r), h.IsLocalAntimagicTotal := by
  -- Assign labels 1..7 to the 3 triangle vertices and the 4 edges incident to the triangle.
  let p7 : Fin 7 → TowerVert r ⊕ (towerGraph r).edgeSet := ![
    Sum.inl (Sum.inl 0),
    Sum.inl (Sum.inl 1),
    Sum.inl (Sum.inl 2),
    Sum.inr (towerTriEdge r 0),
    Sum.inr (towerTriEdge r 2),
    Sum.inr (towerTriEdge r 1),
    Sum.inr (towerSpineEdge r ⟨0, hr⟩)]
  have hp7_inj : Function.Injective p7 := by
    let f : TowerVert r ⊕ (towerGraph r).edgeSet → Fin 7 := fun x =>
      match x with
      | Sum.inl (Sum.inl 0) => 0
      | Sum.inl (Sum.inl 1) => 1
      | Sum.inl (Sum.inl 2) => 2
      | Sum.inr e =>
        match (towerEdgeEquiv r).symm e with
        | Sum.inl 0 => 3
        | Sum.inl 2 => 4
        | Sum.inl 1 => 5
        | Sum.inr (Sum.inl _) => 6
        | _ => 0
      | _ => 0
    have hfp : ∀ k : Fin 7, f (p7 k) = k := by
      intro k
      have h3 : (towerEdgeEquiv r).symm (towerTriEdge r 0) = Sum.inl 0 :=
        (towerEdgeEquiv r).symm_apply_apply (Sum.inl 0)
      have h4 : (towerEdgeEquiv r).symm (towerTriEdge r 2) = Sum.inl 2 :=
        (towerEdgeEquiv r).symm_apply_apply (Sum.inl 2)
      have h5 : (towerEdgeEquiv r).symm (towerTriEdge r 1) = Sum.inl 1 :=
        (towerEdgeEquiv r).symm_apply_apply (Sum.inl 1)
      have h6 : (towerEdgeEquiv r).symm (towerSpineEdge r ⟨0, hr⟩) = Sum.inr (Sum.inl ⟨0, hr⟩) :=
        (towerEdgeEquiv r).symm_apply_apply (Sum.inr (Sum.inl ⟨0, hr⟩))
      fin_cases k
      · rfl
      · rfl
      · rfl
      · change f (Sum.inr (towerTriEdge r 0)) = 3
        dsimp only [f]; rw [h3]; rfl
      · change f (Sum.inr (towerTriEdge r 2)) = 4
        dsimp only [f]; rw [h4]; rfl
      · change f (Sum.inr (towerTriEdge r 1)) = 5
        dsimp only [f]; rw [h5]; rfl
      · change f (Sum.inr (towerSpineEdge r ⟨0, hr⟩)) = 6
        dsimp only [f]; rw [h6]
    intro a b hab
    rw [← hfp a, ← hfp b, hab]
  let : DecidableEq (TowerVert r ⊕ (towerGraph r).edgeSet) := Classical.decEq _
  let S7 : Finset (TowerVert r ⊕ (towerGraph r).edgeSet) := Finset.univ.image p7
  have hS7_card : S7.card = 7 := by
    rw [Finset.card_image_of_injective _ hp7_inj, Finset.card_fin]
  have hX_card : Fintype.card (TowerVert r ⊕ (towerGraph r).edgeSet) =
      Fintype.card (TowerVert r) + (towerGraph r).edgeFinset.card := by
    rw [Fintype.card_sum, ← SimpleGraph.edgeFinset_card]
  have h7_le : 7 ≤ Fintype.card (TowerVert r ⊕ (towerGraph r).edgeSet) := by
    have : S7.card ≤ Fintype.card (TowerVert r ⊕ (towerGraph r).edgeSet) := Finset.card_le_univ S7
    omega
  -- Equivalence X ≃ Fin 7 ⊕ {x : X // x ∉ S7}
  let eS7 : {x : TowerVert r ⊕ (towerGraph r).edgeSet // x ∈ S7} ≃ Fin 7 :=
    (Equiv.ofBijective (fun k : Fin 7 =>
      (⟨p7 k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ :
        {x : TowerVert r ⊕ (towerGraph r).edgeSet // x ∈ S7}))
      ⟨fun a b h => hp7_inj (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
         exact ⟨k, rfl⟩⟩).symm
  let eCompl : {x : TowerVert r ⊕ (towerGraph r).edgeSet // x ∉ S7} ≃
      Fin (Fintype.card (TowerVert r ⊕ (towerGraph r).edgeSet) - 7) :=
    (Fintype.equivFin _).trans (finCongr (by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hS7_card]))
  let eTotal : (TowerVert r ⊕ (towerGraph r).edgeSet) ≃
      Fin (Fintype.card (TowerVert r) + (towerGraph r).edgeFinset.card) :=
    ((Equiv.sumCompl (· ∈ S7)).symm.trans (Equiv.sumCongr eS7 eCompl)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let h : TotalLabeling (towerGraph r) := ⟨eTotal⟩
  have hval_p7 : ∀ k : Fin 7, h.val (p7 k) = k.val + 1 := by
    intro k
    have hmem : p7 k ∈ S7 := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hsplit : (Equiv.sumCompl (· ∈ S7)).symm (p7 k) = Sum.inl ⟨p7 k, hmem⟩ := by
      simp [Equiv.sumCompl_symm_apply_of_pos hmem]
    have hek : eS7 ⟨p7 k, hmem⟩ = k := by
      apply eS7.symm.injective
      rw [Equiv.symm_apply_apply]
      rfl
    simp only [TotalLabeling.val, h, eTotal, Equiv.trans_apply, hsplit, Equiv.sumCongr_apply,
      Sum.map_inl, hek, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd]
  -- Exact incident edge sets for the three triangle vertices u_0, u_1, u_2.
  have hinc0 : incidentEdgeFinset (towerGraph r) (Sum.inl 0) =
      {towerTriEdge r 0, towerTriEdge r 2} := by
    ext ⟨e, he⟩
    simp only [incidentEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with a | i | p <;> rcases v with b | j | q
      · have hab : a ≠ b := he
        simp only [Sym2.mem_iff, Sum.inl.injEq, Subtype.mk.injEq, towerTriEdge]
        rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl <;> try exact absurd rfl hab
        · simp
        · simp [Sym2.eq_swap]
        · simp [Sym2.eq_swap]
        · simp
        · simp
        · simp
      · have ha : a = 2 := he.1; subst ha; simp [Sym2.mem_iff, towerTriEdge]
      · exact False.elim he
      · have hb : b = 2 := he.1; subst hb; simp [Sym2.mem_iff, towerTriEdge]
      · simp [Sym2.mem_iff, towerTriEdge]
      · simp [Sym2.mem_iff, towerTriEdge]
      · exact False.elim he
      · simp [Sym2.mem_iff, towerTriEdge]
      · exact False.elim he
  have hinc1 : incidentEdgeFinset (towerGraph r) (Sum.inl 1) =
      {towerTriEdge r 0, towerTriEdge r 1} := by
    ext ⟨e, he⟩
    simp only [incidentEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with a | i | p <;> rcases v with b | j | q
      · have hab : a ≠ b := he
        simp only [Sym2.mem_iff, Sum.inl.injEq, Subtype.mk.injEq, towerTriEdge]
        rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl <;> try exact absurd rfl hab
        · simp
        · simp
        · simp [Sym2.eq_swap]
        · simp
        · simp
        · simp [Sym2.eq_swap]
      · have ha : a = 2 := he.1; subst ha; simp [Sym2.mem_iff, towerTriEdge]
      · exact False.elim he
      · have hb : b = 2 := he.1; subst hb; simp [Sym2.mem_iff, towerTriEdge]
      · simp [Sym2.mem_iff, towerTriEdge]
      · simp [Sym2.mem_iff, towerTriEdge]
      · exact False.elim he
      · simp [Sym2.mem_iff, towerTriEdge]
      · exact False.elim he
  have hinc2 : incidentEdgeFinset (towerGraph r) (Sum.inl 2) =
      {towerTriEdge r 2, towerTriEdge r 1, towerSpineEdge r ⟨0, hr⟩} := by
    ext ⟨e, he⟩
    simp only [incidentEdgeFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with a | i | p <;> rcases v with b | j | q
      · have hab : a ≠ b := he
        simp only [Sym2.mem_iff, Sum.inl.injEq, Subtype.mk.injEq, towerTriEdge, towerSpineEdge,
          ↓reduceDIte]
        rcases fin3_cases a with rfl | rfl | rfl <;>
        rcases fin3_cases b with rfl | rfl | rfl <;> try exact absurd rfl hab
        · simp
        · simp [Sym2.eq_swap]
        · simp
        · simp
        · simp
        · simp [Sym2.eq_swap]
      · have ha : a = 2 := he.1
        have hj : j = ⟨0, hr⟩ := Fin.ext he.2
        subst ha; subst hj
        simp [Sym2.mem_iff, towerSpineEdge]
      · exact False.elim he
      · have hb : b = 2 := he.1
        have hi : i = ⟨0, hr⟩ := Fin.ext he.2
        subst hb; subst hi
        simp [Sym2.mem_iff, towerSpineEdge, Sym2.eq_swap]
      · simp [Sym2.mem_iff, towerTriEdge, towerSpineEdge]
      · simp [Sym2.mem_iff, towerTriEdge, towerSpineEdge]
      · exact False.elim he
      · simp [Sym2.mem_iff, towerTriEdge, towerSpineEdge]
      · exact False.elim he
  -- Compute exact weights w(u_0) = 10, w(u_1) = 12, w(u_2) = 21.
  have hne02 : towerTriEdge r 0 ≠ towerTriEdge r 2 := fun hEq => by
    have := hp7_inj (show p7 3 = p7 4 from congrArg Sum.inr hEq); simp at this
  have hne01 : towerTriEdge r 0 ≠ towerTriEdge r 1 := fun hEq => by
    have := hp7_inj (show p7 3 = p7 5 from congrArg Sum.inr hEq); simp at this
  have hne21 : towerTriEdge r 2 ≠ towerTriEdge r 1 := fun hEq => by
    have := hp7_inj (show p7 4 = p7 5 from congrArg Sum.inr hEq); simp at this
  have hne2s : towerTriEdge r 2 ≠ towerSpineEdge r ⟨0, hr⟩ := fun hEq => by
    have := hp7_inj (show p7 4 = p7 6 from congrArg Sum.inr hEq); simp at this
  have hne1s : towerTriEdge r 1 ≠ towerSpineEdge r ⟨0, hr⟩ := fun hEq => by
    have := hp7_inj (show p7 5 = p7 6 from congrArg Sum.inr hEq); simp at this
  have hw0 : h.weight (Sum.inl 0) = 10 := by
    unfold TotalLabeling.weight
    rw [hinc0, Finset.sum_pair hne02]
    have h0 := hval_p7 0; have h3 := hval_p7 3; have h4 := hval_p7 4
    dsimp only [p7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h3 h4
    omega
  have hw1 : h.weight (Sum.inl 1) = 12 := by
    unfold TotalLabeling.weight
    rw [hinc1, Finset.sum_pair hne01]
    have h1 := hval_p7 1; have h3 := hval_p7 3; have h5 := hval_p7 5
    dsimp only [p7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h3 h5
    omega
  have hw2 : h.weight (Sum.inl 2) = 21 := by
    unfold TotalLabeling.weight
    rw [hinc2, Finset.sum_insert (by simp [hne21, hne2s]), Finset.sum_pair hne1s]
    have h2 := hval_p7 2; have h4 := hval_p7 4; have h5 := hval_p7 5; have h6 := hval_p7 6
    dsimp only [p7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2 h4 h5 h6
    omega
  refine ⟨h, fun u v huv => ?_⟩
  rcases u with a | i | p <;> rcases v with b | j | q
  · rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl <;> simp_all
  · rcases huv with ⟨rfl, hj0⟩
    have hj : j = ⟨0, hr⟩ := Fin.ext hj0
    subst hj
    exact ne_of_lt (tower_weight_low_lt_hub0 hr h (Sum.inl 2) (tower_card_inc_tri_le r 2))
  · exact False.elim huv
  · rcases huv with ⟨rfl, hi0⟩
    have hi : i = ⟨0, hr⟩ := Fin.ext hi0
    subst hi
    exact ne_of_gt (tower_weight_low_lt_hub0 hr h (Sum.inl 2) (tower_card_inc_tri_le r 2))
  · rcases huv with h1 | h2
    · exact ne_of_lt ((tower_weight_hub_strictMono h) (Fin.lt_def.2 (by omega)))
    · exact ne_of_gt ((tower_weight_hub_strictMono h) (Fin.lt_def.2 (by omega)))
  · have h1 := tower_weight_low_lt_hub0 hr h (Sum.inr (Sum.inr q))
      (le_trans (tower_card_inc_leaf_le r q) (by decide))
    have h2 : h.weight (Sum.inr (Sum.inl ⟨0, hr⟩)) ≤ h.weight (Sum.inr (Sum.inl i)) :=
      (tower_weight_hub_strictMono h).monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
    omega
  · exact False.elim huv
  · have h1 := tower_weight_low_lt_hub0 hr h (Sum.inr (Sum.inr p))
      (le_trans (tower_card_inc_leaf_le r p) (by decide))
    have h2 : h.weight (Sum.inr (Sum.inl ⟨0, hr⟩)) ≤ h.weight (Sum.inr (Sum.inl j)) :=
      (tower_weight_hub_strictMono h).monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
    omega
  · exact False.elim huv

theorem tower_chiLat_ge {r : ℕ} (hr : 1 ≤ r) :
    r + 3 ≤ chiLat (towerGraph r) := by
  rcases tower_exists_localAntimagicTotal hr with ⟨h₀, h₀_lat⟩
  have hne : {c : ℕ | ∃ h : TotalLabeling (towerGraph r),
      h.IsLocalAntimagicTotal ∧ h.numColors = c}.Nonempty :=
    ⟨h₀.numColors, h₀, h₀_lat, rfl⟩
  exact le_csInf hne fun c ⟨h, hlat, hc⟩ => hc ▸ tower_numColors_ge hr h hlat

/-- **Main Theorem (Strong Disproof of Conjecture 3.1 of Lau, arXiv:2612.16288v1)**:
The local antimagic total chromatic number $\chi_{lat}(G)$ is unbounded over finite connected
unicyclic tripartite graphs. In particular, Conjecture 3.1 is false for every constant bound
(not only $3$). -/
theorem chiLat_unbounded_on_connected_unicyclic_tripartite (K : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsConnectedUnicyclicTripartite G ∧ K ≤ chiLat G := by
  let r := max 1 K
  have hr : 1 ≤ r := le_max_left 1 K
  refine ⟨TowerVert r, inferInstance, inferInstance, towerGraph r, inferInstance,
    towerGraph_isConnectedUnicyclicTripartite r, ?_⟩
  have hge := tower_chiLat_ge hr
  have hK : K ≤ r := le_max_right 1 K
  omega

/-- Direct negation of Conjecture 3.1 of Lau (arXiv:2612.16288v1): it is false that every
connected unicyclic tripartite graph satisfies $\chi_{lat}(G) = 3$. -/
theorem not_conjecture_3_1 :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsConnectedUnicyclicTripartite G → chiLat G = 3) := by
  intro hconj
  have h := hconj (SunletVert 3) (sunletGraph 3) (sunletGraph_isConnectedUnicyclicTripartite 3)
  rw [sunlet_chiLat_eq_four (by decide)] at h
  omega

end LocalAntimagicTotalUnicyclic
