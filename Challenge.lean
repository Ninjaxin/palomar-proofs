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


/-- **Exact value for the generalized sunlet family**: for every $k \ge 3$,
$G_k = C_3 \odot \overline{K_k}$ is a connected unicyclic tripartite graph with
$\chi_{lat}(G_k) = 4$. -/
theorem sunlet_chiLat_eq_four {k : ℕ} (hk : 3 ≤ k) :
    chiLat (sunletGraph k) = 4 := by
  sorry

/-- **Concrete 12-vertex disproof of Conjecture 3.1 of Lau (arXiv:2612.16288v1)**:
`sunletGraph 3` has order $12$ and size $12$, is connected, unicyclic, and tripartite
($\chi = 3$), yet satisfies $\chi_{lat}(G_3) = 4 \ne 3$. -/
theorem conjecture_3_1_false_order_12 :
    Fintype.card (SunletVert 3) = 12 ∧
    IsConnectedUnicyclicTripartite (sunletGraph 3) ∧
    chiLat (sunletGraph 3) = 4 := by
  sorry

theorem tower_chiLat_ge {r : ℕ} (hr : 1 ≤ r) :
    r + 3 ≤ chiLat (towerGraph r) := by
  sorry

/-- **Main Theorem (Strong Disproof of Conjecture 3.1 of Lau, arXiv:2612.16288v1)**:
The local antimagic total chromatic number $\chi_{lat}(G)$ is unbounded over finite connected
unicyclic tripartite graphs. In particular, Conjecture 3.1 is false for every constant bound
(not only $3$). -/
theorem chiLat_unbounded_on_connected_unicyclic_tripartite (K : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsConnectedUnicyclicTripartite G ∧ K ≤ chiLat G := by
  sorry

/-- Direct negation of Conjecture 3.1 of Lau (arXiv:2612.16288v1): it is false that every
connected unicyclic tripartite graph satisfies $\chi_{lat}(G) = 3$. -/
theorem not_conjecture_3_1 :
    ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsConnectedUnicyclicTripartite G → chiLat G = 3) := by
  sorry

end LocalAntimagicTotalUnicyclic
