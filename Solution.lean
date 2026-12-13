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

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic

/-!
# Counterexamples to the Mandal–Manna Distance Signless Laplacian Dilworth Conjecture

We formally refute Conjecture 5.4 (`conj:DQdilworth`) of Santanu Mandal and Pallabi Manna,
*The Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs*
(arXiv:2610.08599v1, October 2026), which is also highlighted as Conjecture 10.6
(`conj:CDQmult`) and an open problem in Section 13 of Pallabi Manna, Santanu Mandal, and
Fernando C. Tura, *The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix*
(arXiv:2611.06981v1, November 2026).

## The Conjecture

Let $G = C(\alpha_1, \dots, \alpha_m)$ ($m$ even, $\alpha_i \ge 1$) be a connected
$\mathcal{C}$-graph defined recursively by
$$C(\alpha_1) = \overline{K_{\alpha_1}}, \qquad
  C(\alpha_1, \dots, \alpha_i) = \overline{C(\alpha_1, \dots, \alpha_{i-1}) \cup K_{\alpha_i}}
  \quad (i \ge 2).$$
Let $D^Q(G) = \operatorname{Tr}(G) + D(G)$ be its distance signless Laplacian matrix, let
$\nabla(G)$ be its Dilworth number under the vicinal preorder $u \preceq v \iff N(u) \subseteq N[v]$,
and let
$$\mathcal{T}^Q(G) = \{\operatorname{Tr}_i - 1 : i\text{ odd},\ \alpha_i \ge 2\}
  \cup \{\operatorname{Tr}_i - 2 : i\text{ even},\ \alpha_i \ge 2\}$$
be its set of local block eigenvalues. The conjecture asserts that every eigenvalue $\theta$ of
$D^Q(G)$ with $\theta \notin \mathcal{T}^Q(G)$ satisfies $\operatorname{mult}_{D^Q(G)}(\theta) \le \nabla(G)$.

## Main Results

1. **Smallest Counterexample (`counterexample_H8`):** The $8$-vertex connected antiregular
   threshold graph $H_8 = C(1, 1, 1, 1, 1, 1, 1, 1)$ has $\nabla(H_8) = 1$,
   $\mathcal{T}^Q(H_8) = \varnothing$ (and its unique twin-class local eigenvalue is $9$),
   yet $\theta = 8$ is an eigenvalue of $D^Q(H_8)$ of multiplicity at least $2 > 1 = \nabla(H_8)$,
   witnessed by the linearly independent integer eigenvectors
   $(-1, -1, 1, 1, 0, 0, 0, 0)$ and $(2, 2, -2, 0, -1, 1, -1, 1)$.

2. **Infinite Counterexample Family (`counterexampleFamily_properties`):** For every integer
   $k \ge 1$, the connected $\mathcal{C}$-graph
   $$G_k = C(k, \underbrace{1, 1, \dots, 1}_{2k + 5})$$
   on $n = 3k + 5$ vertices (with even creation sequence length $m = 2k + 6$) is a threshold
   graph with $\nabla(G_k) = 1$. Its local block eigenvalue set is $\varnothing$ ($k = 1$) or
   $\{4k + 5\}$ ($k \ge 2$), and even under merged twin classes the sole local eigenvalue is
   $4k + 5$. Nevertheless, $\theta_k = 4k + 4$ has both geometric and algebraic multiplicity at
   least $2 > 1 = \nabla(G_k)$ in $D^Q(G_k)$.

3. **Sanity Verification:** We also formally verify Example 5.3 of arXiv:2610.08599
   (Example 10.5 of arXiv:2611.06981): for $C(1, 3, 1, 2)$ ($n = 7$), $\nabla = 2$,
   $8 \notin \mathcal{T}^Q$, and $8$ has multiplicity at least $2$ in $D^Q$.

*References:*
- Santanu Mandal and Pallabi Manna, *The Distance Laplacian and Distance Signless Laplacian
  Spectra of $\mathcal{C}$-Graphs*, arXiv:2610.08599v1 (2026), Conjecture 5.4.
- Pallabi Manna, Santanu Mandal, and Fernando C. Tura, *The Spectral Theory of Cographs: A Survey,
  Organized by Graph Matrix*, arXiv:2611.06981v1 (2026), Conjecture 10.6.
-/

@[expose] public section

namespace CGraphDQDilworth

open SimpleGraph

/-! ### Core definitions -/

/-- Sum of a list accumulated from right to left, matching the recursive `cGraphRev` vertex count
`sumRev (a :: l) = sumRev l + a` definitionally. -/
def sumRev : List ℕ → ℕ
  | [] => 0
  | a :: l => sumRev l + a

/-- Disjoint union `G ∪ K_a` on `Fin (n + a)`, placing `G` on the first `n` vertices and a
complete graph `K_a` on the last `a` vertices. -/
def disjointUnionClique {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) :
    SimpleGraph (Fin (n + a)) where
  Adj u v :=
    if hu : u.1 < n then
      if hv : v.1 < n then G.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ else False
    else
      if _hv : v.1 < n then False else u ≠ v
  symm := ⟨by
    intro u v h
    by_cases hu : u.1 < n <;> by_cases hv : v.1 < n
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact (G.adj_comm _ _).1 h
    · simp only [hu, hv, ↓reduceDIte] at h
    · simp only [hu, hv, ↓reduceDIte] at h
    · simp only [hu, hv, ↓reduceDIte] at h ⊢
      exact h.symm⟩
  loopless := ⟨by
    intro u h
    by_cases hu : u.1 < n
    · simp only [hu, ↓reduceDIte] at h
      exact G.loopless.irrefl ⟨u.1, hu⟩ h
    · simp only [hu, ↓reduceDIte] at h
      exact h rfl⟩

/-- Recursive construction of a $\mathcal{C}$-graph from a reversed creation sequence:
`cGraphRev [a₁] = \overline{K_{a₁}}`, and
`cGraphRev (aᵢ :: β) = \overline{cGraphRev β ∪ K_{aᵢ}}` for nonempty `β`. -/
def cGraphRev : (β : List ℕ) → SimpleGraph (Fin (sumRev β))
  | [] => ⊥
  | [_] => ⊥
  | a :: b :: rest => (disjointUnionClique (cGraphRev (b :: rest)) a)ᶜ

/-- `sumRev` agrees with `List.sum` after reversing. -/
theorem sumRev_append (l₁ l₂ : List ℕ) : sumRev (l₁ ++ l₂) = sumRev l₁ + sumRev l₂ := by
  induction l₁ with
  | nil => simp [sumRev]
  | cons a l ih =>
    simp only [List.cons_append, sumRev, ih]
    omega

/-- `sumRev α.reverse = α.sum`. -/
theorem sumRev_reverse (α : List ℕ) : sumRev α.reverse = α.sum := by
  induction α with
  | nil => rfl
  | cons a l ih =>
    simp only [List.reverse_cons, sumRev_append, sumRev, ih, List.sum_cons]
    omega

/-- The $\mathcal{C}$-graph $C(\alpha_1, \dots, \alpha_m)$ on `Fin α.sum`, defined directly by
the recurrence $C(\alpha_1) = \overline{K_{\alpha_1}}$ and
$C(\alpha_1, \dots, \alpha_i) = \overline{C(\alpha_1, \dots, \alpha_{i-1}) \cup K_{\alpha_i}}$. -/
def cGraph (α : List ℕ) : SimpleGraph (Fin α.sum) :=
  (cGraphRev α.reverse).comap (Fin.cast (sumRev_reverse α).symm)

/-- The 0-indexed creation block to which a vertex of `cGraphRev β` belongs. -/
def blockIdxRev : (β : List ℕ) → Fin (sumRev β) → Fin β.length
  | [], v => Fin.elim0 v
  | _ :: l, v =>
    if h : v.1 < sumRev l then
      (blockIdxRev l ⟨v.1, h⟩).castSucc
    else
      Fin.last l.length

/-- The 0-indexed creation block $i \in \{0, \dots, m-1\}$ to which a vertex `v : Fin α.sum` of
`cGraph α` belongs. Note that 0-indexed even blocks correspond to 1-indexed odd (clique) blocks,
and 0-indexed odd blocks correspond to 1-indexed even (independent) blocks. -/
def blockIdx (α : List ℕ) (v : Fin α.sum) : Fin α.length :=
  (blockIdxRev α.reverse (v.cast (sumRev_reverse α).symm)).cast (List.length_reverse)

/-- The transmission $\operatorname{Tr}(u) = \sum_{v \in V} d_G(u, v)$ of a vertex `u` in `G`. -/
noncomputable def transmission {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  ∑ v : V, G.dist u v

/-- The distance matrix $D(G)$ over $\mathbb{R}$. -/
noncomputable def distMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun u v => (G.dist u v : ℝ)

/-- The distance signless Laplacian matrix $D^Q(G) = \operatorname{Tr}(G) + D(G)$ over
$\mathbb{R}$. -/
noncomputable def distSignlessLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (fun u => (transmission G u : ℝ)) + distMatrix G

/-- The vicinal preorder $u \preceq v \iff N(u) \subseteq N[v]$ (Definition 5.1 of
arXiv:2610.08599). -/
def VicinalLe {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  G.neighborSet u ⊆ insert v (G.neighborSet v)

/-- A chain with respect to the vicinal preorder. -/
def IsVicinalChain {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, VicinalLe G u v ∨ VicinalLe G v u

/-- An antichain with respect to the vicinal preorder. -/
def IsVicinalAntichain {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ VicinalLe G u v ∧ ¬ VicinalLe G v u

/-- The Dilworth number $\nabla(G)$: the minimum number of vicinal chains covering `V`. -/
noncomputable def dilworthNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ C : Fin k → Set V,
    (∀ i, IsVicinalChain G (C i)) ∧ (∀ v : V, ∃ i, v ∈ C i)}

/-- The set $\mathcal{T}^Q(G)$ of local block eigenvalues of $D^Q(C(\alpha))$ (Section 5 of
arXiv:2610.08599): $\operatorname{Tr}_i - 1$ for 1-indexed odd blocks (`Even i.1`) with
$\alpha_i \ge 2$, and $\operatorname{Tr}_i - 2$ for 1-indexed even blocks (`Odd i.1`) with
$\alpha_i \ge 2$. -/
def localDQEigenvalues (α : List ℕ) : Set ℝ :=
  {θ : ℝ | ∃ (i : Fin α.length) (u : Fin α.sum),
    blockIdx α u = i ∧ 2 ≤ α[i] ∧
    θ = (transmission (cGraph α) u : ℝ) - if Even i.1 then 1 else 2}

/-- Two distinct vertices `u` and `v` are twins (duplicates or co-duplicates) if
$N(u) \setminus \{v\} = N(v) \setminus \{u\}$. -/
def AreTwins {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ G.neighborSet u \ {v} = G.neighborSet v \ {u}

/-- The (larger) set of all twin-class local eigenvalues of $D^Q(G)$ (Proposition 2.8 of
arXiv:2611.06981): $\operatorname{Tr}(u) - 1$ for co-duplicate twins and $\operatorname{Tr}(u) - 2$
for duplicate twins. -/
def twinLocalDQEigenvalues {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  {θ : ℝ | ∃ u v : V, AreTwins G u v ∧
    ((G.Adj u v ∧ θ = (transmission G u : ℝ) - 1) ∨
     (¬ G.Adj u v ∧ θ = (transmission G u : ℝ) - 2))}

/-- Geometric multiplicity of $\theta$ as an eigenvalue of $D^Q(G)$ over $\mathbb{R}$. -/
noncomputable def dqEigenspaceMult {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℝ) : ℕ :=
  Module.finrank ℝ (Module.End.eigenspace (distSignlessLaplacian G).toLin' θ)

/-- Algebraic multiplicity of $\theta$ as a root of the characteristic polynomial of $D^Q(G)$. -/
noncomputable def dqAlgMult {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℝ) : ℕ :=
  (distSignlessLaplacian G).charpoly.rootMultiplicity θ

/-- Conjecture 5.4 (`conj:DQdilworth`) of Mandal–Manna (arXiv:2610.08599v1) and Conjecture 10.6
(`conj:CDQmult`) of Manna–Mandal–Tura (arXiv:2611.06981v1), stated with geometric multiplicity. -/
def MandalMannaConjecture : Prop :=
  ∀ (α : List ℕ), (∀ a ∈ α, 0 < a) → Even α.length → (cGraph α).Connected →
    ∀ θ : ℝ, θ ∉ localDQEigenvalues α →
      dqEigenspaceMult (cGraph α) θ ≤ dilworthNumber (cGraph α)

/-- The same conjecture stated with algebraic multiplicity. (Since $D^Q(G)$ is real symmetric,
algebraic and geometric multiplicities coincide; in particular, `dqEigenspaceMult ≤ dqAlgMult`.) -/
def MandalMannaConjectureAlg : Prop :=
  ∀ (α : List ℕ), (∀ a ∈ α, 0 < a) → Even α.length → (cGraph α).Connected →
    ∀ θ : ℝ, θ ∉ localDQEigenvalues α →
      dqAlgMult (cGraph α) θ ≤ dilworthNumber (cGraph α)

/-- Creation sequence $(k, 1, 1, \dots, 1)$ of length $2k + 6$ giving our infinite counterexample
family $G_k = C(k, 1, \dots, 1)$ on $3k + 5$ vertices. -/
def counterexampleSeq (k : ℕ) : List ℕ :=
  k :: List.replicate (2 * k + 5) 1

/-! ### General structural lemmas -/

section GeneralLemmas

/-- Geometric multiplicity is always at most algebraic multiplicity for $D^Q(G)$. -/
theorem dqEigenspaceMult_le_dqAlgMult {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℝ) :
    dqEigenspaceMult G θ ≤ dqAlgMult G θ := by
  unfold dqEigenspaceMult dqAlgMult
  rw [← Matrix.charpoly_toLin']
  exact LinearMap.finrank_eigenspace_le (distSignlessLaplacian G).toLin' θ

private lemma cGraphRev_adj_iff (β : List ℕ) (u v : Fin (sumRev β)) :
    (cGraphRev β).Adj u v ↔
      u ≠ v ∧
      if (blockIdxRev β u).1 = (blockIdxRev β v).1 then
        (β.length % 2 = 0 ↔ (blockIdxRev β u).1 % 2 = 0)
      else
        (β.length % 2 = 0 ↔ max (blockIdxRev β u).1 (blockIdxRev β v).1 % 2 = 1) := by
  induction β with
  | nil => exact Fin.elim0 u
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [cGraphRev, SimpleGraph.bot_adj, List.length_singleton, false_iff, not_and]
      intro _
      have hu : (blockIdxRev [a] u).1 = 0 := by simp [blockIdxRev, sumRev]
      have hv : (blockIdxRev [a] v).1 = 0 := by simp [blockIdxRev, sumRev]
      rw [hu, hv]
      simp
    | cons b tail =>
      have hcompl : (cGraphRev (a :: b :: tail)).Adj u v ↔
          u ≠ v ∧ ¬ (disjointUnionClique (cGraphRev (b :: tail)) a).Adj u v :=
        SimpleGraph.compl_adj (disjointUnionClique (cGraphRev (b :: tail)) a) u v
      rw [hcompl]
      by_cases hu : u.1 < sumRev (b :: tail) <;> by_cases hv : v.1 < sumRev (b :: tail)
      · have hbu : (blockIdxRev (a :: b :: tail) u).1 = (blockIdxRev (b :: tail) ⟨u.1, hu⟩).1 := by
          simp [blockIdxRev, hu]
        have hbv : (blockIdxRev (a :: b :: tail) v).1 = (blockIdxRev (b :: tail) ⟨v.1, hv⟩).1 := by
          simp [blockIdxRev, hv]
        have hdu : (disjointUnionClique (cGraphRev (b :: tail)) a).Adj u v ↔
            (cGraphRev (b :: tail)).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
          simp [disjointUnionClique, hu, hv]
        have hne : (⟨u.1, hu⟩ : Fin (sumRev (b :: tail))) ≠ ⟨v.1, hv⟩ ↔ u ≠ v := by
          simp [Fin.ext_iff]
        rw [hdu, ih ⟨u.1, hu⟩ ⟨v.1, hv⟩, hne, hbu, hbv]
        simp only [List.length_cons]
        by_cases hneq : u = v
        · subst hneq; simp
        · simp only [hneq, ne_eq, not_false_eq_true, true_and]
          have hpar : (tail.length + 1 + 1) % 2 = 0 ↔ ¬ (tail.length + 1) % 2 = 0 := by omega
          rw [hpar]
          split_ifs <;> tauto
      · have hbu : (blockIdxRev (a :: b :: tail) u).1 = (blockIdxRev (b :: tail) ⟨u.1, hu⟩).1 := by
          simp [blockIdxRev, hu]
        have hbv : (blockIdxRev (a :: b :: tail) v).1 = (b :: tail).length := by
          simp [blockIdxRev, hv]
        have hlt : (blockIdxRev (b :: tail) ⟨u.1, hu⟩).1 < (b :: tail).length :=
          (blockIdxRev (b :: tail) ⟨u.1, hu⟩).2
        have hdu : ¬ (disjointUnionClique (cGraphRev (b :: tail)) a).Adj u v := by
          simp [disjointUnionClique, hu, hv]
        have hne : u ≠ v := by intro h; subst h; exact hv hu
        have hneq_b : (blockIdxRev (b :: tail) ⟨u.1, hu⟩).1 ≠ (b :: tail).length := Nat.ne_of_lt hlt
        rw [hbu, hbv, ite_eq_right hneq_b, max_eq_right (Nat.le_of_lt hlt)]
        simp only [hne, ne_eq, not_false_eq_true, hdu, true_and, List.length_cons, true_iff]
        constructor <;> intro h <;> omega
      · have hbu : (blockIdxRev (a :: b :: tail) u).1 = (b :: tail).length := by
          simp [blockIdxRev, hu]
        have hbv : (blockIdxRev (a :: b :: tail) v).1 = (blockIdxRev (b :: tail) ⟨v.1, hv⟩).1 := by
          simp [blockIdxRev, hv]
        have hlt : (blockIdxRev (b :: tail) ⟨v.1, hv⟩).1 < (b :: tail).length :=
          (blockIdxRev (b :: tail) ⟨v.1, hv⟩).2
        have hdu : ¬ (disjointUnionClique (cGraphRev (b :: tail)) a).Adj u v := by
          simp [disjointUnionClique, hu, hv]
        have hne : u ≠ v := by intro h; subst h; exact hu hv
        have hneq_b : (b :: tail).length ≠ (blockIdxRev (b :: tail) ⟨v.1, hv⟩).1 := Nat.ne_of_gt hlt
        rw [hbu, hbv, ite_eq_right hneq_b, max_eq_left (Nat.le_of_lt hlt)]
        simp only [hne, ne_eq, not_false_eq_true, hdu, true_and, List.length_cons, true_iff]
        constructor <;> intro h <;> omega
      · have hbu : (blockIdxRev (a :: b :: tail) u).1 = (b :: tail).length := by
          simp [blockIdxRev, hu]
        have hbv : (blockIdxRev (a :: b :: tail) v).1 = (b :: tail).length := by
          simp [blockIdxRev, hv]
        have hdu : (disjointUnionClique (cGraphRev (b :: tail)) a).Adj u v ↔ u ≠ v := by
          simp only [disjointUnionClique, hu, hv, ↓reduceDIte]
          exact Iff.rfl
        rw [hdu, hbu, hbv]
        simp only [List.length_cons, ↓reduceIte]
        by_cases hneq : u = v
        · subst hneq; simp
        · simp only [hneq, ne_eq, not_false_eq_true, not_true_eq_false, and_false, false_iff,
            true_and]
          intro h
          by_cases hp : (tail.length + 1) % 2 = 0
          · have := h.2 hp; omega
          · exact hp (h.1 (by omega))

/-- **Block adjacency characterization (Proposition 4.2 of arXiv:2610.08599):**
For any even-length creation sequence `α`, two vertices `u, v` of `cGraph α` in 0-indexed blocks
`i = blockIdx α u` and `j = blockIdx α v` are adjacent if and only if:
- `u ≠ v` and `Even i.1`, when `i = j` (1-indexed odd blocks are cliques, even blocks independent);
- `Odd (max i.1 j.1)`, when `i ≠ j` (adjacent iff the larger block index is 1-indexed even). -/
theorem cGraph_adj_iff (α : List ℕ) (heven : Even α.length) (u v : Fin α.sum) :
    (cGraph α).Adj u v ↔
      if (blockIdx α u).1 = (blockIdx α v).1 then
        u ≠ v ∧ Even (blockIdx α u).1
      else
        Odd (max (blockIdx α u).1 (blockIdx α v).1) := by
  have hlen : α.reverse.length % 2 = 0 := by
    rw [List.length_reverse]
    obtain ⟨t, ht⟩ := heven
    omega
  change (cGraphRev α.reverse).Adj (u.cast (sumRev_reverse α).symm) (v.cast (sumRev_reverse α).symm) ↔ _
  rw [cGraphRev_adj_iff]
  have hbu : (blockIdxRev α.reverse (u.cast (sumRev_reverse α).symm)).1 = (blockIdx α u).1 := rfl
  have hbv : (blockIdxRev α.reverse (v.cast (sumRev_reverse α).symm)).1 = (blockIdx α v).1 := rfl
  have hne : u.cast (sumRev_reverse α).symm ≠ v.cast (sumRev_reverse α).symm ↔ u ≠ v := by
    simp [Fin.ext_iff]
  rw [hbu, hbv, hne, hlen]
  split_ifs with h
  · simp [Nat.even_iff]
  · have huv : u ≠ v := by intro heq; subst heq; exact h rfl
    simp [huv, Nat.odd_iff]

/-- Distance formula for any graph containing a universal vertex `top`. -/
private lemma dist_eq_of_universal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (top : V) (htop : ∀ x, x ≠ top → G.Adj x top) (u v : V) :
    G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  split_ifs with huv hadj
  · subst huv; exact SimpleGraph.dist_self
  · exact (SimpleGraph.dist_eq_one_iff_adj).2 hadj
  · have hge2 : 2 ≤ G.dist u v := by
      have hpos : 0 < G.dist u v := by
        refine SimpleGraph.Reachable.pos_dist_of_ne ?_ huv
        by_cases hut : u = top
        · subst hut
          exact (htop v (Ne.symm huv)).symm.reachable
        · by_cases hvt : v = top
          · subst hvt
            exact (htop u hut).reachable
          · exact (htop u hut).reachable.trans (htop v hvt).symm.reachable
      have hne1 : G.dist u v ≠ 1 := by
        intro h1
        exact hadj (SimpleGraph.dist_eq_one_iff_adj.1 h1)
      omega
    have hle2 : G.dist u v ≤ 2 := by
      have hut : u ≠ top := by
        intro h; subst h; exact hadj (htop v (Ne.symm huv)).symm
      have hvt : v ≠ top := by
        intro h; subst h; exact hadj (htop u hut)
      let w : G.Walk u v :=
        SimpleGraph.Walk.cons (htop u hut) (SimpleGraph.Walk.cons (htop v hvt).symm .nil)
      exact (G.dist_le w).trans_eq rfl
    omega

/-- Any graph with a universal vertex is connected. -/
private lemma connected_of_universal {V : Type*} (G : SimpleGraph V) (top : V)
    (htop : ∀ x, x ≠ top → G.Adj x top) : G.Connected :=
  @SimpleGraph.Connected.mk _ G (fun u v => by
    by_cases hu : u = top
    · subst u
      by_cases hv : v = top
      · subst v; exact SimpleGraph.Reachable.refl _
      · exact (htop v hv).symm.reachable
    · by_cases hv : v = top
      · subst v; exact (htop u hu).reachable
      · exact (htop u hu).reachable.trans (htop v hv).symm.reachable) ⟨top⟩

/-- Master row formula for $D^Q(G)$ on any graph of diameter at most $2$:
$(D^Q(G)\, f)(u) = (\operatorname{Tr}(u) - 2)\, f(u) + 2 \sum_v f(v) - \sum_{v \in N(u)} f(v)$. -/
private lemma dq_mulVec_of_diam_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdist : ∀ u v, G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2)
    (f : V → ℝ) (u : V) :
    (distSignlessLaplacian G).mulVec f u =
      ((transmission G u : ℝ) - 2) * f u + 2 * (∑ v : V, f v) -
        ∑ v : V, if G.Adj u v then f v else 0 := by
  have h1 : (distSignlessLaplacian G).mulVec f u =
      ∑ v : V, (if u = v then (transmission G u : ℝ) else if G.Adj u v then 1 else 2) * f v := by
    simp only [Matrix.mulVec, dotProduct, distSignlessLaplacian, Matrix.add_apply,
      Matrix.diagonal_apply, distMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hdist u v]
    split_ifs <;> simp
  rw [h1]
  have hterm : ∀ v : V,
      (if u = v then (transmission G u : ℝ) else if G.Adj u v then 1 else 2) * f v =
        (if u = v then ((transmission G u : ℝ) - 2) * f v else 0) + 2 * f v -
          (if G.Adj u v then f v else 0) := by
    intro v
    by_cases huv : u = v
    · subst huv
      simp
      ring
    · by_cases hadj : G.Adj u v
      · simp [huv, hadj]; ring
      · simp [huv, hadj]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]

/-- Transmission formula for any graph of diameter at most $2$:
$\operatorname{Tr}(u) = 2(|V| - 1) - \deg(u)$. -/
private lemma transmission_of_diam_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdist : ∀ u v, G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2)
    (u : V) :
    transmission G u + G.degree u = 2 * (Fintype.card V - 1) := by
  have hdeg : G.degree u = ∑ v : V, if G.Adj u v then 1 else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  have htr : transmission G u = ∑ v : V, if u = v then 0 else if G.Adj u v then 1 else 2 := by
    simp only [transmission, hdist]
  rw [htr, hdeg, ← Finset.sum_add_distrib]
  have hsum : (∑ v : V, ((if u = v then 0 else if G.Adj u v then 1 else 2) +
      (if G.Adj u v then 1 else 0))) = ∑ v : V, if u = v then 0 else 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : G.Adj u v <;> simp [huv, hadj]
  rw [hsum]
  have hcard : ∑ v : V, (if u = v then (0 : ℕ) else 2) = 2 * (Fintype.card V - 1) := by
    have hsplit : (∑ v : V, (2 : ℕ)) =
        (∑ v : V, if u = v then (2 : ℕ) else 0) + ∑ v : V, if u = v then (0 : ℕ) else 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hsplit
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
    omega
  exact hcard

/-- If every pair of vertices is comparable in the vicinal preorder and `V` is nonempty, then
the Dilworth number equals `1` (and every vicinal antichain has cardinality at most `1`). -/
private lemma dilworthNumber_eq_one_of_total {V : Type*} [Nonempty V] (G : SimpleGraph V)
    (htot : ∀ u v : V, VicinalLe G u v ∨ VicinalLe G v u) :
    dilworthNumber G = 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨fun _ => Set.univ, fun _ u _ v _ => htot u v, fun v => ⟨0, trivial⟩⟩
  · apply le_csInf
    · exact ⟨1, fun _ => Set.univ, fun _ u _ v _ => htot u v, fun v => ⟨0, trivial⟩⟩
    · rintro k ⟨C, _, hcov⟩
      by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      obtain ⟨v⟩ := ‹Nonempty V›
      obtain ⟨i, _⟩ := hcov v
      exact Fin.elim0 i

/-- Two linearly independent eigenvectors for eigenvalue `θ` imply `2 ≤ dqEigenspaceMult G θ`. -/
private lemma two_le_dqEigenspaceMult_of_vecs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℝ) (u w : V → ℝ)
    (hu : (distSignlessLaplacian G).mulVec u = θ • u)
    (hw : (distSignlessLaplacian G).mulVec w = θ • w)
    (hli : LinearIndependent ℝ ![u, w]) :
    2 ≤ dqEigenspaceMult G θ := by
  let E := Module.End.eigenspace (distSignlessLaplacian G).toLin' θ
  have huE : u ∈ E := by
    rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.toLin'_apply] using hu
  have hwE : w ∈ E := by
    rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.toLin'_apply] using hw
  let f : Fin 2 → E := ![⟨u, huE⟩, ⟨w, hwE⟩]
  have hf : LinearIndependent ℝ f := by
    have hcomp : (E.subtype ∘ f) = ![u, w] := by
      ext i v
      fin_cases i <;> rfl
    rw [← hcomp] at hli
    exact LinearIndependent.of_comp E.subtype hli
  have hcard := hf.fintype_card_le_finrank
  simpa [dqEigenspaceMult] using hcard

end GeneralLemmas

/-! ### Infinite counterexample family $G_k = C(k, 1, \dots, 1)$ ($k \ge 1$) -/

section InfiniteFamily

private lemma sumRev_replicate_one_append (t k : ℕ) :
    sumRev (List.replicate t 1 ++ [k]) = k + t := by
  induction t with
  | zero => simp [sumRev]
  | succ t ih =>
    simp only [List.replicate_succ, List.cons_append, sumRev, ih]
    omega

private lemma blockIdxRev_replicate_one_append (t k : ℕ)
    (v : Fin (sumRev (List.replicate t 1 ++ [k]))) :
    (blockIdxRev (List.replicate t 1 ++ [k]) v).1 = if v.1 < k then 0 else v.1 - k + 1 := by
  induction t with
  | zero =>
    have hv : v.1 < k := by simpa [sumRev] using v.2
    simp [blockIdxRev, sumRev, hv]
  | succ t ih =>
    have hsum : sumRev (List.replicate t 1 ++ [k]) = k + t := sumRev_replicate_one_append t k
    have hv_lt : v.1 < k + t + 1 := by
      have := v.2
      simp only [List.replicate_succ, List.cons_append, sumRev, hsum] at this
      exact this
    simp only [List.replicate_succ, List.cons_append, blockIdxRev]
    by_cases h : v.1 < sumRev (List.replicate t 1 ++ [k])
    · simp only [h, ↓reduceDIte, Fin.val_castSucc]
      exact ih ⟨v.1, h⟩
    · simp only [h, ↓reduceDIte, Fin.val_last, List.length_append, List.length_replicate,
        List.length_singleton]
      have hge : k + t ≤ v.1 := by omega
      have heq : v.1 = k + t := by omega
      split_ifs <;> omega

private lemma counterexampleSeq_sum (k : ℕ) : (counterexampleSeq k).sum = 3 * k + 5 := by
  simp [counterexampleSeq]
  omega

private lemma counterexampleSeq_length (k : ℕ) : (counterexampleSeq k).length = 2 * k + 6 := by
  simp [counterexampleSeq]

private lemma counterexampleSeq_even (k : ℕ) : Even (counterexampleSeq k).length := by
  rw [counterexampleSeq_length]
  exact ⟨k + 3, by omega⟩

private lemma counterexampleSeq_pos {k : ℕ} (hk : 1 ≤ k) : ∀ a ∈ counterexampleSeq k, 0 < a := by
  intro a ha
  simp only [counterexampleSeq, List.mem_cons, List.mem_replicate] at ha
  rcases ha with rfl | ⟨_, rfl⟩
  · omega
  · omega

private lemma blockIdx_counterexampleSeq (k : ℕ) (v : Fin (counterexampleSeq k).sum) :
    (blockIdx (counterexampleSeq k) v).1 = if v.1 < k then 0 else v.1 - k + 1 := by
  unfold blockIdx
  have hrev : (counterexampleSeq k).reverse = List.replicate (2 * k + 5) 1 ++ [k] := by
    simp [counterexampleSeq]
  change (blockIdxRev (counterexampleSeq k).reverse
    (v.cast (sumRev_reverse (counterexampleSeq k)).symm)).1 = _
  generalize_proofs hpf
  revert hpf
  rw [hrev]
  intro hpf
  exact blockIdxRev_replicate_one_append (2 * k + 5) k (v.cast hpf)

private lemma cGraph_counterexample_adj (k : ℕ) (u v : Fin (counterexampleSeq k).sum) :
    (cGraph (counterexampleSeq k)).Adj u v ↔
      let bu := if u.1 < k then 0 else u.1 - k + 1
      let bv := if v.1 < k then 0 else v.1 - k + 1
      if bu = bv then u ≠ v ∧ Even bu else Odd (max bu bv) := by
  rw [cGraph_adj_iff (counterexampleSeq k) (counterexampleSeq_even k) u v]
  simp only [blockIdx_counterexampleSeq]

/-- The last vertex `3*k + 4` is universal in `cGraph (counterexampleSeq k)`. -/
private lemma universal_last_counterexample (k : ℕ) :
    let top : Fin (counterexampleSeq k).sum := ⟨3 * k + 4, by rw [counterexampleSeq_sum]; omega⟩
    ∀ x, x ≠ top → (cGraph (counterexampleSeq k)).Adj x top := by
  intro top x hx
  rw [cGraph_counterexample_adj]
  have hxlt : x.1 < 3 * k + 4 := by
    have h1 : x.1 < 3 * k + 5 := counterexampleSeq_sum k ▸ x.2
    have h2 : x.1 ≠ 3 * k + 4 := fun h => hx (Fin.ext h)
    omega
  have htop_ge : ¬ (3 * k + 4 < k) := by omega
  have htop_b : (if 3 * k + 4 < k then 0 else 3 * k + 4 - k + 1) = 2 * k + 5 := by
    simp [htop_ge]; omega
  dsimp only
  rw [htop_b]
  have hbx_lt : (if x.1 < k then 0 else x.1 - k + 1) < 2 * k + 5 := by
    split_ifs <;> omega
  rw [ite_eq_right (Nat.ne_of_lt hbx_lt), max_eq_right (Nat.le_of_lt hbx_lt)]
  exact ⟨k + 2, by omega⟩

private lemma counterexample_connected (k : ℕ) : (cGraph (counterexampleSeq k)).Connected :=
  connected_of_universal _ _ (universal_last_counterexample k)

private lemma counterexample_dist (k : ℕ) [DecidableRel (cGraph (counterexampleSeq k)).Adj]
    (u v : Fin (counterexampleSeq k).sum) :
    (cGraph (counterexampleSeq k)).dist u v =
      if u = v then 0 else if (cGraph (counterexampleSeq k)).Adj u v then 1 else 2 :=
  dist_eq_of_universal _ _ (universal_last_counterexample k) u v

/-- Explicit closed-form degree of every vertex in `cGraph (counterexampleSeq k)`. -/
private lemma counterexample_degree (k : ℕ) [DecidableRel (cGraph (counterexampleSeq k)).Adj]
    (u : Fin (counterexampleSeq k).sum) :
    (cGraph (counterexampleSeq k)).degree u =
      let b := if u.1 < k then 0 else u.1 - k + 1
      if b = 0 then 2 * k + 2
      else if b = 1 then 2 * k + 2
      else if b % 2 = 0 then k + 3 - b / 2
      else 2 * k + 2 + b / 2 := by
  let n := (counterexampleSeq k).sum
  have hn : n = 3 * k + 5 := counterexampleSeq_sum k
  have hu_lt : u.1 < 3 * k + 5 := hn ▸ u.2
  -- Compute degree by counting Finset.filter over Finset.range (3*k + 5)
  have hdeg_eq : (cGraph (counterexampleSeq k)).degree u =
      ((Finset.univ : Finset (Fin n)).filter fun v => (cGraph (counterexampleSeq k)).Adj u v).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg_eq]
  -- Count odd indices in a range [a, 2*k+5]
  have hcard_fin : ∀ (P : ℕ → Prop) [DecidablePred P],
      ((Finset.univ : Finset (Fin n)).filter fun v => P v.1).card =
        ((Finset.range (3 * k + 5)).filter P).card := by
    intro P _
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hv ⊢
      exact ⟨hn ▸ v.2, hv⟩
    · intro v₁ _ v₂ _ h; exact Fin.ext h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      exact ⟨⟨x, hn.symm ▸ hx.1⟩, by simp [hx.2], rfl⟩
  -- Helper: number of x in [lo, hi) with (x - k) % 2 = 0 (for lo ≥ k, hi = 3*k+5)
  have hcount_even_shift : ∀ m : ℕ,
      ((Finset.range (2 * m)).filter fun t => t % 2 = 0).card = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Finset.range_add_one, Finset.range_add_one]
      simp only [Finset.filter_insert]
      have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * m) % 2 = 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp), ih]
  have hcount_range_odd_b : ∀ r : ℕ, r ≤ k + 3 →
      ((Finset.range (3 * k + 5)).filter fun x => k + 2 * r ≤ x ∧ (x - k) % 2 = 0).card =
        k + 3 - r := by
    intro r hr
    have hbij : ((Finset.range (3 * k + 5)).filter fun x => k + 2 * r ≤ x ∧ (x - k) % 2 = 0).card =
        ((Finset.range (2 * (k + 3 - r))).filter fun t => t % 2 = 0).card := by
      refine Finset.card_bij (fun x _ => x - (k + 2 * r)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
        omega
      · intro x₁ hx₁ x₂ hx₂ h
        simp only [Finset.mem_filter] at hx₁ hx₂
        omega
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        refine ⟨k + 2 * r + t, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
    rw [hbij, hcount_even_shift]
  set b := if u.1 < k then 0 else u.1 - k + 1 with hb_def
  by_cases hb0 : b = 0
  · have huk : u.1 < k := by by_contra h; simp [hb_def, h] at hb0
    have hfilt : ((Finset.univ : Finset (Fin n)).filter fun v =>
        (cGraph (counterexampleSeq k)).Adj u v).card =
        ((Finset.range (3 * k + 5)).filter fun x =>
          (x < k ∧ x ≠ u.1) ∨ (k ≤ x ∧ (x - k) % 2 = 0)).card := by
      rw [← hcard_fin]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cGraph_counterexample_adj]
      dsimp only
      simp only [huk, ↓reduceIte]
      by_cases hvk : v.1 < k
      · simp only [hvk, ↓reduceIte]
        constructor
        · rintro ⟨hne, _⟩; exact Or.inl ⟨trivial, fun h => hne (Fin.ext h.symm)⟩
        · rintro (⟨_, hne⟩ | ⟨hge, _⟩)
          · exact ⟨fun h => hne (congrArg Fin.val h).symm, ⟨0, rfl⟩⟩
          · omega
      · have hne : (0 : ℕ) ≠ v.1 - k + 1 := by omega
        simp only [hvk, ↓reduceIte, hne, max_eq_right (Nat.zero_le _), Nat.odd_iff, false_and,
          false_or]
        constructor <;> intro h <;> omega
    rw [hfilt, ite_eq_left hb0]
    have hdisj : Disjoint ((Finset.range (3 * k + 5)).filter fun x => x < k ∧ x ≠ u.1)
        ((Finset.range (3 * k + 5)).filter fun x => k ≤ x ∧ (x - k) % 2 = 0) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hunion : ((Finset.range (3 * k + 5)).filter fun x =>
        (x < k ∧ x ≠ u.1) ∨ (k ≤ x ∧ (x - k) % 2 = 0)) =
        ((Finset.range (3 * k + 5)).filter fun x => x < k ∧ x ≠ u.1) ∪
        ((Finset.range (3 * k + 5)).filter fun x => k ≤ x ∧ (x - k) % 2 = 0) := by
      ext x; simp [and_or_left]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hc1 : ((Finset.range (3 * k + 5)).filter fun x => x < k ∧ x ≠ u.1).card = k - 1 := by
      have heq : ((Finset.range (3 * k + 5)).filter fun x => x < k ∧ x ≠ u.1) =
          (Finset.range k).erase u.1 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]; omega
      rw [heq, Finset.card_erase_of_mem (Finset.mem_range.2 huk), Finset.card_range]
    have hc2 := hcount_range_odd_b 0 (by omega)
    simp only [mul_zero, add_zero, Nat.sub_zero] at hc2
    rw [hc1, hc2]
    omega
  · have huk : ¬ (u.1 < k) := by intro h; simp [hb_def, h] at hb0
    have hbval : b = u.1 - k + 1 := by simp [hb_def, huk]
    by_cases hb1 : b = 1
    · have hu_eq : u.1 = k := by omega
      have hfilt : ((Finset.univ : Finset (Fin n)).filter fun v =>
          (cGraph (counterexampleSeq k)).Adj u v).card =
          ((Finset.range (3 * k + 5)).filter fun x =>
            x < k ∨ (k + 2 ≤ x ∧ (x - k) % 2 = 0)).card := by
        rw [← hcard_fin]
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [cGraph_counterexample_adj]
        dsimp only
        rw [← hb_def, hb1]
        by_cases hvk : v.1 < k
        · simp [hvk]
        · by_cases hv1 : v.1 = k
          · have hv_eq : v = u := Fin.ext (by omega)
            subst v
            have h1 : (if u.1 < k then 0 else u.1 - k + 1) = 1 := by omega
            rw [h1, ite_eq_left rfl]
            simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_or]
            omega
          · have hne : (1 : ℕ) ≠ v.1 - k + 1 := by omega
            simp only [hvk, ↓reduceIte, false_or]
            rw [ite_eq_right hne, max_eq_right (by omega), Nat.odd_iff]
            constructor <;> intro h <;> omega
      rw [hfilt, ite_eq_right hb0, ite_eq_left hb1]
      have hdisj : Disjoint ((Finset.range (3 * k + 5)).filter fun x => x < k)
          ((Finset.range (3 * k + 5)).filter fun x => k + 2 ≤ x ∧ (x - k) % 2 = 0) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
      have hunion : ((Finset.range (3 * k + 5)).filter fun x =>
          x < k ∨ (k + 2 ≤ x ∧ (x - k) % 2 = 0)) =
          ((Finset.range (3 * k + 5)).filter fun x => x < k) ∪
          ((Finset.range (3 * k + 5)).filter fun x => k + 2 ≤ x ∧ (x - k) % 2 = 0) := by
        ext x; simp [and_or_left]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hc1 : ((Finset.range (3 * k + 5)).filter fun x => x < k).card = k := by
        have heq : ((Finset.range (3 * k + 5)).filter fun x => x < k) = Finset.range k := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [heq, Finset.card_range]
      have hc2 := hcount_range_odd_b 1 (by omega)
      rw [hc1, hc2]
      omega
    · by_cases hbeven : b % 2 = 0
      · set j := b / 2
        have hj_lo : 1 ≤ j := by omega
        have hj_hi : j ≤ k + 2 := by omega
        have hb_eq : b = 2 * j := by omega
        have hu_eq : u.1 = k + 2 * j - 1 := by omega
        have hfilt : ((Finset.univ : Finset (Fin n)).filter fun v =>
            (cGraph (counterexampleSeq k)).Adj u v).card =
            ((Finset.range (3 * k + 5)).filter fun x =>
              k + 2 * j ≤ x ∧ (x - k) % 2 = 0).card := by
          rw [← hcard_fin]
          congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [cGraph_counterexample_adj]
          dsimp only
          rw [← hb_def, hb_eq]
          by_cases hvk : v.1 < k
          · simp only [hvk, ↓reduceIte]
            rw [ite_eq_right (by omega), max_eq_left (by omega)]
            simp [Nat.odd_iff]
            omega
          · simp only [hvk, ↓reduceIte]
            by_cases heqv : 2 * j = v.1 - k + 1
            · rw [ite_eq_left heqv]
              have hv_eq : v = u := Fin.ext (by omega)
              subst hv_eq; simp; omega
            · rw [ite_eq_right heqv, Nat.odd_iff]
              by_cases hgt : 2 * j < v.1 - k + 1
              · rw [max_eq_right (Nat.le_of_lt hgt)]
                constructor <;> intro h <;> omega
              · rw [max_eq_left (by omega)]
                constructor <;> intro h <;> omega
        rw [hfilt, ite_eq_right hb0, ite_eq_right hb1, ite_eq_left hbeven]
        exact hcount_range_odd_b j (by omega)
      · set j := b / 2
        have hj_lo : 1 ≤ j := by omega
        have hj_hi : j ≤ k + 2 := by omega
        have hb_eq : b = 2 * j + 1 := by omega
        have hu_eq : u.1 = k + 2 * j := by omega
        have hfilt : ((Finset.univ : Finset (Fin n)).filter fun v =>
            (cGraph (counterexampleSeq k)).Adj u v).card =
            ((Finset.range (3 * k + 5)).filter fun x =>
              x < k + 2 * j ∨ (k + 2 * (j + 1) ≤ x ∧ (x - k) % 2 = 0)).card := by
          rw [← hcard_fin]
          congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [cGraph_counterexample_adj]
          dsimp only
          rw [← hb_def, hb_eq]
          by_cases hvk : v.1 < k
          · simp only [hvk, ↓reduceIte]
            rw [ite_eq_right (by omega), max_eq_left (by omega)]
            simp only [Nat.odd_iff]
            omega
          · simp only [hvk, ↓reduceIte]
            by_cases heqv : 2 * j + 1 = v.1 - k + 1
            · rw [ite_eq_left heqv]
              have hv_eq : v = u := Fin.ext (by omega)
              subst hv_eq; simp; omega
            · rw [ite_eq_right heqv, Nat.odd_iff]
              by_cases hgt : 2 * j + 1 < v.1 - k + 1
              · rw [max_eq_right (Nat.le_of_lt hgt)]
                constructor <;> intro h <;> omega
              · rw [max_eq_left (by omega)]
                constructor <;> intro h <;> omega
        rw [hfilt, ite_eq_right hb0, ite_eq_right hb1, ite_eq_right hbeven]
        have hdisj : Disjoint ((Finset.range (3 * k + 5)).filter fun x => x < k + 2 * j)
            ((Finset.range (3 * k + 5)).filter fun x =>
              k + 2 * (j + 1) ≤ x ∧ (x - k) % 2 = 0) := by
          rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
        have hunion : ((Finset.range (3 * k + 5)).filter fun x =>
            x < k + 2 * j ∨ (k + 2 * (j + 1) ≤ x ∧ (x - k) % 2 = 0)) =
            ((Finset.range (3 * k + 5)).filter fun x => x < k + 2 * j) ∪
            ((Finset.range (3 * k + 5)).filter fun x =>
              k + 2 * (j + 1) ≤ x ∧ (x - k) % 2 = 0) := by
          ext x; simp [and_or_left]
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hc1 : ((Finset.range (3 * k + 5)).filter fun x => x < k + 2 * j).card = k + 2 * j := by
          have heq : ((Finset.range (3 * k + 5)).filter fun x => x < k + 2 * j) =
              Finset.range (k + 2 * j) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [heq, Finset.card_range]
        have hc2 := hcount_range_odd_b (j + 1) (by omega)
        rw [hc1, hc2]
        omega

/-- Explicit closed-form transmission of every vertex in `cGraph (counterexampleSeq k)`. -/
private lemma counterexample_transmission (k : ℕ) (u : Fin (counterexampleSeq k).sum) :
    transmission (cGraph (counterexampleSeq k)) u =
      let b := if u.1 < k then 0 else u.1 - k + 1
      if b = 0 then 4 * k + 6
      else if b = 1 then 4 * k + 6
      else if b % 2 = 0 then 5 * k + 5 + b / 2
      else 4 * k + 6 - b / 2 := by
  classical
  have htr := transmission_of_diam_le_two (cGraph (counterexampleSeq k)) (counterexample_dist k) u
  have hdeg := counterexample_degree k u
  have hcard : Fintype.card (Fin (counterexampleSeq k).sum) = 3 * k + 5 := by
    simp [counterexampleSeq_sum]
  rw [hcard, hdeg] at htr
  have hu_lt : u.1 < 3 * k + 5 := counterexampleSeq_sum k ▸ u.2
  dsimp only at htr ⊢
  split_ifs at htr ⊢ <;> omega

/-- Every pair of vertices in `cGraph (counterexampleSeq k)` is comparable in the vicinal preorder
(i.e. $G_k$ is a threshold graph). -/
private lemma counterexample_vicinal_total (k : ℕ) (u v : Fin (counterexampleSeq k).sum) :
    VicinalLe (cGraph (counterexampleSeq k)) u v ∨ VicinalLe (cGraph (counterexampleSeq k)) v u := by
  -- Define linear order key on blocks:
  -- even blocks ≥ 2 decrease as index increases; block 0 & 1 are in the middle;
  -- odd blocks ≥ 3 increase as index increases.
  let b : Fin (counterexampleSeq k).sum → ℕ := fun x => if x.1 < k then 0 else x.1 - k + 1
  -- Direct case analysis on the parity and relative order of b u and b v:
  have hmem : ∀ x y : Fin (counterexampleSeq k).sum,
      y ∈ (cGraph (counterexampleSeq k)).neighborSet x ↔
        if b x = b y then x ≠ y ∧ Even (b x) else Odd (max (b x) (b y)) := by
    intro x y
    exact cGraph_counterexample_adj k x y
  -- Helper: check VicinalLe x y
  have hle_even_even : ∀ x y : Fin (counterexampleSeq k).sum,
      Even (b x) → Even (b y) → b y ≤ b x → VicinalLe (cGraph (counterexampleSeq k)) x y := by
    intro x y hx hy hle w hw
    rw [Set.mem_insert_iff]
    by_cases hwy : w = y
    · exact Or.inl hwy
    · right
      rw [hmem] at hw ⊢
      by_cases hbxw : b x = b w
      · rw [ite_eq_left hbxw] at hw
        -- Since b x = b w is even, if b x = 0 then b y = 0 too!
        -- Wait: only b = 0 has > 1 vertices, so x ≠ w and b x = b w forces b x = 0!
        have hbx0 : b x = 0 := by
          by_contra h0
          have hxge : ¬ (x.1 < k) := by intro h; exact h0 (by simp [b, h])
          have hwge : ¬ (w.1 < k) := by
            intro h
            have hbw0 : b w = 0 := by simp [b, h]
            exact h0 (hbxw.trans hbw0)
          have heq : x = w := Fin.ext (by simp [b, hxge, hwge] at hbxw; omega)
          exact hw.1 heq
        have hby0 : b y = 0 := by omega
        have hbw0 : b w = 0 := by omega
        rw [ite_eq_left (by omega)]
        exact ⟨Ne.symm hwy, by rw [hby0]; exact ⟨0, rfl⟩⟩
      · rw [ite_eq_right hbxw] at hw
        -- max (b x) (b w) is odd, while b x is even, so b x < b w and Odd (b w)
        have hlt : b x < b w := by
          by_contra hle'
          rw [max_eq_left (by omega)] at hw
          exact (Nat.not_odd_iff_even.2 hx) hw
        have hbw_odd : Odd (b w) := by rwa [max_eq_right (Nat.le_of_lt hlt)] at hw
        have hlt2 : b y < b w := by omega
        rw [ite_eq_right (Nat.ne_of_lt hlt2), max_eq_right (Nat.le_of_lt hlt2)]
        exact hbw_odd
  have hle_odd_odd : ∀ x y : Fin (counterexampleSeq k).sum,
      Odd (b x) → Odd (b y) → b x ≤ b y → VicinalLe (cGraph (counterexampleSeq k)) x y := by
    intro x y hx hy hle w hw
    rw [Set.mem_insert_iff]
    by_cases hwy : w = y
    · exact Or.inl hwy
    · right
      rw [hmem] at hw ⊢
      by_cases hbxw : b x = b w
      · rw [ite_eq_left hbxw] at hw
        exact False.elim ((Nat.not_even_iff_odd.2 hx) hw.2)
      · rw [ite_eq_right hbxw] at hw
        by_cases hbyw : b y = b w
        · -- b y = b w is odd, so b y ≥ 1, hence w = y! Contradiction!
          have hyge : ¬ (y.1 < k) := by
            intro h; have : b y = 0 := by simp [b, h]
            rw [this] at hy; exact (Nat.not_odd_iff_even.2 ⟨0, rfl⟩) hy
          have hwge : ¬ (w.1 < k) := by
            intro h; have hbw0 : b w = 0 := by simp [b, h]
            have hby0 : b y = 0 := hbyw.trans hbw0
            rw [hby0] at hy; exact (Nat.not_odd_iff_even.2 ⟨0, rfl⟩) hy
          exfalso; exact hwy (Fin.ext (by simp [b, hyge, hwge] at hbyw; omega))
        · rw [ite_eq_right hbyw]
          by_cases hlt : b w < b y
          · rw [max_eq_left (Nat.le_of_lt hlt)]; exact hy
          · have hgt : b x < b w := by omega
            rw [max_eq_right (Nat.le_of_lt hgt)] at hw
            rw [max_eq_right (by omega)]
            exact hw
  have hle_even_odd : ∀ x y : Fin (counterexampleSeq k).sum,
      Even (b x) → Odd (b y) → VicinalLe (cGraph (counterexampleSeq k)) x y := by
    intro x y hx hy w hw
    rw [Set.mem_insert_iff]
    by_cases hwy : w = y
    · exact Or.inl hwy
    · right
      rw [hmem] at hw ⊢
      by_cases hbyw : b y = b w
      · have hyge : ¬ (y.1 < k) := by
          intro h; have : b y = 0 := by simp [b, h]
          rw [this] at hy; exact (Nat.not_odd_iff_even.2 ⟨0, rfl⟩) hy
        have hwge : ¬ (w.1 < k) := by
          intro h; have hbw0 : b w = 0 := by simp [b, h]
          have hby0 : b y = 0 := hbyw.trans hbw0
          rw [hby0] at hy; exact (Nat.not_odd_iff_even.2 ⟨0, rfl⟩) hy
        exfalso; exact hwy (Fin.ext (by simp [b, hyge, hwge] at hbyw; omega))
      · rw [ite_eq_right hbyw]
        by_cases hbxw : b x = b w
        · rw [ite_eq_left hbxw] at hw
          have hbx0 : b x = 0 := by
            by_contra h0
            have hxge : ¬ (x.1 < k) := by intro h; exact h0 (by simp [b, h])
            have hwge : ¬ (w.1 < k) := by
              intro h; have hbw0 : b w = 0 := by simp [b, h]
              exact h0 (hbxw.trans hbw0)
            exact hw.1 (Fin.ext (by simp [b, hxge, hwge] at hbxw; omega))
          have hbw0 : b w = 0 := by omega
          rw [hbw0, max_eq_left (Nat.zero_le _)]
          exact hy
        · rw [ite_eq_right hbxw] at hw
          have hlt : b x < b w := by
            by_contra hle'
            rw [max_eq_left (by omega)] at hw
            exact (Nat.not_odd_iff_even.2 hx) hw
          have hbw_odd : Odd (b w) := by rwa [max_eq_right (Nat.le_of_lt hlt)] at hw
          by_cases hlt2 : b w < b y
          · rw [max_eq_left (Nat.le_of_lt hlt2)]; exact hy
          · rw [max_eq_right (by omega)]; exact hbw_odd
  rcases Nat.even_or_odd (b u) with hu | hu <;> rcases Nat.even_or_odd (b v) with hv | hv
  · rcases le_total (b v) (b u) with h | h
    · exact Or.inl (hle_even_even u v hu hv h)
    · exact Or.inr (hle_even_even v u hv hu h)
  · exact Or.inl (hle_even_odd u v hu hv)
  · exact Or.inr (hle_even_odd v u hv hu)
  · rcases le_total (b u) (b v) with h | h
    · exact Or.inl (hle_odd_odd u v hu hv h)
    · exact Or.inr (hle_odd_odd v u hv hu h)

private lemma counterexample_dilworth (k : ℕ) :
    dilworthNumber (cGraph (counterexampleSeq k)) = 1 :=
  @dilworthNumber_eq_one_of_total _ ⟨⟨0, by rw [counterexampleSeq_sum]; omega⟩⟩ _
    (counterexample_vicinal_total k)

/-- `4*k + 4` is not in the local block eigenvalue set $\mathcal{T}^Q(G_k)$. -/
private lemma counterexample_not_local (k : ℕ) :
    ((4 * k + 4 : ℕ) : ℝ) ∉ localDQEigenvalues (counterexampleSeq k) := by
  rintro ⟨⟨ival, hilt⟩, u, hbu, hge2, hθ⟩
  have hi0 : ival = 0 := by
    cases ival with
    | zero => rfl
    | succ m =>
      have hval : (counterexampleSeq k)[m + 1]'hilt = 1 := by simp [counterexampleSeq]
      change 2 ≤ (counterexampleSeq k)[m + 1]'hilt at hge2
      omega
  have hbu0 : (if u.1 < k then 0 else u.1 - k + 1) = 0 := by
    have := congrArg Fin.val hbu
    simp only [blockIdx_counterexampleSeq] at this
    exact this.trans hi0
  have htr := counterexample_transmission k u
  dsimp only at htr
  rw [hbu0, ite_eq_left rfl] at htr
  rw [htr] at hθ
  have hev : Even (⟨ival, hilt⟩ : Fin (counterexampleSeq k).length).1 := by
    change Even ival; rw [hi0]; exact ⟨0, rfl⟩
  rw [ite_eq_left hev] at hθ
  have : (4 * k + 4 : ℝ) = (4 * k + 6 : ℝ) - 1 := by push_cast at hθ ⊢; exact hθ
  linarith

/-- Even under the stronger merged twin-class local eigenvalue definition, `4*k + 4` is NOT a
twin-class local eigenvalue of $G_k$. -/
private lemma counterexample_not_twinLocal {k : ℕ} (hk : 1 ≤ k) :
    ((4 * k + 4 : ℕ) : ℝ) ∉ twinLocalDQEigenvalues (cGraph (counterexampleSeq k)) := by
  classical
  rintro ⟨u, v, ⟨huv, htwin⟩, hθ⟩
  -- Twins must have equal degree!
  have hdeg_eq : (cGraph (counterexampleSeq k)).degree u =
      (cGraph (counterexampleSeq k)).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : ((cGraph (counterexampleSeq k)).neighborFinset u).erase v =
        ((cGraph (counterexampleSeq k)).neighborFinset v).erase u := by
      ext w
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      have := Set.ext_iff.1 htwin w
      simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff] at this
      tauto
    by_cases hadj : (cGraph (counterexampleSeq k)).Adj u v
    · have hu_mem : v ∈ (cGraph (counterexampleSeq k)).neighborFinset u := by
        rwa [SimpleGraph.mem_neighborFinset]
      have hv_mem : u ∈ (cGraph (counterexampleSeq k)).neighborFinset v := by
        rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm
      have h1 := Finset.card_erase_add_one hu_mem
      have h2 := Finset.card_erase_add_one hv_mem
      rw [hset] at h1
      omega
    · have hu_nmem : v ∉ (cGraph (counterexampleSeq k)).neighborFinset u := by
        simp [SimpleGraph.mem_neighborFinset, hadj]
      have hv_nmem : u ∉ (cGraph (counterexampleSeq k)).neighborFinset v := by
        simp [SimpleGraph.mem_neighborFinset, hadj, SimpleGraph.adj_comm]
      have h1 := Finset.erase_eq_of_notMem hu_nmem
      have h2 := Finset.erase_eq_of_notMem hv_nmem
      rw [h1, h2] at hset
      rw [hset]
  -- Every vertex outside blocks 0 and 1 has a pairwise distinct degree ≠ 2*k+2!
  have hdu := counterexample_degree k u
  have hdv := counterexample_degree k v
  have hu_lt : u.1 < 3 * k + 5 := counterexampleSeq_sum k ▸ u.2
  have hv_lt : v.1 < 3 * k + 5 := counterexampleSeq_sum k ▸ v.2
  set bu := if u.1 < k then 0 else u.1 - k + 1 with hbu_def
  set bv := if v.1 < k then 0 else v.1 - k + 1 with hbv_def
  have hbu_le_max : bu ≤ 2 * k + 5 := by simp only [hbu_def]; split_ifs <;> omega
  have hbv_le_max : bv ≤ 2 * k + 5 := by simp only [hbv_def]; split_ifs <;> omega
  dsimp only at hdu hdv
  -- Show bu ≤ 1 (otherwise degree uniquely determines block, forcing u = v)
  have hbu_le1 : bu ≤ 1 := by
    by_contra hgt
    have hbu_ge2 : 2 ≤ bu := by omega
    have hu_ge : ¬ (u.1 < k) := by intro h; simp [hbu_def, h] at hbu_ge2
    have hbu_val : bu = u.1 - k + 1 := by simp [hbu_def, hu_ge]
    rw [hdu, hdv] at hdeg_eq
    have hbu_eq_bv : bu = bv := by
      split_ifs at hdeg_eq <;> omega
    have hv_ge : ¬ (v.1 < k) := by intro h; simp [hbv_def, h] at hbu_eq_bv; omega
    have hbv_val : bv = v.1 - k + 1 := by simp [hbv_def, hv_ge]
    exact huv (Fin.ext (by omega))
  -- And similarly v is in block 0 or 1, and u ≠ v implies Adj u v!
  have hbv_le1 : bv ≤ 1 := by
    by_contra hgt
    have hbv_ge2 : 2 ≤ bv := by omega
    rw [hdu, hdv] at hdeg_eq
    split_ifs at hdeg_eq <;> omega
  have hadj_uv : (cGraph (counterexampleSeq k)).Adj u v := by
    rw [cGraph_counterexample_adj]
    dsimp only
    rw [← hbu_def, ← hbv_def]
    by_cases heq : bu = bv
    · rw [ite_eq_left heq]
      refine ⟨huv, ?_⟩
      have hbu0 : bu = 0 := by
        by_contra h0
        have hbu1 : bu = 1 := by omega
        have hbv1 : bv = 1 := by omega
        have hu_ge : ¬ (u.1 < k) := by intro h; simp [hbu_def, h] at hbu1
        have hv_ge : ¬ (v.1 < k) := by intro h; simp [hbv_def, h] at hbv1
        have h1 : u.1 - k + 1 = 1 := by simpa [hbu_def, hu_ge] using hbu1
        have h2 : v.1 - k + 1 = 1 := by simpa [hbv_def, hv_ge] using hbv1
        exact huv (Fin.ext (by omega))
      rw [hbu0]; exact ⟨0, rfl⟩
    · rw [ite_eq_right heq]
      have hmax : max bu bv = 1 := by omega
      rw [hmax]; exact ⟨0, by omega⟩
  have htr := counterexample_transmission k u
  dsimp only at htr
  rw [← hbu_def] at htr
  have htr_val : transmission (cGraph (counterexampleSeq k)) u = 4 * k + 6 := by
    rw [htr]; split_ifs <;> omega
  rcases hθ with ⟨_, hθ⟩ | ⟨hnadj, _⟩
  · rw [htr_val] at hθ
    have : (4 * k + 4 : ℝ) = (4 * k + 6 : ℝ) - 1 := by push_cast at hθ ⊢; exact hθ
    linarith
  · exact hnadj hadj_uv

/-- First explicit eigenvector `u_k` of $D^Q(G_k)$ for eigenvalue $4k + 4$. -/
private def eigVec1 (k : ℕ) (x : Fin (counterexampleSeq k).sum) : ℝ :=
  let b := if x.1 < k then 0 else x.1 - k + 1
  if b = 0 then -1
  else if b = 1 then -1
  else if b = 2 then 1
  else if b = 3 then (k : ℝ)
  else 0

/-- Second explicit eigenvector `w_k` of $D^Q(G_k)$ for eigenvalue $4k + 4$. -/
private def eigVec2 (k : ℕ) (x : Fin (counterexampleSeq k).sum) : ℝ :=
  let b := if x.1 < k then 0 else x.1 - k + 1
  if b = 0 then ((k : ℝ) + 1)
  else if b = 1 then ((k : ℝ) + 1)
  else if b = 2 then -((k : ℝ) + 1)
  else if b = 3 then 0
  else if b % 2 = 0 then -(k : ℝ)
  else (k : ℝ)

private lemma sum_fin_eq_sum_range {n : ℕ} (m : ℕ) (h : n = m) (f : ℕ → ℝ) :
    (∑ x : Fin n, f x.1) = ∑ i ∈ Finset.range m, f i := by
  subst h
  rw [Fin.sum_univ_eq_sum_range]

/-- Helper: sum of a constant over `range k` with one element zeroed out. -/
private lemma sum_range_ite_eq_zero {k u : ℕ} (hu : u < k) (c : ℝ) :
    (∑ x ∈ Finset.range k, if x = u then (0 : ℝ) else c) = ((k : ℝ) - 1) * c := by
  have h1 : (∑ _x ∈ Finset.range k, c) =
      (∑ x ∈ Finset.range k, if x = u then c else 0) +
      (∑ x ∈ Finset.range k, if x = u then (0 : ℝ) else c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_range.2 hu, ↓reduceIte] at h1
  linarith

/-- Helper: sum of an alternating 2-periodic sequence on `range (2 * r)`. -/
private lemma sum_piecewise_tail (a b_val : ℝ) (r : ℕ) :
    (∑ t ∈ Finset.range (2 * r), if t % 2 = 0 then a else b_val) = (r : ℝ) * (a + b_val) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (2 * r + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * r) % 2 = 0 := by omega
    simp only [h1, h2, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring

private lemma eigVec1_sum (k : ℕ) : ∑ x : Fin (counterexampleSeq k).sum, eigVec1 k x = 0 := by
  let f : ℕ → ℝ := fun x =>
    let b := if x < k then 0 else x - k + 1
    if b = 0 then -1 else if b = 1 then -1 else if b = 2 then 1 else if b = 3 then (k : ℝ) else 0
  change (∑ x : Fin (counterexampleSeq k).sum, f x.1) = 0
  rw [sum_fin_eq_sum_range (3 * k + 5) (counterexampleSeq_sum k) f]
  have hsplit : Finset.range (3 * k + 5) =
      Finset.range k ∪ Finset.Ico k (k + 3) ∪ Finset.Ico (k + 3) (3 * k + 5) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · have hs1 : ∑ x ∈ Finset.range k, f x = -(k : ℝ) := by
      have : ∀ x ∈ Finset.range k, f x = -1 := by
        intro x hx; simp only [Finset.mem_range] at hx; simp [f, hx]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range]
      simp
    have hs2 : ∑ x ∈ Finset.Ico k (k + 3), f x = (k : ℝ) := by
      have hico : Finset.Ico k (k + 3) = {k, k + 1, k + 2} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hico]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      have hk0 : f k = -1 := by simp [f]
      have hk1 : f (k + 1) = 1 := by
        have h1 : ¬ (k + 1 < k) := by omega
        simp [f, h1]
      have hk2 : f (k + 2) = (k : ℝ) := by
        have h1 : ¬ (k + 2 < k) := by omega
        simp [f, h1]
      rw [hk0, hk1, hk2]; ring
    have hs3 : ∑ x ∈ Finset.Ico (k + 3) (3 * k + 5), f x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_Ico] at hx
      have h1 : ¬ (x < k) := by omega
      have hne0 : x - k ≠ 0 := by omega
      have hne2 : x - k + 1 ≠ 2 := by omega
      have hne3 : x - k + 1 ≠ 3 := by omega
      simp [f, h1, hne0, hne2, hne3]
    rw [hs1, hs2, hs3]; ring
  · rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  · rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega

private lemma eigVec2_sum (k : ℕ) :
    ∑ x : Fin (counterexampleSeq k).sum, eigVec2 k x = (k : ℝ) * ((k : ℝ) + 1) := by
  let f : ℕ → ℝ := fun x =>
    let b := if x < k then 0 else x - k + 1
    if b = 0 then ((k : ℝ) + 1)
    else if b = 1 then ((k : ℝ) + 1)
    else if b = 2 then -((k : ℝ) + 1)
    else if b = 3 then 0
    else if b % 2 = 0 then -(k : ℝ)
    else (k : ℝ)
  change (∑ x : Fin (counterexampleSeq k).sum, f x.1) = _
  rw [sum_fin_eq_sum_range (3 * k + 5) (counterexampleSeq_sum k) f]
  have hsplit : Finset.range (3 * k + 5) =
      Finset.range k ∪ Finset.Ico k (k + 3) ∪ Finset.Ico (k + 3) (3 * k + 5) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · have hs1 : ∑ x ∈ Finset.range k, f x = (k : ℝ) * ((k : ℝ) + 1) := by
      have : ∀ x ∈ Finset.range k, f x = (k : ℝ) + 1 := by
        intro x hx; simp only [Finset.mem_range] at hx; simp [f, hx]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs2 : ∑ x ∈ Finset.Ico k (k + 3), f x = 0 := by
      have hico : Finset.Ico k (k + 3) = {k, k + 1, k + 2} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hico, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      have hk0 : f k = (k : ℝ) + 1 := by simp [f]
      have hk1 : f (k + 1) = -((k : ℝ) + 1) := by
        have h1 : ¬ (k + 1 < k) := by omega
        simp [f, h1]
      have hk2 : f (k + 2) = 0 := by
        have h1 : ¬ (k + 2 < k) := by omega
        simp [f, h1]
      rw [hk0, hk1, hk2]; ring
    have hs3 : ∑ x ∈ Finset.Ico (k + 3) (3 * k + 5), f x = 0 := by
      have hbij : ∑ x ∈ Finset.Ico (k + 3) (3 * k + 5), f x =
          ∑ t ∈ Finset.range (2 * (k + 1)), if t % 2 = 0 then -(k : ℝ) else (k : ℝ) := by
        refine Finset.sum_bij (fun x _ => x - (k + 3)) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
        · intro t ht; simp only [Finset.mem_range] at ht
          exact ⟨k + 3 + t, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro x hx
          simp only [Finset.mem_Ico] at hx
          have h1 : ¬ (x < k) := by omega
          simp only [f, h1, ↓reduceIte]
          have hne0 : x - k + 1 ≠ 0 := by omega
          have hne1 : x - k + 1 ≠ 1 := by omega
          have hne2 : x - k + 1 ≠ 2 := by omega
          have hne3 : x - k + 1 ≠ 3 := by omega
          simp only [hne0, hne1, hne2, hne3, ↓reduceIte]
          have hmod : (x - k + 1) % 2 = (x - (k + 3)) % 2 := by omega
          rw [hmod]
      rw [hbij, sum_piecewise_tail]
      ring
    rw [hs1, hs2, hs3]; ring
  · rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  · rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega

/-- Helper: adjacency between two vertices in distinct blocks of `G_k`. -/
private lemma counterexample_adj_of_ne_block (k : ℕ) (u v : Fin (counterexampleSeq k).sum)
    (hne : (if u.1 < k then 0 else u.1 - k + 1) ≠ (if v.1 < k then 0 else v.1 - k + 1)) :
    (cGraph (counterexampleSeq k)).Adj u v ↔
      Odd (max (if u.1 < k then 0 else u.1 - k + 1) (if v.1 < k then 0 else v.1 - k + 1)) := by
  rw [cGraph_counterexample_adj]
  exact iff_of_eq (ite_eq_right hne)

/-- Helper: sum of `eigVec2 k` over odd blocks ≥ 2*r + 1 (i.e. indices `x ∈ [k + 2*r - 1, 3*k + 5)`
with `(x - k) % 2 = 0`). -/
private lemma eigVec2_sum_tail_odd (k r : ℕ) (hr_lo : 2 ≤ r) (hr_hi : r ≤ k + 3) :
    ∑ x ∈ Finset.Ico (k + 2 * r - 1) (3 * k + 5),
      (if h : x < (counterexampleSeq k).sum then
        if (x - k) % 2 = 0 then eigVec2 k ⟨x, h⟩ else 0
      else 0) = ((k + 3 - r : ℕ) : ℝ) * (k : ℝ) := by
  have hbij : ∑ x ∈ Finset.Ico (k + 2 * r - 1) (3 * k + 5),
      (if h : x < (counterexampleSeq k).sum then
        if (x - k) % 2 = 0 then eigVec2 k ⟨x, h⟩ else 0
      else 0) =
      ∑ t ∈ Finset.range (2 * (k + 3 - r)),
        if t % 2 = 0 then (0 : ℝ) else (k : ℝ) := by
    refine Finset.sum_bij (fun x _ => x - (k + 2 * r - 1)) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
    · intro t ht; simp only [Finset.mem_range] at ht
      exact ⟨k + 2 * r - 1 + t, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
      rw [dite_eq_left hxlt]
      by_cases h0 : (x - (k + 2 * r - 1)) % 2 = 0
      · have hnot : (x - k) % 2 ≠ 0 := by omega
        simp [h0, hnot]
      · have hyes : (x - k) % 2 = 0 := by omega
        simp only [h0, hyes, ↓reduceIte, eigVec2]
        have h1 : ¬ (x < k) := by omega
        have hodd : (x - k + 1) % 2 ≠ 0 := by omega
        have hne0 : x - k ≠ 0 := by omega
        have hne2 : x - k + 1 ≠ 2 := by omega
        have hne3 : x - k + 1 ≠ 3 := by omega
        simp [h1, hne0, hne2, hne3, hodd]
  rw [hbij, sum_piecewise_tail]
  ring

/-- Verification that `eigVec1 k` is an eigenvector of $D^Q(G_k)$ with eigenvalue $4k + 4$. -/
private lemma eigVec1_is_eigenvector (k : ℕ) :
    (distSignlessLaplacian (cGraph (counterexampleSeq k))).mulVec (eigVec1 k) =
      ((4 * k + 4 : ℕ) : ℝ) • eigVec1 k := by
  classical
  ext u
  rw [dq_mulVec_of_diam_le_two _ (counterexample_dist k), eigVec1_sum, mul_zero, add_zero]
  simp only [Pi.smul_apply, smul_eq_mul]
  have htr := counterexample_transmission k u
  have hu_lt : u.1 < 3 * k + 5 := counterexampleSeq_sum k ▸ u.2
  set b := if u.1 < k then 0 else u.1 - k + 1 with hb_def
  dsimp only at htr
  -- Restrict neighbor sum to range k ∪ {k, k+1, k+2}
  have hnsum_eq : (∑ v : Fin (counterexampleSeq k).sum,
      if (cGraph (counterexampleSeq k)).Adj u v then eigVec1 k v else 0) =
      ∑ x ∈ Finset.range (k + 3),
        if h : x < (counterexampleSeq k).sum then
          if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
        else 0 := by
    have h1 : (∑ v : Fin (counterexampleSeq k).sum,
        if (cGraph (counterexampleSeq k)).Adj u v then eigVec1 k v else 0) =
        ∑ x ∈ Finset.range (3 * k + 5),
          if h : x < (counterexampleSeq k).sum then
            if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
          else 0 := by
      rw [← sum_fin_eq_sum_range (3 * k + 5) (counterexampleSeq_sum k)]
      refine Finset.sum_congr rfl fun v _ => by simp [v.2]
    rw [h1]
    have hsplit : Finset.range (3 * k + 5) = Finset.range (k + 3) ∪ Finset.Ico (k + 3) (3 * k + 5) := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega)]
    have hzero : ∑ x ∈ Finset.Ico (k + 3) (3 * k + 5),
        (if h : x < (counterexampleSeq k).sum then
          if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_Ico] at hx
      split_ifs with h1 _
      · have hlt : ¬ (x < k) := by omega
        have hne0 : x - k ≠ 0 := by omega
        have hne2 : x - k + 1 ≠ 2 := by omega
        have hne3 : x - k + 1 ≠ 3 := by omega
        simp [eigVec1, hlt, hne0, hne2, hne3]
      · rfl
      · rfl
    rw [hzero, add_zero]
  rw [hnsum_eq]
  have hrsplit : Finset.range (k + 3) = Finset.range k ∪ {k, k + 1, k + 2} := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hrsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega)]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  have hlt_k : k < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
  have hlt_k1 : k + 1 < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
  have hlt_k2 : k + 2 < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
  have hblk_k : (if k < k then 0 else k - k + 1) = 1 := by simp
  have hblk_k1 : (if k + 1 < k then 0 else k + 1 - k + 1) = 2 := by
    have : ¬ (k + 1 < k) := by omega
    simp [this]
  have hblk_k2 : (if k + 2 < k then 0 else k + 2 - k + 1) = 3 := by
    have : ¬ (k + 2 < k) := by omega
    simp [this]
  have he_k : eigVec1 k ⟨k, hlt_k⟩ = -1 := by simp [eigVec1]
  have he_k1 : eigVec1 k ⟨k + 1, hlt_k1⟩ = 1 := by
    have : ¬ (k + 1 < k) := by omega
    simp [eigVec1, this]
  have he_k2 : eigVec1 k ⟨k + 2, hlt_k2⟩ = (k : ℝ) := by
    have : ¬ (k + 2 < k) := by omega
    simp [eigVec1, this]
  simp only [hlt_k, hlt_k1, hlt_k2, ↓reduceDIte, he_k, he_k1, he_k2]
  by_cases hb0 : b = 0
  · have huk : u.1 < k := by by_contra h; simp [hb_def, h] at hb0
    have hsum0 : ∑ x ∈ Finset.range k,
        (if h : x < (counterexampleSeq k).sum then
          if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
        else 0) = ((k : ℝ) - 1) * (-1) := by
      have hterm : ∀ x ∈ Finset.range k,
          (if h : x < (counterexampleSeq k).sum then
            if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
          else 0) = if x = u.1 then (0 : ℝ) else -1 := by
        intro x hx; simp only [Finset.mem_range] at hx
        have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
        rw [dite_eq_left hxlt]
        have hadj : (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ ↔ x ≠ u.1 := by
          rw [cGraph_counterexample_adj]; simp [huk, hx, Fin.ext_iff, ne_comm]
        have hv : eigVec1 k ⟨x, hxlt⟩ = -1 := by simp [eigVec1, hx]
        rw [hv]; by_cases hxu : x = u.1 <;> simp [hadj, hxu]
      rw [Finset.sum_congr rfl hterm, sum_range_ite_eq_zero huk]
    have hadj_k : (cGraph (counterexampleSeq k)).Adj u ⟨k, hlt_k⟩ := by
      rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb0, hblk_k]; decide)]
      dsimp only; rw [← hb_def, hb0, hblk_k]; decide
    have hadj_k1 : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k + 1, hlt_k1⟩ := by
      rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb0, hblk_k1]; decide)]
      dsimp only; rw [← hb_def, hb0, hblk_k1]; decide
    have hadj_k2 : (cGraph (counterexampleSeq k)).Adj u ⟨k + 2, hlt_k2⟩ := by
      rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb0, hblk_k2]; decide)]
      dsimp only; rw [← hb_def, hb0, hblk_k2]; decide
    rw [hb0, ite_eq_left rfl] at htr
    have heu : eigVec1 k u = -1 := by simp [eigVec1, ← hb_def, hb0]
    rw [hsum0, ite_eq_left hadj_k, ite_eq_right hadj_k1, ite_eq_left hadj_k2, htr, heu]
    push_cast; ring
  · by_cases hb1 : b = 1
    · have huk : ¬ (u.1 < k) := by intro h; simp [hb_def, h] at hb1
      have hu_eq : u.1 = k := by simp [hb_def, huk] at hb1; omega
      have hsum0 : ∑ x ∈ Finset.range k,
          (if h : x < (counterexampleSeq k).sum then
            if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
          else 0) = -(k : ℝ) := by
        have hterm : ∀ x ∈ Finset.range k,
            (if h : x < (counterexampleSeq k).sum then
              if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
            else 0) = -1 := by
          intro x hx; simp only [Finset.mem_range] at hx
          have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
          rw [dite_eq_left hxlt]
          have hadj : (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ := by
            rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb1, ite_eq_left hx]; decide)]
            dsimp only; rw [← hb_def, hb1, ite_eq_left hx]; decide
          simp [hadj, eigVec1, hx]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      have hadj_k : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k, hlt_k⟩ := by
        have : u = ⟨k, hlt_k⟩ := Fin.ext hu_eq
        rw [this]; exact (cGraph _).loopless.irrefl _
      have hadj_k1 : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k + 1, hlt_k1⟩ := by
        rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb1, hblk_k1]; decide)]
        dsimp only; rw [← hb_def, hb1, hblk_k1]; decide
      have hadj_k2 : (cGraph (counterexampleSeq k)).Adj u ⟨k + 2, hlt_k2⟩ := by
        rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb1, hblk_k2]; decide)]
        dsimp only; rw [← hb_def, hb1, hblk_k2]; decide
      rw [ite_eq_right hb0, ite_eq_left hb1] at htr
      have heu : eigVec1 k u = -1 := by simp [eigVec1, ← hb_def, hb1]
      rw [hsum0, ite_eq_right hadj_k, ite_eq_right hadj_k1, ite_eq_left hadj_k2, htr, heu]
      push_cast; ring
    · by_cases hb2 : b = 2
      · have huk : ¬ (u.1 < k) := by intro h; simp [hb_def, h] at hb2
        have hu_eq : u.1 = k + 1 := by simp [hb_def, huk] at hb2; omega
        have hsum0 : ∑ x ∈ Finset.range k,
            (if h : x < (counterexampleSeq k).sum then
              if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_range] at hx
          have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
          rw [dite_eq_left hxlt]
          have hadj : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ := by
            rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb2, ite_eq_left hx]; decide)]
            dsimp only; rw [← hb_def, hb2, ite_eq_left hx]; decide
          simp [hadj]
        have hadj_k : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k, hlt_k⟩ := by
          rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb2, hblk_k]; decide)]
          dsimp only; rw [← hb_def, hb2, hblk_k]; decide
        have hadj_k1 : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k + 1, hlt_k1⟩ := by
          have : u = ⟨k + 1, hlt_k1⟩ := Fin.ext hu_eq
          rw [this]; exact (cGraph _).loopless.irrefl _
        have hadj_k2 : (cGraph (counterexampleSeq k)).Adj u ⟨k + 2, hlt_k2⟩ := by
          rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb2, hblk_k2]; decide)]
          dsimp only; rw [← hb_def, hb2, hblk_k2]; decide
        rw [ite_eq_right hb0, ite_eq_right hb1, hb2] at htr
        have htr2 : transmission (cGraph (counterexampleSeq k)) u = 5 * k + 6 := by
          norm_num at htr; omega
        have heu : eigVec1 k u = 1 := by simp [eigVec1, ← hb_def, hb2]
        rw [hsum0, ite_eq_right hadj_k, ite_eq_right hadj_k1, ite_eq_left hadj_k2, htr2, heu]
        push_cast; ring
      · by_cases hb3 : b = 3
        · have huk : ¬ (u.1 < k) := by intro h; simp [hb_def, h] at hb3
          have hu_eq : u.1 = k + 2 := by simp [hb_def, huk] at hb3; omega
          have hsum0 : ∑ x ∈ Finset.range k,
              (if h : x < (counterexampleSeq k).sum then
                if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
              else 0) = -(k : ℝ) := by
            have hterm : ∀ x ∈ Finset.range k,
                (if h : x < (counterexampleSeq k).sum then
                  if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
                else 0) = -1 := by
              intro x hx; simp only [Finset.mem_range] at hx
              have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
              rw [dite_eq_left hxlt]
              have hadj : (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ := by
                rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb3, ite_eq_left hx]; decide)]
                dsimp only; rw [← hb_def, hb3, ite_eq_left hx]; decide
              simp [hadj, eigVec1, hx]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
          have hadj_k : (cGraph (counterexampleSeq k)).Adj u ⟨k, hlt_k⟩ := by
            rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb3, hblk_k]; decide)]
            dsimp only; rw [← hb_def, hb3, hblk_k]; decide
          have hadj_k1 : (cGraph (counterexampleSeq k)).Adj u ⟨k + 1, hlt_k1⟩ := by
            rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb3, hblk_k1]; decide)]
            dsimp only; rw [← hb_def, hb3, hblk_k1]; decide
          have hadj_k2 : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k + 2, hlt_k2⟩ := by
            have : u = ⟨k + 2, hlt_k2⟩ := Fin.ext hu_eq
            rw [this]; exact (cGraph _).loopless.irrefl _
          rw [ite_eq_right hb0, ite_eq_right hb1, hb3] at htr
          have htr3 : transmission (cGraph (counterexampleSeq k)) u = 4 * k + 5 := by
            norm_num at htr; omega
          have heu : eigVec1 k u = (k : ℝ) := by simp [eigVec1, ← hb_def, hb3]
          rw [hsum0, ite_eq_left hadj_k, ite_eq_left hadj_k1, ite_eq_right hadj_k2, htr3, heu]
          push_cast; ring
        · have hb_ge4 : 4 ≤ b := by omega
          have heu : eigVec1 k u = 0 := by simp [eigVec1, ← hb_def, hb0, hb1, hb2, hb3]
          rw [heu, mul_zero, mul_zero, zero_sub, neg_eq_zero]
          rcases Nat.even_or_odd b with hbe | hbo
          · have hadj_false : ∀ x < k + 3, ∀ (hx : x < (counterexampleSeq k).sum),
                ¬ (cGraph (counterexampleSeq k)).Adj u ⟨x, hx⟩ := by
              intro x hxlt hx
              have hbx : (if x < k then 0 else x - k + 1) ≤ 3 := by split_ifs <;> omega
              rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def]; omega)]
              dsimp only; rw [← hb_def, max_eq_left (by omega)]
              exact Nat.not_odd_iff_even.2 hbe
            have hsum0 : ∑ x ∈ Finset.range k,
                (if h : x < (counterexampleSeq k).sum then
                  if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              simp only [Finset.mem_range] at hx
              split_ifs with h1 h2
              · exact False.elim (hadj_false x (by omega) h1 h2)
              · rfl
              · rfl
            rw [hsum0, ite_eq_right (hadj_false k (by omega) hlt_k),
              ite_eq_right (hadj_false (k + 1) (by omega) hlt_k1),
              ite_eq_right (hadj_false (k + 2) (by omega) hlt_k2)]
            ring
          · have hadj_true : ∀ x < k + 3, ∀ (hx : x < (counterexampleSeq k).sum),
                (cGraph (counterexampleSeq k)).Adj u ⟨x, hx⟩ := by
              intro x hxlt hx
              have hbx : (if x < k then 0 else x - k + 1) ≤ 3 := by split_ifs <;> omega
              rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def]; omega)]
              dsimp only; rw [← hb_def, max_eq_left (by omega)]
              exact hbo
            have hsum0 : ∑ x ∈ Finset.range k,
                (if h : x < (counterexampleSeq k).sum then
                  if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
                else 0) = -(k : ℝ) := by
              have hterm : ∀ x ∈ Finset.range k,
                  (if h : x < (counterexampleSeq k).sum then
                    if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec1 k ⟨x, h⟩ else 0
                  else 0) = -1 := by
                intro x hx; simp only [Finset.mem_range] at hx
                have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
                rw [dite_eq_left hxlt, ite_eq_left (hadj_true x (by omega) hxlt)]
                simp [eigVec1, hx]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
            rw [hsum0, ite_eq_left (hadj_true k (by omega) hlt_k),
              ite_eq_left (hadj_true (k + 1) (by omega) hlt_k1),
              ite_eq_left (hadj_true (k + 2) (by omega) hlt_k2)]
            ring

/-- Verification that `eigVec2 k` is an eigenvector of $D^Q(G_k)$ with eigenvalue $4k + 4$. -/
private lemma eigVec2_is_eigenvector (k : ℕ) :
    (distSignlessLaplacian (cGraph (counterexampleSeq k))).mulVec (eigVec2 k) =
      ((4 * k + 4 : ℕ) : ℝ) • eigVec2 k := by
  classical
  ext u
  rw [dq_mulVec_of_diam_le_two _ (counterexample_dist k), eigVec2_sum]
  simp only [Pi.smul_apply, smul_eq_mul]
  have htr := counterexample_transmission k u
  have hu_lt : u.1 < 3 * k + 5 := counterexampleSeq_sum k ▸ u.2
  set b := if u.1 < k then 0 else u.1 - k + 1 with hb_def
  dsimp only at htr
  have hnsum_range : (∑ v : Fin (counterexampleSeq k).sum,
      if (cGraph (counterexampleSeq k)).Adj u v then eigVec2 k v else 0) =
      ∑ x ∈ Finset.range (3 * k + 5),
        if h : x < (counterexampleSeq k).sum then
          if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
        else 0 := by
    rw [← sum_fin_eq_sum_range (3 * k + 5) (counterexampleSeq_sum k)]
    refine Finset.sum_congr rfl fun v _ => by simp [v.2]
  rw [hnsum_range]
  have hrsplit3 : Finset.range (3 * k + 5) =
      Finset.range k ∪ {k, k + 1, k + 2} ∪ Finset.Ico (k + 3) (3 * k + 5) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range k) ({k, k + 1, k + 2} : Finset ℕ) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
  have hdisj2 : Disjoint (Finset.range k ∪ {k, k + 1, k + 2}) (Finset.Ico (k + 3) (3 * k + 5)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_Ico] at h1 h2; omega
  have hlt_k : k < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
  have hlt_k1 : k + 1 < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
  have hlt_k2 : k + 2 < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
  have hblk_k : (if k < k then 0 else k - k + 1) = 1 := by simp
  have hblk_k1 : (if k + 1 < k then 0 else k + 1 - k + 1) = 2 := by
    have : ¬ (k + 1 < k) := by omega
    simp [this]
  have he2_k : eigVec2 k ⟨k, hlt_k⟩ = (k : ℝ) + 1 := by simp [eigVec2]
  have he2_k1 : eigVec2 k ⟨k + 1, hlt_k1⟩ = -((k : ℝ) + 1) := by
    have : ¬ (k + 1 < k) := by omega
    simp [eigVec2, this]
  have he2_k2 : eigVec2 k ⟨k + 2, hlt_k2⟩ = 0 := by
    have : ¬ (k + 2 < k) := by omega
    simp [eigVec2, this]
  -- Helper: when b ≤ 3, the tail sum over [k+3, 3*k+5) equals (k+1)*k!
  have htail_le3 : b ≤ 3 →
      ∑ x ∈ Finset.Ico (k + 3) (3 * k + 5),
        (if h : x < (counterexampleSeq k).sum then
          if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
        else 0) = ((k : ℝ) + 1) * (k : ℝ) := by
    intro hble3
    have hcongr : ∀ x ∈ Finset.Ico (k + 3) (3 * k + 5),
        (if h : x < (counterexampleSeq k).sum then
          if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
        else 0) =
        (if h : x < (counterexampleSeq k).sum then
          if (x - k) % 2 = 0 then eigVec2 k ⟨x, h⟩ else 0
        else 0) := by
      intro x hx; simp only [Finset.mem_Ico] at hx
      have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
      rw [dite_eq_left hxlt, dite_eq_left hxlt]
      have h1 : ¬ (x < k) := by omega
      have hadj : (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ ↔ (x - k) % 2 = 0 := by
        rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, ite_eq_right h1]; omega)]
        dsimp only; rw [← hb_def, ite_eq_right h1, max_eq_right (by omega), Nat.odd_iff]
        omega
      simp [hadj]
    rw [Finset.sum_congr rfl hcongr]
    have ht := eigVec2_sum_tail_odd k 2 (by omega) (by omega)
    have heq_lo : k + 2 * 2 - 1 = k + 3 := by omega
    have heq_cnt : k + 3 - 2 = k + 1 := by omega
    rw [heq_lo, heq_cnt] at ht
    simpa [Nat.cast_add, Nat.cast_one] using ht
  by_cases hb0 : b = 0
  · have huk : u.1 < k := by by_contra h; simp [hb_def, h] at hb0
    rw [hrsplit3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    have hs1 : ∑ x ∈ Finset.range k,
        (if h : x < (counterexampleSeq k).sum then
          if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
        else 0) = ((k : ℝ) - 1) * ((k : ℝ) + 1) := by
      have hterm : ∀ x ∈ Finset.range k,
          (if h : x < (counterexampleSeq k).sum then
            if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
          else 0) = if x = u.1 then (0 : ℝ) else ((k : ℝ) + 1) := by
        intro x hx; simp only [Finset.mem_range] at hx
        have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
        rw [dite_eq_left hxlt]
        have hadj : (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ ↔ x ≠ u.1 := by
          rw [cGraph_counterexample_adj]; simp [huk, hx, Fin.ext_iff, ne_comm]
        have hv : eigVec2 k ⟨x, hxlt⟩ = (k : ℝ) + 1 := by simp [eigVec2, hx]
        rw [hv]; by_cases hxu : x = u.1 <;> simp [hadj, hxu]
      rw [Finset.sum_congr rfl hterm, sum_range_ite_eq_zero huk]
    have hadj_k : (cGraph (counterexampleSeq k)).Adj u ⟨k, hlt_k⟩ := by
      rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb0, hblk_k]; decide)]
      dsimp only; rw [← hb_def, hb0, hblk_k]; decide
    have hadj_k1 : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k + 1, hlt_k1⟩ := by
      rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb0, hblk_k1]; decide)]
      dsimp only; rw [← hb_def, hb0, hblk_k1]; decide
    rw [hb0, ite_eq_left rfl] at htr
    have heu : eigVec2 k u = (k : ℝ) + 1 := by simp [eigVec2, ← hb_def, hb0]
    rw [hs1, htail_le3 (by omega), dite_eq_left hlt_k, dite_eq_left hlt_k1, dite_eq_left hlt_k2,
      ite_eq_left hadj_k, ite_eq_right hadj_k1, he2_k, he2_k2, ite_self, htr, heu]
    push_cast; ring
  · by_cases hb1 : b = 1
    · have huk : ¬ (u.1 < k) := by intro h; simp [hb_def, h] at hb1
      have hu_eq : u.1 = k := by simp [hb_def, huk] at hb1; omega
      rw [hrsplit3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      have hs1 : ∑ x ∈ Finset.range k,
          (if h : x < (counterexampleSeq k).sum then
            if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
          else 0) = (k : ℝ) * ((k : ℝ) + 1) := by
        have hterm : ∀ x ∈ Finset.range k,
            (if h : x < (counterexampleSeq k).sum then
              if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
            else 0) = (k : ℝ) + 1 := by
          intro x hx; simp only [Finset.mem_range] at hx
          have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
          rw [dite_eq_left hxlt]
          have hadj : (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ := by
            rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb1, ite_eq_left hx]; decide)]
            dsimp only; rw [← hb_def, hb1, ite_eq_left hx]; decide
          simp [hadj, eigVec2, hx]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hadj_k : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k, hlt_k⟩ := by
        have : u = ⟨k, hlt_k⟩ := Fin.ext hu_eq
        rw [this]; exact (cGraph _).loopless.irrefl _
      have hadj_k1 : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k + 1, hlt_k1⟩ := by
        rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb1, hblk_k1]; decide)]
        dsimp only; rw [← hb_def, hb1, hblk_k1]; decide
      rw [ite_eq_right hb0, ite_eq_left hb1] at htr
      have heu : eigVec2 k u = (k : ℝ) + 1 := by simp [eigVec2, ← hb_def, hb1]
      rw [hs1, htail_le3 (by omega), dite_eq_left hlt_k, dite_eq_left hlt_k1, dite_eq_left hlt_k2,
        ite_eq_right hadj_k, ite_eq_right hadj_k1, he2_k2, ite_self, htr, heu]
      push_cast; ring
    · by_cases hb2 : b = 2
      · have huk : ¬ (u.1 < k) := by intro h; simp [hb_def, h] at hb2
        have hu_eq : u.1 = k + 1 := by simp [hb_def, huk] at hb2; omega
        rw [hrsplit3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        have hs1 : ∑ x ∈ Finset.range k,
            (if h : x < (counterexampleSeq k).sum then
              if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_range] at hx
          have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
          rw [dite_eq_left hxlt]
          have hadj : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ := by
            rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb2, ite_eq_left hx]; decide)]
            dsimp only; rw [← hb_def, hb2, ite_eq_left hx]; decide
          simp [hadj]
        have hadj_k : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k, hlt_k⟩ := by
          rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb2, hblk_k]; decide)]
          dsimp only; rw [← hb_def, hb2, hblk_k]; decide
        have hadj_k1 : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k + 1, hlt_k1⟩ := by
          have : u = ⟨k + 1, hlt_k1⟩ := Fin.ext hu_eq
          rw [this]; exact (cGraph _).loopless.irrefl _
        rw [ite_eq_right hb0, ite_eq_right hb1, hb2] at htr
        have htr2 : transmission (cGraph (counterexampleSeq k)) u = 5 * k + 6 := by
          norm_num at htr; omega
        have heu : eigVec2 k u = -((k : ℝ) + 1) := by simp [eigVec2, ← hb_def, hb2]
        rw [hs1, htail_le3 (by omega), dite_eq_left hlt_k, dite_eq_left hlt_k1, dite_eq_left hlt_k2,
          ite_eq_right hadj_k, ite_eq_right hadj_k1, he2_k2, ite_self, htr2, heu]
        push_cast; ring
      · by_cases hb3 : b = 3
        · rw [hrsplit3, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
            Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          have hs1 : ∑ x ∈ Finset.range k,
              (if h : x < (counterexampleSeq k).sum then
                if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
              else 0) = (k : ℝ) * ((k : ℝ) + 1) := by
            have hterm : ∀ x ∈ Finset.range k,
                (if h : x < (counterexampleSeq k).sum then
                  if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                else 0) = (k : ℝ) + 1 := by
              intro x hx; simp only [Finset.mem_range] at hx
              have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
              rw [dite_eq_left hxlt]
              have hadj : (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ := by
                rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb3, ite_eq_left hx]; decide)]
                dsimp only; rw [← hb_def, hb3, ite_eq_left hx]; decide
              simp [hadj, eigVec2, hx]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hadj_k : (cGraph (counterexampleSeq k)).Adj u ⟨k, hlt_k⟩ := by
            rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb3, hblk_k]; decide)]
            dsimp only; rw [← hb_def, hb3, hblk_k]; decide
          have hadj_k1 : (cGraph (counterexampleSeq k)).Adj u ⟨k + 1, hlt_k1⟩ := by
            rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb3, hblk_k1]; decide)]
            dsimp only; rw [← hb_def, hb3, hblk_k1]; decide
          have heu : eigVec2 k u = 0 := by simp [eigVec2, ← hb_def, hb3]
          rw [hs1, htail_le3 (by omega), dite_eq_left hlt_k, dite_eq_left hlt_k1, dite_eq_left hlt_k2,
            ite_eq_left hadj_k, ite_eq_left hadj_k1, he2_k, he2_k1, he2_k2, ite_self, heu]
          ring
        · have hb_ge4 : 4 ≤ b := by omega
          have huk : ¬ (u.1 < k) := by intro h; simp [hb_def, h] at hb_ge4
          have hb_val : b = u.1 - k + 1 := by simp [hb_def, huk]
          set j := b / 2
          have hj_lo : 2 ≤ j := by omega
          have hj_hi : j ≤ k + 2 := by omega
          by_cases hbe : b % 2 = 0
          · have hb_eq : b = 2 * j := by omega
            have hu_eq : u.1 = k + 2 * j - 1 := by omega
            have hsplit_j : Finset.range (3 * k + 5) =
                Finset.range (k + 2 * j - 1) ∪ Finset.Ico (k + 2 * j - 1) (3 * k + 5) := by
              ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
            rw [hsplit_j, Finset.sum_union (by
              rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega)]
            have hs_lo : ∑ x ∈ Finset.range (k + 2 * j - 1),
                (if h : x < (counterexampleSeq k).sum then
                  if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              simp only [Finset.mem_range] at hx
              split_ifs with hxlt hadj
              · exfalso
                have hbx : (if x < k then 0 else x - k + 1) < 2 * j := by split_ifs <;> omega
                rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb_eq]; omega)] at hadj
                dsimp only at hadj
                rw [← hb_def, hb_eq, max_eq_left (by omega)] at hadj
                exact (Nat.not_odd_iff_even.2 ⟨j, by omega⟩) hadj
              · rfl
              · rfl
            have hs_hi : ∑ x ∈ Finset.Ico (k + 2 * j - 1) (3 * k + 5),
                (if h : x < (counterexampleSeq k).sum then
                  if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                else 0) = ((k + 3 - j : ℕ) : ℝ) * (k : ℝ) := by
              have hcongr : ∀ x ∈ Finset.Ico (k + 2 * j - 1) (3 * k + 5),
                  (if h : x < (counterexampleSeq k).sum then
                    if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                  else 0) =
                  (if h : x < (counterexampleSeq k).sum then
                    if (x - k) % 2 = 0 then eigVec2 k ⟨x, h⟩ else 0
                  else 0) := by
                intro x hx; simp only [Finset.mem_Ico] at hx
                have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
                rw [dite_eq_left hxlt, dite_eq_left hxlt]
                have h1 : ¬ (x < k) := by omega
                have hadj : (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ ↔ (x - k) % 2 = 0 := by
                  by_cases heqx : x = u.1
                  · have hmod : (x - k) % 2 ≠ 0 := by omega
                    have : (⟨x, hxlt⟩ : Fin (counterexampleSeq k).sum) = u := Fin.ext heqx
                    rw [this]
                    simp [hmod]
                  · rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb_eq, ite_eq_right h1]; omega)]
                    dsimp only; rw [← hb_def, hb_eq, ite_eq_right h1, max_eq_right (by omega), Nat.odd_iff]
                    omega
                simp [hadj]
              rw [Finset.sum_congr rfl hcongr]
              exact eigVec2_sum_tail_odd k j hj_lo (by omega)
            rw [ite_eq_right hb0, ite_eq_right hb1, ite_eq_left hbe] at htr
            have heu : eigVec2 k u = -(k : ℝ) := by simp [eigVec2, ← hb_def, hb0, hb1, hb2, hb3, hbe]
            rw [hs_lo, hs_hi, zero_add, htr, heu, Nat.cast_sub (by omega : j ≤ k + 3)]
            push_cast; ring
          · have hb_eq : b = 2 * j + 1 := by omega
            have hu_eq : u.1 = k + 2 * j := by omega
            have hsplit_j : Finset.range (3 * k + 5) =
                Finset.range k ∪ {k, k + 1, k + 2} ∪
                Finset.Ico (k + 3) (k + 2 * j - 1) ∪
                {k + 2 * j - 1, k + 2 * j} ∪
                Finset.Ico (k + 2 * (j + 1) - 1) (3 * k + 5) := by
              ext x
              simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_Ico]
              omega
            rw [hsplit_j,
              Finset.sum_union (by
                rw [Finset.disjoint_left]; intro x h1 h2
                simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert,
                  Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega),
              Finset.sum_union (by
                rw [Finset.disjoint_left]; intro x h1 h2
                simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert,
                  Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega),
              Finset.sum_union (by
                rw [Finset.disjoint_left]; intro x h1 h2
                simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert,
                  Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega),
              Finset.sum_union hdisj1,
              Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
              Finset.sum_insert (by simp; omega), Finset.sum_singleton]
            have hadj_lt : ∀ x < k + 2 * j, ∀ (hx : x < (counterexampleSeq k).sum),
                (cGraph (counterexampleSeq k)).Adj u ⟨x, hx⟩ := by
              intro x hxlt hx
              have hbx : (if x < k then 0 else x - k + 1) < 2 * j + 1 := by split_ifs <;> omega
              rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb_eq]; omega)]
              dsimp only; rw [← hb_def, hb_eq, max_eq_left (by omega)]
              exact ⟨j, by omega⟩
            have hs1 : ∑ x ∈ Finset.range k,
                (if h : x < (counterexampleSeq k).sum then
                  if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                else 0) = (k : ℝ) * ((k : ℝ) + 1) := by
              have hterm : ∀ x ∈ Finset.range k,
                  (if h : x < (counterexampleSeq k).sum then
                    if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                  else 0) = (k : ℝ) + 1 := by
                intro x hx; simp only [Finset.mem_range] at hx
                have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
                rw [dite_eq_left hxlt, ite_eq_left (hadj_lt x (by omega) hxlt)]
                simp [eigVec2, hx]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hs_mid : ∑ x ∈ Finset.Ico (k + 3) (k + 2 * j - 1),
                (if h : x < (counterexampleSeq k).sum then
                  if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                else 0) = 0 := by
              have hbij : ∑ x ∈ Finset.Ico (k + 3) (k + 2 * j - 1),
                  (if h : x < (counterexampleSeq k).sum then
                    if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                  else 0) =
                  ∑ t ∈ Finset.range (2 * (j - 2)),
                    if t % 2 = 0 then -(k : ℝ) else (k : ℝ) := by
                refine Finset.sum_bij (fun x _ => x - (k + 3)) ?_ ?_ ?_ ?_
                · intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
                · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
                · intro t ht; simp only [Finset.mem_range] at ht
                  exact ⟨k + 3 + t, by simp only [Finset.mem_Ico]; omega, by omega⟩
                · intro x hx
                  simp only [Finset.mem_Ico] at hx
                  have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
                  rw [dite_eq_left hxlt, ite_eq_left (hadj_lt x (by omega) hxlt)]
                  have h1 : ¬ (x < k) := by omega
                  have hne0 : x - k ≠ 0 := by omega
                  have hne2 : x - k + 1 ≠ 2 := by omega
                  have hne3 : x - k + 1 ≠ 3 := by omega
                  have hmod : (x - k + 1) % 2 = (x - (k + 3)) % 2 := by omega
                  simp [eigVec2, h1, hne0, hne2, hne3, hmod]
              rw [hbij, sum_piecewise_tail]
              ring
            have hlt_prev : k + 2 * j - 1 < (counterexampleSeq k).sum := by
              rw [counterexampleSeq_sum]; omega
            have he2_prev : eigVec2 k ⟨k + 2 * j - 1, hlt_prev⟩ = -(k : ℝ) := by
              have h1 : ¬ (k + 2 * j - 1 < k) := by omega
              have h2 : k + 2 * j - 1 - k + 1 = 2 * j := by omega
              have hne0 : 2 * j ≠ 0 := by omega
              have hne1 : 2 * j ≠ 1 := by omega
              have hne2 : 2 * j ≠ 2 := by omega
              have hne3 : 2 * j ≠ 3 := by omega
              have hmod : (2 * j) % 2 = 0 := by omega
              simp [eigVec2, h1, h2, hne0, hne1, hne2, hne3, hmod]
            have hlt_cur : k + 2 * j < (counterexampleSeq k).sum := by
              rw [counterexampleSeq_sum]; omega
            have hnadj_cur : ¬ (cGraph (counterexampleSeq k)).Adj u ⟨k + 2 * j, hlt_cur⟩ := by
              have : u = ⟨k + 2 * j, hlt_cur⟩ := Fin.ext hu_eq
              rw [this]; exact (cGraph _).loopless.irrefl _
            have hs_hi : ∑ x ∈ Finset.Ico (k + 2 * (j + 1) - 1) (3 * k + 5),
                (if h : x < (counterexampleSeq k).sum then
                  if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                else 0) = ((k + 3 - (j + 1) : ℕ) : ℝ) * (k : ℝ) := by
              have hcongr : ∀ x ∈ Finset.Ico (k + 2 * (j + 1) - 1) (3 * k + 5),
                  (if h : x < (counterexampleSeq k).sum then
                    if (cGraph (counterexampleSeq k)).Adj u ⟨x, h⟩ then eigVec2 k ⟨x, h⟩ else 0
                  else 0) =
                  (if h : x < (counterexampleSeq k).sum then
                    if (x - k) % 2 = 0 then eigVec2 k ⟨x, h⟩ else 0
                  else 0) := by
                intro x hx; simp only [Finset.mem_Ico] at hx
                have hxlt : x < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
                rw [dite_eq_left hxlt, dite_eq_left hxlt]
                have h1 : ¬ (x < k) := by omega
                have hadj : (cGraph (counterexampleSeq k)).Adj u ⟨x, hxlt⟩ ↔ (x - k) % 2 = 0 := by
                  rw [counterexample_adj_of_ne_block _ _ _ (by dsimp only; rw [← hb_def, hb_eq, ite_eq_right h1]; omega)]
                  dsimp only; rw [← hb_def, hb_eq, ite_eq_right h1, max_eq_right (by omega), Nat.odd_iff]
                  omega
                simp [hadj]
              rw [Finset.sum_congr rfl hcongr]
              exact eigVec2_sum_tail_odd k (j + 1) (by omega) (by omega)
            rw [ite_eq_right hb0, ite_eq_right hb1, ite_eq_right hbe] at htr
            have heu : eigVec2 k u = (k : ℝ) := by simp [eigVec2, ← hb_def, hb0, hb1, hb2, hb3, hbe]
            rw [hs1, hs_mid, hs_hi,
              dite_eq_left hlt_k, dite_eq_left hlt_k1, dite_eq_left hlt_k2,
              dite_eq_left hlt_prev, dite_eq_left hlt_cur,
              ite_eq_left (hadj_lt k (by omega) hlt_k),
              ite_eq_left (hadj_lt (k + 1) (by omega) hlt_k1),
              ite_eq_left (hadj_lt (k + 2 * j - 1) (by omega) hlt_prev),
              ite_eq_right hnadj_cur,
              he2_k, he2_k1, he2_k2, ite_self, he2_prev, htr, heu]
            rw [Nat.cast_sub (by omega : j ≤ 4 * k + 6),
              Nat.cast_sub (by omega : j + 1 ≤ k + 3)]
            push_cast; ring

private lemma eigVec_linearIndependent {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℝ ![eigVec1 k, eigVec2 k] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hlt2 : k + 2 < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
  have hlt3 : k + 3 < (counterexampleSeq k).sum := by rw [counterexampleSeq_sum]; omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (∑ i : Fin 2, g i • ![eigVec1 k, eigVec2 k] i) ⟨k + 2, hlt2⟩ = 0 := by
    rw [hg]; rfl
  have h2 : (∑ i : Fin 2, g i • ![eigVec1 k, eigVec2 k] i) ⟨k + 3, hlt3⟩ = 0 := by
    rw [hg]; rfl
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
  have hu2 : eigVec1 k ⟨k + 2, hlt2⟩ = (k : ℝ) := by
    have ha : ¬ (k + 2 < k) := by omega
    simp [eigVec1, ha]
  have hw2 : eigVec2 k ⟨k + 2, hlt2⟩ = 0 := by
    have ha : ¬ (k + 2 < k) := by omega
    simp [eigVec2, ha]
  have hu3 : eigVec1 k ⟨k + 3, hlt3⟩ = 0 := by
    have ha : ¬ (k + 3 < k) := by omega
    simp [eigVec1, ha]
  have hw3 : eigVec2 k ⟨k + 3, hlt3⟩ = -(k : ℝ) := by
    have ha : ¬ (k + 3 < k) := by omega
    simp [eigVec2, ha]
  rw [hu2, hw2] at h1
  rw [hu3, hw3] at h2
  have hg0 : g 0 = 0 := by
    have : g 0 * (k : ℝ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hk_ne
  have hg1 : g 1 = 0 := by
    have : g 1 * (k : ℝ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hk_ne
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

end InfiniteFamily

/-! ### Main theorems -/

section MainTheorems

/-- **Infinite family of counterexamples to Mandal–Manna Conjecture 5.4 / Manna–Mandal–Tura
Conjecture 10.6:**
For every integer $k \ge 1$, the connected $\mathcal{C}$-graph
$G_k = C(k, \underbrace{1, \dots, 1}_{2k+5})$ on $3k + 5$ vertices is a threshold graph
($\nabla(G_k) = 1$) whose distance signless Laplacian $D^Q(G_k)$ has non-local eigenvalue
$\theta_k = 4k + 4$ (neither in $\mathcal{T}^Q(G_k)$ nor a twin-class local eigenvalue) of
geometric and algebraic multiplicity at least $2 > 1 = \nabla(G_k)$. -/
theorem counterexampleFamily_properties {k : ℕ} (hk : 1 ≤ k) :
    let α := counterexampleSeq k
    let G := cGraph α
    (∀ a ∈ α, 0 < a) ∧
    Even α.length ∧
    α.sum = 3 * k + 5 ∧
    G.Connected ∧
    dilworthNumber G = 1 ∧
    ((4 * k + 4 : ℕ) : ℝ) ∉ localDQEigenvalues α ∧
    ((4 * k + 4 : ℕ) : ℝ) ∉ twinLocalDQEigenvalues G ∧
    2 ≤ dqEigenspaceMult G (4 * k + 4) ∧
    2 ≤ dqAlgMult G (4 * k + 4) := by
  have hgeom : 2 ≤ dqEigenspaceMult (cGraph (counterexampleSeq k)) ((4 * k + 4 : ℕ) : ℝ) :=
    two_le_dqEigenspaceMult_of_vecs _ _ (eigVec1 k) (eigVec2 k)
      (eigVec1_is_eigenvector k) (eigVec2_is_eigenvector k) (eigVec_linearIndependent hk)
  have halg : 2 ≤ dqAlgMult (cGraph (counterexampleSeq k)) ((4 * k + 4 : ℕ) : ℝ) :=
    hgeom.trans (dqEigenspaceMult_le_dqAlgMult _ _)
  have hcast : ((4 * k + 4 : ℕ) : ℝ) = (4 * k + 4 : ℝ) := by push_cast; rfl
  rw [hcast] at hgeom halg
  exact ⟨counterexampleSeq_pos hk, counterexampleSeq_even k, counterexampleSeq_sum k,
    counterexample_connected k, counterexample_dilworth k, counterexample_not_local k,
    counterexample_not_twinLocal hk, hgeom, halg⟩

/-- **Smallest concrete counterexample:** the $8$-vertex connected antiregular threshold graph
$H_8 = C(1, 1, 1, 1, 1, 1, 1, 1)$ has $\nabla(H_8) = 1$, empty local block eigenvalue set
$\mathcal{T}^Q(H_8) = \varnothing$, $8 \notin \text{twinLocalDQEigenvalues}(H_8)$, and
$\operatorname{mult}_{D^Q(H_8)}(8) \ge 2 > 1 = \nabla(H_8)$. -/
theorem counterexample_H8 :
    let α : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1]
    let G := cGraph α
    G.Connected ∧
    dilworthNumber G = 1 ∧
    localDQEigenvalues α = ∅ ∧
    (8 : ℝ) ∉ twinLocalDQEigenvalues G ∧
    2 ≤ dqEigenspaceMult G 8 ∧
    2 ≤ dqAlgMult G 8 := by
  obtain ⟨_, _, _, hconn, hdil, _, hntwin, hgeom, halg⟩ :=
    counterexampleFamily_properties (k := 1) le_rfl
  have hloc_empty : localDQEigenvalues [1, 1, 1, 1, 1, 1, 1, 1] = ∅ := by
    ext θ
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, _, _, hge2, _⟩
    have hi : ([1, 1, 1, 1, 1, 1, 1, 1] : List ℕ)[i] = 1 := by
      fin_cases i <;> rfl
    omega
  change (cGraph [1, 1, 1, 1, 1, 1, 1, 1]).Connected at hconn
  change dilworthNumber (cGraph [1, 1, 1, 1, 1, 1, 1, 1]) = 1 at hdil
  norm_num at hntwin hgeom halg
  exact ⟨hconn, hdil, hloc_empty, hntwin, hgeom, halg⟩

/-- **Disproof of Mandal–Manna Conjecture 5.4 / Manna–Mandal–Tura Conjecture 10.6**
(geometric multiplicity). -/
theorem not_mandalMannaConjecture : ¬ MandalMannaConjecture := by
  intro hconj
  have h := counterexample_H8
  have hbound := hconj [1, 1, 1, 1, 1, 1, 1, 1] (by simp) ⟨4, rfl⟩ h.1 8 (by rw [h.2.2.1]; simp)
  omega

/-- **Disproof of Mandal–Manna Conjecture 5.4 / Manna–Mandal–Tura Conjecture 10.6**
(algebraic multiplicity). -/
theorem not_mandalMannaConjectureAlg : ¬ MandalMannaConjectureAlg := by
  intro hconj
  have h := counterexample_H8
  have hbound := hconj [1, 1, 1, 1, 1, 1, 1, 1] (by simp) ⟨4, rfl⟩ h.1 8 (by rw [h.2.2.1]; simp)
  omega

end MainTheorems

/-! ### Sanity tests matching Example 5.3 of arXiv:2610.08599 (Example 10.5 of arXiv:2611.06981) -/

section SanityTests

private def ex53AdjBool (u v : Fin 7) : Bool :=
  (u.1 == 0 && (v.1 == 1 || v.1 == 2 || v.1 == 3 || v.1 == 5 || v.1 == 6)) ||
  ((u.1 == 1 || u.1 == 2 || u.1 == 3) && (v.1 == 0 || v.1 == 5 || v.1 == 6)) ||
  (u.1 == 4 && (v.1 == 5 || v.1 == 6)) ||
  ((u.1 == 5 || u.1 == 6) && decide (v.1 ≤ 4))

private lemma ex53_blockIdx (v : Fin ([1, 3, 1, 2] : List ℕ).sum) :
    (blockIdx [1, 3, 1, 2] v).1 =
      if v.1 = 0 then 0 else if v.1 ≤ 3 then 1 else if v.1 = 4 then 2 else 3 := by
  fin_cases v <;> rfl

private lemma ex53_adj_iff (u v : Fin ([1, 3, 1, 2] : List ℕ).sum) :
    (cGraph [1, 3, 1, 2]).Adj u v ↔ ex53AdjBool u v = true := by
  rw [cGraph_adj_iff [1, 3, 1, 2] ⟨2, rfl⟩ u v]
  fin_cases u <;> fin_cases v <;> decide

private def ex53VicinalBool (u v : Fin 7) : Bool :=
  (List.finRange 7).all fun w => !ex53AdjBool u w || decide (w = v) || ex53AdjBool v w

private lemma ex53_connected : (cGraph [1, 3, 1, 2]).Connected :=
  @SimpleGraph.Connected.mk _ (cGraph [1, 3, 1, 2]) (fun u v => by
    have h5 : ∀ x : Fin ([1, 3, 1, 2] : List ℕ).sum,
        x ≠ ⟨5, by decide⟩ → (cGraph [1, 3, 1, 2]).Reachable x ⟨5, by decide⟩ := by
      intro x hx
      fin_cases x
      · exact ((ex53_adj_iff ⟨0, by decide⟩ ⟨5, by decide⟩).2 (by decide)).reachable
      · exact ((ex53_adj_iff ⟨1, by decide⟩ ⟨5, by decide⟩).2 (by decide)).reachable
      · exact ((ex53_adj_iff ⟨2, by decide⟩ ⟨5, by decide⟩).2 (by decide)).reachable
      · exact ((ex53_adj_iff ⟨3, by decide⟩ ⟨5, by decide⟩).2 (by decide)).reachable
      · exact ((ex53_adj_iff ⟨4, by decide⟩ ⟨5, by decide⟩).2 (by decide)).reachable
      · exact False.elim (hx rfl)
      · exact ((ex53_adj_iff ⟨6, by decide⟩ ⟨0, by decide⟩).2 (by decide)).reachable.trans
          ((ex53_adj_iff ⟨0, by decide⟩ ⟨5, by decide⟩).2 (by decide)).reachable
    by_cases hu : u = ⟨5, by decide⟩
    · subst u
      by_cases hv : v = ⟨5, by decide⟩
      · subst v; exact .refl _
      · exact (h5 v hv).symm
    · by_cases hv : v = ⟨5, by decide⟩
      · subst v; exact h5 u hu
      · exact (h5 u hu).trans (h5 v hv).symm) ⟨⟨0, by decide⟩⟩

private lemma ex53_dist (u v : Fin ([1, 3, 1, 2] : List ℕ).sum) :
    (cGraph [1, 3, 1, 2]).dist u v =
      if u = v then 0 else if ex53AdjBool u v = true then 1 else 2 := by
  split_ifs with huv hadj
  · subst huv; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.2 ((ex53_adj_iff u v).2 hadj)
  · have hnadj : ¬ (cGraph [1, 3, 1, 2]).Adj u v := fun h => hadj ((ex53_adj_iff u v).1 h)
    have hge2 : 2 ≤ (cGraph [1, 3, 1, 2]).dist u v := by
      have hpos : 0 < (cGraph [1, 3, 1, 2]).dist u v :=
        SimpleGraph.Reachable.pos_dist_of_ne (ex53_connected u v) huv
      have hne1 : (cGraph [1, 3, 1, 2]).dist u v ≠ 1 := fun h1 =>
        hnadj (SimpleGraph.dist_eq_one_iff_adj.1 h1)
      omega
    have hle2 : (cGraph [1, 3, 1, 2]).dist u v ≤ 2 := by
      have hcommon : ∃ w : Fin ([1, 3, 1, 2] : List ℕ).sum,
          (cGraph [1, 3, 1, 2]).Adj u w ∧ (cGraph [1, 3, 1, 2]).Adj w v := by
        fin_cases u <;> fin_cases v
        all_goals
          first
          | exact False.elim (huv rfl)
          | exact False.elim (hadj (by decide))
          | exact ⟨⟨5, by decide⟩, (ex53_adj_iff _ _).2 (by decide), (ex53_adj_iff _ _).2 (by decide)⟩
          | exact ⟨⟨0, by decide⟩, (ex53_adj_iff _ _).2 (by decide), (ex53_adj_iff _ _).2 (by decide)⟩
      obtain ⟨w, huw, hwv⟩ := hcommon
      exact ((cGraph [1, 3, 1, 2]).dist_le
        (SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv .nil))).trans_eq rfl
    omega

private lemma ex53_transmission (u : Fin ([1, 3, 1, 2] : List ℕ).sum) :
    transmission (cGraph [1, 3, 1, 2]) u =
      if u.1 = 0 then 7 else if u.1 ≤ 3 then 9 else if u.1 = 4 then 10 else 7 := by
  simp only [transmission, ex53_dist]
  fin_cases u <;> decide

private lemma ex53_vicinalLe_iff (u v : Fin ([1, 3, 1, 2] : List ℕ).sum) :
    VicinalLe (cGraph [1, 3, 1, 2]) u v ↔ ex53VicinalBool u v = true := by
  simp only [ex53VicinalBool, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro h w
    by_cases hw : ex53AdjBool u w = true
    · have hmem := h ((ex53_adj_iff u w).2 hw)
      rcases Set.mem_insert_iff.1 hmem with rfl | hvw
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ((ex53_adj_iff v w).1 hvw)
    · exact Or.inl (Or.inl (Bool.eq_false_iff.2 hw))
  · intro h w hw
    have huw : ex53AdjBool u w = true := (ex53_adj_iff u w).1 hw
    rcases h w with (hfalse | rfl) | hvw
    · rw [huw] at hfalse; exact Bool.noConfusion hfalse
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ((ex53_adj_iff v w).2 hvw)

/-- **Sanity check (Example 5.3 of arXiv:2610.08599 / Example 10.5 of arXiv:2611.06981):**
For $G = C(1, 3, 1, 2)$ ($n = 7$), $\nabla(G) = 2$, $8 \notin \mathcal{T}^Q(G)$, and $\theta = 8$
has multiplicity at least $2$ in $D^Q(G)$ (attaining the conjectured bound with equality). -/
theorem sanity_example_5_3 :
    (cGraph [1, 3, 1, 2]).Connected ∧
    dilworthNumber (cGraph [1, 3, 1, 2]) = 2 ∧
    (8 : ℝ) ∉ localDQEigenvalues [1, 3, 1, 2] ∧
    2 ≤ dqEigenspaceMult (cGraph [1, 3, 1, 2]) 8 ∧
    2 ≤ dqAlgMult (cGraph [1, 3, 1, 2]) 8 := by
  -- 1) dilworthNumber = 2
  have hcover2 : ∃ C : Fin 2 → Set (Fin ([1, 3, 1, 2] : List ℕ).sum),
      (∀ i, IsVicinalChain (cGraph [1, 3, 1, 2]) (C i)) ∧ (∀ v, ∃ i, v ∈ C i) := by
    refine ⟨![{x | x.1 ≤ 4}, {x | 5 ≤ x.1}], ?_, ?_⟩
    · intro i u hu v hv
      fin_cases i
      · change u.1 ≤ 4 at hu
        change v.1 ≤ 4 at hv
        rw [ex53_vicinalLe_iff, ex53_vicinalLe_iff]
        have hall : ∀ a b : Fin 7, a.1 ≤ 4 → b.1 ≤ 4 →
            ex53VicinalBool a b = true ∨ ex53VicinalBool b a = true := by decide
        exact hall u v hu hv
      · change 5 ≤ u.1 at hu
        change 5 ≤ v.1 at hv
        rw [ex53_vicinalLe_iff, ex53_vicinalLe_iff]
        have hall : ∀ a b : Fin 7, 5 ≤ a.1 → 5 ≤ b.1 →
            ex53VicinalBool a b = true ∨ ex53VicinalBool b a = true := by decide
        exact hall u v hu hv
    · intro v
      by_cases hv : v.1 ≤ 4
      · exact ⟨0, hv⟩
      · exact ⟨1, show 5 ≤ v.1 by omega⟩
  have hdil : dilworthNumber (cGraph [1, 3, 1, 2]) = 2 := by
    apply le_antisymm
    · exact Nat.sInf_le hcover2
    · apply le_csInf ⟨2, hcover2⟩
      rintro k ⟨C, hch, hcov⟩
      have hnot05 : ¬ VicinalLe (cGraph [1, 3, 1, 2]) ⟨0, by decide⟩ ⟨5, by decide⟩ := by
        rw [ex53_vicinalLe_iff]; decide
      have hnot50 : ¬ VicinalLe (cGraph [1, 3, 1, 2]) ⟨5, by decide⟩ ⟨0, by decide⟩ := by
        rw [ex53_vicinalLe_iff]; decide
      obtain ⟨i0, hi0⟩ := hcov ⟨0, by decide⟩
      obtain ⟨i5, hi5⟩ := hcov ⟨5, by decide⟩
      have hne : i0 ≠ i5 := by
        intro heq; subst heq
        rcases hch i0 _ hi0 _ hi5 with h | h
        · exact hnot05 h
        · exact hnot50 h
      have h2 : 2 ≤ Fintype.card (Fin k) :=
        Fintype.one_lt_card_iff.2 ⟨i0, i5, hne⟩
      simpa using h2
  -- 2) 8 ∉ localDQEigenvalues [1, 3, 1, 2]
  have hnotloc : (8 : ℝ) ∉ localDQEigenvalues [1, 3, 1, 2] := by
    rintro ⟨i, u, hbu, hge2, hθ⟩
    have htr := ex53_transmission u
    have hbu_val := congrArg Fin.val hbu
    rw [ex53_blockIdx] at hbu_val
    fin_cases i <;> fin_cases u <;> simp_all <;> norm_num at hθ
  -- 3) Two linearly independent eigenvectors for θ = 8:
  let e1 : Fin ([1, 3, 1, 2] : List ℕ).sum → ℝ := fun x =>
    if x.1 = 0 then 1 else if x.1 ≤ 3 then -1 else if x.1 = 4 then 2 else 0
  let e2 : Fin ([1, 3, 1, 2] : List ℕ).sum → ℝ := fun x =>
    if x.1 = 0 then 1 else if x.1 ≤ 3 then -1 else if x.1 = 4 then 0 else 2
  have hsum7 : ∀ f : Fin ([1, 3, 1, 2] : List ℕ).sum → ℝ,
      (∑ x, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
        f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ :=
    Fin.sum_univ_seven
  have he1 : (distSignlessLaplacian (cGraph [1, 3, 1, 2])).mulVec e1 = (8 : ℝ) • e1 := by
    ext u
    simp only [Matrix.mulVec, dotProduct, distSignlessLaplacian, Matrix.add_apply,
      Matrix.diagonal_apply, distMatrix, Matrix.of_apply, ex53_dist, ex53_transmission,
      Pi.smul_apply, smul_eq_mul]
    rw [hsum7]
    fin_cases u <;> simp [e1, ex53AdjBool] <;> norm_num
  have he2 : (distSignlessLaplacian (cGraph [1, 3, 1, 2])).mulVec e2 = (8 : ℝ) • e2 := by
    ext u
    simp only [Matrix.mulVec, dotProduct, distSignlessLaplacian, Matrix.add_apply,
      Matrix.diagonal_apply, distMatrix, Matrix.of_apply, ex53_dist, ex53_transmission,
      Pi.smul_apply, smul_eq_mul]
    rw [hsum7]
    fin_cases u <;> simp [e2, ex53AdjBool] <;> norm_num
  have hli : LinearIndependent ℝ ![e1, e2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h4 : (g 0 • e1 + g 1 • e2) ⟨4, by decide⟩ = 0 := by
      have := congrFun hg ⟨4, by decide⟩
      rwa [Fin.sum_univ_two] at this
    have h5 : (g 0 • e1 + g 1 • e2) ⟨5, by decide⟩ = 0 := by
      have := congrFun hg ⟨5, by decide⟩
      rwa [Fin.sum_univ_two] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2] at h4 h5
    norm_num at h4 h5
    intro i; fin_cases i
    · exact h4
    · exact h5
  have hgeom : 2 ≤ dqEigenspaceMult (cGraph [1, 3, 1, 2]) 8 :=
    two_le_dqEigenspaceMult_of_vecs _ 8 e1 e2 he1 he2 hli
  exact ⟨ex53_connected, hdil, hnotloc, hgeom, hgeom.trans (dqEigenspaceMult_le_dqAlgMult _ _)⟩

end SanityTests

end CGraphDQDilworth
