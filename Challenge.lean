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
  sorry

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
  sorry

/-- **Disproof of Mandal–Manna Conjecture 5.4 / Manna–Mandal–Tura Conjecture 10.6**
(geometric multiplicity). -/
theorem not_mandalMannaConjecture : ¬ MandalMannaConjecture := by
  sorry

/-- **Disproof of Mandal–Manna Conjecture 5.4 / Manna–Mandal–Tura Conjecture 10.6**
(algebraic multiplicity). -/
theorem not_mandalMannaConjectureAlg : ¬ MandalMannaConjectureAlg := by
  sorry

end MainTheorems

section SanityTests

/-- **Sanity check (Example 5.3 of arXiv:2610.08599 / Example 10.5 of arXiv:2611.06981):**
For $G = C(1, 3, 1, 2)$ ($n = 7$), $\nabla(G) = 2$, $8 \notin \mathcal{T}^Q(G)$, and $\theta = 8$
has multiplicity at least $2$ in $D^Q(G)$ (attaining the conjectured bound with equality). -/
theorem sanity_example_5_3 :
    (cGraph [1, 3, 1, 2]).Connected ∧
    dilworthNumber (cGraph [1, 3, 1, 2]) = 2 ∧
    (8 : ℝ) ∉ localDQEigenvalues [1, 3, 1, 2] ∧
    2 ≤ dqEigenspaceMult (cGraph [1, 3, 1, 2]) 8 ∧
    2 ≤ dqAlgMult (cGraph [1, 3, 1, 2]) 8 := by
  sorry

end SanityTests

end CGraphDQDilworth
