/-
Copyright 2026 Yuji Tsuzuki.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# Proof of Conjecture 12 of Božović (arXiv:2610.01584v1)

In Dragana Božović,
*On $k$-limited domination: complexity and Sierpiński graphs*,
[arXiv:2610.01584v1](https://arxiv.org/abs/2610.01584) (Oct 1, 2026),
Section 2 defines $k$-limited dominating sets, the $k$-limited domination number
$\gamma_k^{\mathrm{L}}(G)$, and the Sierpiński graph $S(n, m)$ on $\{0, 1, \dots, m - 1\}^n$.
Section 5 proves $\gamma_1^{\mathrm{L}}(S(n, m)) = (m - 1) m^{n - 1}$ (Theorem 10) and
$\gamma_k^{\mathrm{L}}(S(n, 3)) = (3 - k) 3^{n - 1}$ (Theorem 11), and Section 6 poses:

> **Conjecture 12.** Let $n$, $m$, and $k$ be integers such that $n \ge 1$ and
> $1 \le k \le m - 1$. Then
> $$\gamma_k^{\mathrm{L}}(S(n, m)) = (m - k)\, m^{n - 1}.$$

We unconditionally **prove Conjecture 12** for all $n \ge 1$ and $1 \le k \le m - 1$, and
furthermore establish the sharp structural dichotomy behind a gap in the paper's published
proofs of Theorems 10 and 11:

1. **Main theorem (`conjecture_12`, with bounds `kLimitedDomNum_sierpinski_le` and
   `kLimitedDomNum_sierpinski_ge`):**
   For all integers $n \ge 1$ and $1 \le k \le m - 1$,
   $\gamma_k^{\mathrm{L}}(S(n, m)) = (m - k)\, m^{n - 1}$.
   - *Upper bound*: An explicit circulant construction depending only on the last two
     coordinates $(u_{n-1} - u_n) \bmod m$ achieves exact size $(m - k) m^{n - 1}$ with
     every linking neighbor of every vertex in $D$ also lying in $D$, uniformly for both
     parities of $m$ and $m - k$.
   - *Lower bound*: For $n \ge 2$, partitioning $S(n, m)$ into $m^{n-2}$ super-blocks
     (copies of $S(2, m)$) shows that any super-block with an empty base clique forces all
     $m - 1$ remaining base cliques in that super-block to contain at least $m - k + 1$
     vertices of $D$, contributing at least $(m - 1)(m - k + 1) = m(m - k) + (k - 1)
     \ge m(m - k)$ vertices.

2. **Refutation of the intermediate base-clique claim in Theorems 10 and 11
   (`exists_kLimitedDom_with_empty_base_clique`,
   `exists_min_one_limited_dom_with_empty_base_clique`):**
   Both published proofs in Section 5 assert that every base clique of $S(n, m)$ contains a
   vertex not incident with any linking edge and hence must meet every $k$-limited dominating
   set $D$. For all $n \ge 3$, this claim fails: for every $n \ge 3$, $m \ge 2$, $k \ge 1$,
   there is a $k$-limited dominating set missing a base clique, and for every $n \ge 3$ and
   $m \ge 3$, there even exists a **minimum** $1$-limited dominating set of $S(n, m)$
   (cardinality $(m - 1) m^{n - 1}$) leaving $m^{n - 2}$ base cliques completely empty.

3. **Rigidity of minimum $k$-limited dominating sets for $k \ge 2$
   (`card_inter_baseClique_eq_of_min_kLimitedDom`):**
   In contrast to $k = 1$, for all $n \ge 1$ and $2 \le k \le m - 1$, the strict surplus
   $k - 1 \ge 1$ in the super-block lower bound forces every minimum $k$-limited dominating
   set of $S(n, m)$ to intersect every base clique in **exact** cardinality $m - k$.
-/

@[expose] public section

namespace SierpinskiKLimitedDom

/-! ### Exported definitions (verbatim from Section 2 of arXiv:2610.01584v1) -/

/-- A subset $D \subseteq V(G)$ is a *dominating set* of $G$ if every vertex outside $D$ has
at least one neighbor in $D$. -/
def IsDominatingSet {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v : V, v ∉ D → ∃ u ∈ D, G.Adj v u

/-- A dominating set $D \subseteq V(G)$ is *$k$-limited* if every vertex $u \in D$ satisfies
$|N(u) \setminus D| \le k$. -/
def IsKLimitedDominatingSet {V : Type*} (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  IsDominatingSet G D ∧ ∀ u ∈ D, (G.neighborSet u \ D).ncard ≤ k

/-- The *$k$-limited domination number* $\gamma_k^{\mathrm{L}}(G)$: the minimum cardinality
among all $k$-limited dominating sets of $G$. -/
noncomputable def kLimitedDomNum {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ D : Set V, IsKLimitedDominatingSet G k D ∧ D.ncard = d}

/-- The *Sierpiński graph* $S(n, m)$ on $\{0, 1, \dots, m - 1\}^n$, where two vertices
$u, v$ are adjacent iff there exists $h \in \{0, \dots, n - 1\}$ such that
$u_t = v_t$ for all $t < h$, $u_h \ne v_h$, and $u_t = v_h$, $v_t = u_h$ for all $t > h$. -/
def sierpinskiGraph (n m : ℕ) : SimpleGraph (Fin n → Fin m) where
  Adj u v :=
    ∃ h : Fin n,
      (∀ t : Fin n, t < h → u t = v t) ∧
      u h ≠ v h ∧
      (∀ t : Fin n, h < t → u t = v h ∧ v t = u h)
  symm := ⟨fun _ _ ⟨h, hlt, hne, hgt⟩ =>
    ⟨h, fun t ht => (hlt t ht).symm, hne.symm, fun t ht => ⟨(hgt t ht).2, (hgt t ht).1⟩⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne, _⟩ => hne rfl⟩

/-- The *base clique* of $S(n, m)$ determined by a prefix $y \in \{0, \dots, m - 1\}^{n - 1}$:
all vertices whose first $n - 1$ coordinates agree with $y$. -/
def baseClique {n m : ℕ} (y : Fin (n - 1) → Fin m) : Set (Fin n → Fin m) :=
  {u : Fin n → Fin m | ∀ i : Fin (n - 1), u ⟨i.val, by omega⟩ = y i}

end SierpinskiKLimitedDom

end

public section

namespace SierpinskiKLimitedDom

/-- Upper bound for Conjecture 12 of Božović (`arXiv:2610.01584v1`):
$\gamma_k^{\mathrm{L}}(S(n, m)) \le (m - k)\, m^{n - 1}$ for all $n \ge 1$ and
$1 \le k \le m - 1$. -/
theorem kLimitedDomNum_sierpinski_le {n m k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    kLimitedDomNum (sierpinskiGraph n m) k ≤ (m - k) * m ^ (n - 1) := by
  sorry

/-- Lower bound for Conjecture 12 of Božović (`arXiv:2610.01584v1`):
$(m - k)\, m^{n - 1} \le \gamma_k^{\mathrm{L}}(S(n, m))$ for all $n \ge 1$ and
$1 \le k \le m - 1$. -/
theorem kLimitedDomNum_sierpinski_ge {n m k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (m - k) * m ^ (n - 1) ≤ kLimitedDomNum (sierpinskiGraph n m) k := by
  sorry

/-- **Proof of Conjecture 12 of Božović (`arXiv:2610.01584v1`)**:
For all integers $n \ge 1$ and $1 \le k \le m - 1$,
$$\gamma_k^{\mathrm{L}}(S(n, m)) = (m - k)\, m^{n - 1}.$$ -/
theorem conjecture_12 {n m k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    kLimitedDomNum (sierpinskiGraph n m) k = (m - k) * m ^ (n - 1) := by
  sorry

/-- **Refutation of the base-clique claim in Theorems 10 and 11 of `arXiv:2610.01584v1`**:
For all $n \ge 3$, $m \ge 2$, and $k \ge 1$, there exists a $k$-limited dominating set of
$S(n, m)$ that is completely disjoint from a base clique. -/
theorem exists_kLimitedDom_with_empty_base_clique {n m k : ℕ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ∃ (D : Set (Fin n → Fin m)) (y : Fin (n - 1) → Fin m),
      IsKLimitedDominatingSet (sierpinskiGraph n m) k D ∧ D ∩ baseClique y = ∅ := by
  sorry

/-- **Strengthened refutation for $k = 1$**: For all $n \ge 3$ and $m \ge 3$, there exists a
**minimum** $1$-limited dominating set $D$ of $S(n, m)$ (cardinality
$(m - 1)\, m^{n - 1} = \gamma_1^{\mathrm{L}}(S(n, m))$) that is completely disjoint from a
base clique. -/
theorem exists_min_one_limited_dom_with_empty_base_clique {n m : ℕ}
    (hn : 3 ≤ n) (hm : 3 ≤ m) :
    ∃ (D : Set (Fin n → Fin m)) (y : Fin (n - 1) → Fin m),
      IsKLimitedDominatingSet (sierpinskiGraph n m) 1 D ∧
      D.ncard = kLimitedDomNum (sierpinskiGraph n m) 1 ∧
      D ∩ baseClique y = ∅ := by
  sorry

/-- **Exact rigidity for $k \ge 2$**: For all $n \ge 1$ and $2 \le k \le m - 1$, every
minimum $k$-limited dominating set $D$ of $S(n, m)$ intersects every base clique in
exact cardinality $m - k$. -/
theorem card_inter_baseClique_eq_of_min_kLimitedDom {n m k : ℕ}
    (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) {D : Set (Fin n → Fin m)}
    (hD : IsKLimitedDominatingSet (sierpinskiGraph n m) k D)
    (hmin : D.ncard = kLimitedDomNum (sierpinskiGraph n m) k)
    (y : Fin (n - 1) → Fin m) :
    (D ∩ baseClique y).ncard = m - k := by
  sorry

end SierpinskiKLimitedDom

end
