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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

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

namespace SierpinskiKLimitedDom

/-! ### Part A: Basic properties of `kLimitedDomNum`, `ncard`, and `sierpinskiGraph` -/

private lemma ncard_sdiff_add_inter {α : Type*} [Fintype α] (s t : Set α) :
    (s \ t).ncard + (s ∩ t).ncard = s.ncard := by
  open scoped Classical in
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_sdiff, Set.toFinset_inter]
  exact Finset.card_sdiff_add_card_inter s.toFinset t.toFinset

private lemma ncard_le_one_of_subsingleton {α : Type*} {s : Set α} (hs : s.Subsingleton) :
    s.ncard ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hseq : s = {x} := Set.Subset.antisymm (fun y hy => hs hy hx) (Set.singleton_subset_iff.mpr hx)
    rw [hseq, Set.ncard_singleton]

private lemma isKLimitedDominatingSet_univ {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsKLimitedDominatingSet G k Set.univ := by
  refine ⟨fun v hv => (hv (Set.mem_univ v)).elim, fun u _ => ?_⟩
  simp

private lemma kLimitedDomNum_le {V : Type*} {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hD : IsKLimitedDominatingSet G k D) :
    kLimitedDomNum G k ≤ D.ncard :=
  Nat.sInf_le ⟨D, hD, rfl⟩

private lemma le_kLimitedDomNum {V : Type*} {G : SimpleGraph V} {k c : ℕ}
    (hc : ∀ D : Set V, IsKLimitedDominatingSet G k D → c ≤ D.ncard) :
    c ≤ kLimitedDomNum G k := by
  refine le_csInf ⟨(Set.univ : Set V).ncard, Set.univ, isKLimitedDominatingSet_univ G k, rfl⟩ ?_
  rintro d ⟨D, hD, rfl⟩
  exact hc D hD

private lemma adj_same_prefix {n m : ℕ} (hn : 1 ≤ n) {u v : Fin n → Fin m}
    (hpre : ∀ t : Fin n, t.val < n - 1 → u t = v t)
    (hne : u ⟨n - 1, by omega⟩ ≠ v ⟨n - 1, by omega⟩) :
    (sierpinskiGraph n m).Adj u v := by
  refine ⟨⟨n - 1, by omega⟩, fun t ht => hpre t ht, hne, fun t ht => ?_⟩
  exfalso
  have h1 : n - 1 < t.val := ht
  have h2 := t.isLt
  omega

private lemma adj_swap_last_two {n m : ℕ} (hn : 2 ≤ n) {u v : Fin n → Fin m}
    (hpre : ∀ t : Fin n, t.val < n - 2 → u t = v t)
    (hne : u ⟨n - 2, by omega⟩ ≠ v ⟨n - 2, by omega⟩)
    (h1 : u ⟨n - 1, by omega⟩ = v ⟨n - 2, by omega⟩)
    (h2 : v ⟨n - 1, by omega⟩ = u ⟨n - 2, by omega⟩) :
    (sierpinskiGraph n m).Adj u v := by
  refine ⟨⟨n - 2, by omega⟩, fun t ht => hpre t ht, hne, fun t ht => ?_⟩
  have htv : t = ⟨n - 1, by omega⟩ := by
    ext; dsimp
    have hlt : n - 2 < t.val := ht
    have hlt2 := t.isLt
    omega
  rw [htv]
  exact ⟨h1, h2⟩

private lemma adj_of_last_two_ne {n m : ℕ} (hn : 2 ≤ n) {u v : Fin n → Fin m}
    (hadj : (sierpinskiGraph n m).Adj u v)
    (hdiff : u ⟨n - 2, by omega⟩ ≠ u ⟨n - 1, by omega⟩) :
    (∀ t : Fin n, t.val < n - 1 → u t = v t) ∨
      ((∀ t : Fin n, t.val < n - 2 → u t = v t) ∧
        v ⟨n - 2, by omega⟩ = u ⟨n - 1, by omega⟩ ∧
        v ⟨n - 1, by omega⟩ = u ⟨n - 2, by omega⟩) := by
  rcases hadj with ⟨h, hlt, _, hgt⟩
  have hhlt := h.isLt
  by_cases hh1 : h.val = n - 1
  · left
    intro t ht
    exact hlt t (show t.val < h.val by omega)
  · by_cases hh2 : h.val = n - 2
    · right
      have hlast := hgt ⟨n - 1, by omega⟩ (show h.val < n - 1 by omega)
      have hheq : h = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hheq] at hlast
      exact ⟨fun t ht => hlt t (show t.val < h.val by omega), hlast.1.symm, hlast.2⟩
    · exfalso
      have hlt2 : h.val < n - 2 := by omega
      have ha := (hgt ⟨n - 2, by omega⟩ (show h.val < n - 2 from hlt2)).1
      have hb := (hgt ⟨n - 1, by omega⟩ (show h.val < n - 1 by omega)).1
      exact hdiff (ha.trans hb.symm)

private lemma linking_neighbor_unique {n m : ℕ} (hn : 1 ≤ n) {u v₁ v₂ : Fin n → Fin m}
    (h₁ : (sierpinskiGraph n m).Adj u v₁) (h₂ : (sierpinskiGraph n m).Adj u v₂)
    (hout₁ : ¬ ∀ t : Fin n, t.val < n - 1 → u t = v₁ t)
    (hout₂ : ¬ ∀ t : Fin n, t.val < n - 1 → u t = v₂ t) :
    v₁ = v₂ := by
  rcases h₁ with ⟨k₁, hlt₁, hne₁, hgt₁⟩
  rcases h₂ with ⟨k₂, hlt₂, hne₂, hgt₂⟩
  have hk₁lt := k₁.isLt
  have hk₂lt := k₂.isLt
  have hk₁ : k₁.val < n - 1 := by
    by_contra hc
    have heq : k₁.val = n - 1 := by omega
    exact hout₁ (fun t ht => hlt₁ t (show t.val < k₁.val by omega))
  have hk₂ : k₂.val < n - 1 := by
    by_contra hc
    have heq : k₂.val = n - 1 := by omega
    exact hout₂ (fun t ht => hlt₂ t (show t.val < k₂.val by omega))
  have hkeq : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · exfalso
      have h1a := (hgt₁ k₂ hlt).1
      have h1b := (hgt₁ ⟨n - 1, by omega⟩ hk₁).1
      have h2b := (hgt₂ ⟨n - 1, by omega⟩ hk₂).1
      exact hne₂ ((h1a.trans h1b.symm).trans h2b)
    · exact heq
    · exfalso
      have h2a := (hgt₂ k₁ hgt).1
      have h2b := (hgt₂ ⟨n - 1, by omega⟩ hk₂).1
      have h1b := (hgt₁ ⟨n - 1, by omega⟩ hk₁).1
      exact hne₁ ((h2a.trans h2b.symm).trans h1b)
  subst hkeq
  have hvk : v₁ k₁ = v₂ k₁ := by
    have h1b := (hgt₁ ⟨n - 1, by omega⟩ hk₁).1
    have h2b := (hgt₂ ⟨n - 1, by omega⟩ hk₁).1
    exact h1b.symm.trans h2b
  funext t
  rcases lt_trichotomy t k₁ with hlt | rfl | hgt
  · exact (hlt₁ t hlt).symm.trans (hlt₂ t hlt)
  · exact hvk
  · exact (hgt₁ t hgt).2.trans (hgt₂ t hgt).2.symm

private def prefixOf {n m : ℕ} (u : Fin n → Fin m) : Fin (n - 1) → Fin m :=
  fun i => u ⟨i.val, by omega⟩

private lemma mem_baseClique_prefixOf {n m : ℕ} (u : Fin n → Fin m) :
    u ∈ baseClique (prefixOf u) :=
  fun _ => rfl

private lemma mem_baseClique_iff_prefixOf {n m : ℕ} {u : Fin n → Fin m}
    {y : Fin (n - 1) → Fin m} :
    u ∈ baseClique y ↔ prefixOf u = y := by
  constructor
  · intro h; funext i; exact h i
  · intro h i; rw [← h]; rfl

private def splitLastEquiv {n m : ℕ} (hn : 1 ≤ n) :
    (Fin n → Fin m) ≃ (Fin (n - 1) → Fin m) × Fin m where
  toFun u := (prefixOf u, u ⟨n - 1, by omega⟩)
  invFun p i := if hi : i.val < n - 1 then p.1 ⟨i.val, hi⟩ else p.2
  left_inv u := by
    funext i
    have hilt := i.isLt
    by_cases hi : i.val < n - 1
    · simp [hi, prefixOf]
    · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp [hi, ← hieq]
  right_inv p := by
    ext i
    · simp [prefixOf, i.isLt]
    · simp

private lemma baseClique_ncard {n m : ℕ} (hn : 1 ≤ n) (y : Fin (n - 1) → Fin m) :
    (baseClique y : Set (Fin n → Fin m)).ncard = m := by
  open scoped Classical in
  rw [Set.ncard_eq_toFinset_card']
  have hbij : (baseClique y).toFinset.card = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun u _ => u ⟨n - 1, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Set.mem_toFinset] at hu₁ hu₂
      funext i
      have hilt := i.isLt
      by_cases hi : i.val < n - 1
      · exact (hu₁ ⟨i.val, hi⟩).trans (hu₂ ⟨i.val, hi⟩).symm
      · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hieq]; exact heq
    · intro b _
      refine ⟨(splitLastEquiv hn).symm (y, b), ?_, ?_⟩
      · rw [Set.mem_toFinset]
        intro i
        simp [splitLastEquiv, i.isLt]
      · simp [splitLastEquiv]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma ncard_eq_sum_baseClique {n m : ℕ} (D : Set (Fin n → Fin m)) :
    D.ncard = ∑ y : Fin (n - 1) → Fin m, (D ∩ baseClique y).ncard := by
  open scoped Classical in
  simp only [Set.ncard_eq_toFinset_card']
  have hpart : D.toFinset =
      Finset.univ.biUnion (fun y : Fin (n - 1) → Fin m => (D ∩ baseClique y).toFinset) := by
    ext u
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_inter_iff]
    exact ⟨fun hu => ⟨prefixOf u, hu, mem_baseClique_prefixOf u⟩, fun ⟨_, hu, _⟩ => hu⟩
  rw [hpart, Finset.card_biUnion]
  intro y₁ _ y₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [Set.mem_toFinset, Set.mem_inter_iff, mem_baseClique_iff_prefixOf] at hu₁ hu₂
  exact hne (hu₁.2.symm.trans hu₂.2)

/-! ### Part B: Upper bound via explicit circulant construction -/

private lemma modSub_eq {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + m - b) % m = if b ≤ a then a - b else a + m - b := by
  split_ifs with h
  · have heq : a + m - b = (a - b) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private abbrev inCirc (m r d : ℕ) : Prop :=
  (r % 2 = 1 ∧ d = 0) ∨ (1 ≤ d ∧ d ≤ r / 2) ∨ (m - r / 2 ≤ d ∧ d < m)

private lemma inCirc_symm {m r : ℕ} (a b : Fin m) :
    inCirc m r ((a.val + m - b.val) % m) ↔ inCirc m r ((b.val + m - a.val) % m) := by
  have aux : ∀ x y : Fin m,
      inCirc m r ((x.val + m - y.val) % m) → inCirc m r ((y.val + m - x.val) % m) := by
    intro x y hxy
    have hx := x.isLt
    have hy := y.isLt
    rw [modSub_eq hx hy] at hxy
    rw [modSub_eq hy hx]
    by_cases hxy_eq : x.val = y.val
    · simp only [hxy_eq, le_refl, ↓reduceIte, Nat.sub_self] at hxy ⊢
      exact hxy
    · by_cases hle : y.val ≤ x.val
      · have hnot : ¬ (x.val ≤ y.val) := by omega
        simp only [hle, ↓reduceIte] at hxy
        simp only [hnot, ↓reduceIte]
        rcases hxy with ⟨_, h0⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · right; right; omega
        · right; left; omega
      · have hle' : x.val ≤ y.val := by omega
        simp only [hle, ↓reduceIte] at hxy
        simp only [hle', ↓reduceIte]
        rcases hxy with ⟨_, h0⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · right; right; omega
        · right; left; omega
  exact ⟨aux a b, aux b a⟩

private lemma inCirc_card_fin {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m - 1) (a : Fin m) :
    (Finset.univ.filter (fun b : Fin m =>
      inCirc m r ((a.val + m - b.val) % m))).card = r := by
  have ha := a.isLt
  let f : Fin m → Fin m := fun b => ⟨(a.val + m - b.val) % m, Nat.mod_lt _ (by omega)⟩
  have hf_invol : ∀ x : Fin m, f (f x) = x := by
    intro x
    have hx := x.isLt
    ext
    dsimp [f]
    rw [modSub_eq ha hx]
    split_ifs with hle
    · rw [modSub_eq ha (by omega : a.val - x.val < m)]
      split_ifs <;> omega
    · rw [modSub_eq ha (by omega : a.val + m - x.val < m)]
      split_ifs <;> omega
  have h1 : (Finset.univ.filter (fun b : Fin m =>
      inCirc m r ((a.val + m - b.val) % m))).card =
      (Finset.univ.filter (fun d : Fin m => inCirc m r d.val)).card := by
    refine Finset.card_bij (fun b _ => f b) ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb
    · intro b₁ _ b₂ _ heq
      have h := congrArg f heq
      rwa [hf_invol, hf_invol] at h
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨f d, ?_, hf_invol d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfd : (a.val + m - (a.val + m - d.val) % m) % m = d.val :=
        congrArg Fin.val (hf_invol d)
      simpa [f, hfd] using hd
  rw [h1]
  have h2 : (Finset.univ.filter (fun d : Fin m => inCirc m r d.val)).card =
      ((Finset.range m).filter (fun d => inCirc m r d)).card := by
    refine Finset.card_bij (fun d _ => d.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hd ⊢
      exact ⟨d.isLt, hd⟩
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      exact ⟨⟨d, hd.1⟩, by simp [hd.2], rfl⟩
  rw [h2]
  set t := r / 2
  set S₀ : Finset ℕ := if r % 2 = 1 then {0} else ∅
  set S₁ : Finset ℕ := Finset.Icc 1 t
  set S₂ : Finset ℕ := Finset.Ico (m - t) m
  have hset : (Finset.range m).filter (fun d => inCirc m r d) = S₀ ∪ (S₁ ∪ S₂) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_Ico, inCirc, S₀, S₁, S₂, t]
    by_cases hodd : r % 2 = 1
    · simp only [hodd, ↓reduceIte, Finset.mem_singleton, true_and]
      omega
    · simp only [hodd, ↓reduceIte, Finset.notMem_empty, false_and, false_or]
      omega
  rw [hset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp only [S₀, S₁, S₂, Nat.card_Icc, Nat.card_Ico, t]
    split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty] <;> omega
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [S₁, S₂, Finset.mem_Icc, Finset.mem_Ico, t] at hd1 hd2
    omega
  · rw [Finset.disjoint_left]
    intro d hd0 hd12
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico, t] at hd0 hd12
    split_ifs at hd0 with hodd
    · simp only [Finset.mem_singleton] at hd0
      omega
    · exact Finset.notMem_empty d hd0

private def circDom (n m k : ℕ) (hn : 2 ≤ n) : Set (Fin n → Fin m) :=
  {u | inCirc m (m - k) (((u ⟨n - 2, by omega⟩).val + m - (u ⟨n - 1, by omega⟩).val) % m)}

private lemma circDom_inter_baseClique_ncard {n m k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) (y : Fin (n - 1) → Fin m) :
    (circDom n m k hn ∩ baseClique y).ncard = m - k := by
  open scoped Classical in
  rw [Set.ncard_eq_toFinset_card']
  have hbij : (circDom n m k hn ∩ baseClique y).toFinset.card =
      (Finset.univ.filter (fun b : Fin m =>
        inCirc m (m - k) (((y ⟨n - 2, by omega⟩).val + m - b.val) % m))).card := by
    refine Finset.card_bij (fun u _ => u ⟨n - 1, by omega⟩) ?_ ?_ ?_
    · intro u hu
      rw [Set.mem_toFinset, Set.mem_inter_iff] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpen : u ⟨n - 2, by omega⟩ = y ⟨n - 2, by omega⟩ := hu.2 ⟨n - 2, by omega⟩
      simpa [circDom, hpen] using hu.1
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Set.mem_toFinset, Set.mem_inter_iff] at hu₁ hu₂
      funext i
      have hilt := i.isLt
      by_cases hi : i.val < n - 1
      · exact (hu₁.2 ⟨i.val, hi⟩).trans (hu₂.2 ⟨i.val, hi⟩).symm
      · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hieq]; exact heq
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(splitLastEquiv (by omega)).symm (y, b), ?_, ?_⟩
      · rw [Set.mem_toFinset, Set.mem_inter_iff]
        refine ⟨?_, fun i => by simp [splitLastEquiv, i.isLt]⟩
        simp only [circDom, Set.mem_ofPred_eq, splitLastEquiv, Equiv.coe_fn_symm_mk,
          show n - 2 < n - 1 by omega, ↓reduceDIte, lt_self_iff_false]
        exact hb
      · simp [splitLastEquiv]
  rw [hbij, inCirc_card_fin (by omega) (by omega)]

private lemma circDom_ncard {n m k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (circDom n m k hn).ncard = (m - k) * m ^ (n - 1) := by
  rw [ncard_eq_sum_baseClique]
  simp only [circDom_inter_baseClique_ncard hn hk1 hkm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma circDom_isKLimited {n m k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    IsKLimitedDominatingSet (sierpinskiGraph n m) k (circDom n m k hn) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    have hpos : (circDom n m k hn ∩ baseClique (prefixOf v)).ncard ≠ 0 := by
      rw [circDom_inter_baseClique_ncard hn hk1 hkm]; omega
    obtain ⟨u, huD, hub⟩ := Set.nonempty_of_ncard_ne_zero hpos
    refine ⟨u, huD, adj_same_prefix (by omega) ?_ ?_⟩
    · intro t ht
      exact (hub ⟨t.val, ht⟩).symm
    · intro hlast
      apply hv
      have huv : v = u := by
        funext i
        have hilt := i.isLt
        by_cases hi : i.val < n - 1
        · exact (hub ⟨i.val, hi⟩).symm
        · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hieq]; exact hlast
      rwa [huv]
  · intro u hu
    have hsub : (sierpinskiGraph n m).neighborSet u \ circDom n m k hn ⊆
        baseClique (prefixOf u) \ circDom n m k hn := by
      intro w ⟨hadj, hwD⟩
      refine ⟨?_, hwD⟩
      rcases hadj with ⟨h, hlt, _, hgt⟩
      have hhlt := h.isLt
      intro i
      by_cases hhi : h.val = n - 1
      · exact (hlt ⟨i.val, by omega⟩ (show i.val < h.val by omega)).symm
      · exfalso
        apply hwD
        by_cases hh2 : h.val = n - 2
        · have hlast := hgt ⟨n - 1, by omega⟩ (show h.val < n - 1 by omega)
          have hheq : h = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hheq] at hlast
          have hu' : inCirc m (m - k)
              (((u ⟨n - 2, by omega⟩).val + m - (u ⟨n - 1, by omega⟩).val) % m) := hu
          rw [inCirc_symm] at hu'
          simpa [circDom, hlast.1, hlast.2] using hu'
        · have hlt2 : h.val < n - 2 := by omega
          have hlt1 : h.val < n - 1 := by omega
          have hu2 := (hgt ⟨n - 2, by omega⟩ hlt2).1
          have hu1 := (hgt ⟨n - 1, by omega⟩ hlt1).1
          have hw2 := (hgt ⟨n - 2, by omega⟩ hlt2).2
          have hw1 := (hgt ⟨n - 1, by omega⟩ hlt1).2
          have hu_eq : u ⟨n - 2, by omega⟩ = u ⟨n - 1, by omega⟩ := hu2.trans hu1.symm
          have hw_eq : w ⟨n - 2, by omega⟩ = w ⟨n - 1, by omega⟩ := hw2.trans hw1.symm
          have hu0 : inCirc m (m - k) 0 := by
            have hmod : ((u ⟨n - 2, by omega⟩).val + m - (u ⟨n - 2, by omega⟩).val) % m = 0 := by
              rw [modSub_eq (u ⟨n - 2, by omega⟩).isLt (u ⟨n - 2, by omega⟩).isLt]
              simp
            simpa [circDom, hu_eq, hmod] using hu
          have hmodw : ((w ⟨n - 2, by omega⟩).val + m - (w ⟨n - 2, by omega⟩).val) % m = 0 := by
            rw [modSub_eq (w ⟨n - 2, by omega⟩).isLt (w ⟨n - 2, by omega⟩).isLt]
            simp
          simpa [circDom, hw_eq, hmodw] using hu0
    have hcard_diff : (baseClique (prefixOf u) \ circDom n m k hn).ncard = k := by
      have htot := ncard_sdiff_add_inter (baseClique (prefixOf u)) (circDom n m k hn)
      rw [baseClique_ncard (by omega), Set.inter_comm,
        circDom_inter_baseClique_ncard hn hk1 hkm] at htot
      omega
    calc ((sierpinskiGraph n m).neighborSet u \ circDom n m k hn).ncard
        ≤ (baseClique (prefixOf u) \ circDom n m k hn).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = k := hcard_diff

/-! ### Part C: Lower bound via super-block charging and rigidity for $k \ge 2$ -/

private lemma baseClique_inter_ge_of_nonempty {n m k : ℕ} (hn : 1 ≤ n)
    {D : Set (Fin n → Fin m)}
    (hD : IsKLimitedDominatingSet (sierpinskiGraph n m) k D)
    {y : Fin (n - 1) → Fin m} (hne : (D ∩ baseClique y).Nonempty) :
    m - k ≤ (D ∩ baseClique y).ncard := by
  obtain ⟨u, huD, huy⟩ := hne
  have hsub : baseClique y \ D ⊆ (sierpinskiGraph n m).neighborSet u \ D := by
    intro v ⟨hvy, hvD⟩
    refine ⟨adj_same_prefix hn ?_ ?_, hvD⟩
    · intro t ht
      exact (huy ⟨t.val, ht⟩).trans (hvy ⟨t.val, ht⟩).symm
    · intro hlast
      apply hvD
      have huv : v = u := by
        funext i
        have hilt := i.isLt
        by_cases hi : i.val < n - 1
        · exact (hvy ⟨i.val, hi⟩).trans (huy ⟨i.val, hi⟩).symm
        · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hieq]; exact hlast.symm
      rwa [huv]
  have hle : (baseClique y \ D).ncard ≤ k :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hD.2 u huD)
  have htot := ncard_sdiff_add_inter (baseClique y) D
  rw [baseClique_ncard hn, Set.inter_comm] at htot
  omega

private def superBlock {n m : ℕ} (p : Fin (n - 2) → Fin m) : Set (Fin n → Fin m) :=
  {u : Fin n → Fin m | ∀ i : Fin (n - 2), u ⟨i.val, by omega⟩ = p i}

private def appendCoord {n m : ℕ} (p : Fin (n - 2) → Fin m) (a : Fin m) :
    Fin (n - 1) → Fin m :=
  fun i => if hi : i.val < n - 2 then p ⟨i.val, hi⟩ else a

private def appendTwo {n m : ℕ} (p : Fin (n - 2) → Fin m) (a b : Fin m) :
    Fin n → Fin m :=
  fun i =>
    if hi1 : i.val < n - 2 then p ⟨i.val, hi1⟩
    else if i.val = n - 2 then a
    else b

private lemma appendTwo_mem_baseClique {n m : ℕ} (p : Fin (n - 2) → Fin m) (a b : Fin m) :
    appendTwo p a b ∈ baseClique (appendCoord p a) := by
  intro i
  have hilt := i.isLt
  simp only [appendTwo, appendCoord]
  by_cases hi : i.val < n - 2
  · simp [hi]
  · have heq : i.val = n - 2 := by omega
    simp [heq]

private lemma superBlock_ncard_eq_sum {n m : ℕ} (hn : 2 ≤ n) (D : Set (Fin n → Fin m))
    (p : Fin (n - 2) → Fin m) :
    (D ∩ superBlock p).ncard = ∑ a : Fin m, (D ∩ baseClique (appendCoord p a)).ncard := by
  open scoped Classical in
  simp only [Set.ncard_eq_toFinset_card']
  have hpart : (D ∩ superBlock p).toFinset =
      Finset.univ.biUnion (fun a : Fin m => (D ∩ baseClique (appendCoord p a)).toFinset) := by
    ext u
    simp only [Set.mem_toFinset, Set.mem_inter_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huD, hup⟩
      refine ⟨u ⟨n - 2, by omega⟩, huD, fun i => ?_⟩
      have hilt := i.isLt
      simp only [appendCoord]
      split_ifs with hi
      · exact hup ⟨i.val, hi⟩
      · congr 1; ext; dsimp; omega
    · rintro ⟨a, huD, hua⟩
      refine ⟨huD, fun i => ?_⟩
      have h := hua ⟨i.val, by omega⟩
      simpa [appendCoord, i.isLt] using h
  rw [hpart, Finset.card_biUnion]
  intro a₁ _ a₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [Set.mem_toFinset, Set.mem_inter_iff] at hu₁ hu₂
  have h1 := hu₁.2 ⟨n - 2, by omega⟩
  have h2 := hu₂.2 ⟨n - 2, by omega⟩
  simp only [appendCoord, lt_self_iff_false, ↓reduceDIte] at h1 h2
  exact hne (h1.symm.trans h2)

private lemma ncard_eq_sum_superBlock {n m : ℕ} (D : Set (Fin n → Fin m)) :
    D.ncard = ∑ p : Fin (n - 2) → Fin m, (D ∩ superBlock p).ncard := by
  open scoped Classical in
  simp only [Set.ncard_eq_toFinset_card']
  have hpart : D.toFinset =
      Finset.univ.biUnion (fun p : Fin (n - 2) → Fin m => (D ∩ superBlock p).toFinset) := by
    ext u
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_inter_iff]
    exact ⟨fun hu => ⟨fun i => u ⟨i.val, by omega⟩, hu, fun _ => rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
  rw [hpart, Finset.card_biUnion]
  intro p₁ _ p₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [Set.mem_toFinset, Set.mem_inter_iff] at hu₁ hu₂
  apply hne
  funext i
  exact (hu₁.2 i).symm.trans (hu₂.2 i)

private lemma superBlock_empty_clique_surplus {n m k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) {D : Set (Fin n → Fin m)}
    (hD : IsKLimitedDominatingSet (sierpinskiGraph n m) k D)
    (p : Fin (n - 2) → Fin m) {a₀ : Fin m}
    (hempty : D ∩ baseClique (appendCoord p a₀) = ∅) :
    m * (m - k) + (k - 1) ≤ (D ∩ superBlock p).ncard := by
  have hother : ∀ a : Fin m, a ≠ a₀ →
      m - k + 1 ≤ (D ∩ baseClique (appendCoord p a)).ncard := by
    intro a ha
    let v : Fin n → Fin m := appendTwo p a₀ a
    let u : Fin n → Fin m := appendTwo p a a₀
    have hv_cl : v ∈ baseClique (appendCoord p a₀) := appendTwo_mem_baseClique p a₀ a
    have hu_cl : u ∈ baseClique (appendCoord p a) := appendTwo_mem_baseClique p a a₀
    have hvD : v ∉ D := fun h => Set.eq_empty_iff_forall_notMem.mp hempty v ⟨h, hv_cl⟩
    obtain ⟨w, hwD, hvw⟩ := hD.1 v hvD
    have hv_diff : v ⟨n - 2, by omega⟩ ≠ v ⟨n - 1, by omega⟩ := by
      simp [v, appendTwo, show ¬ (n - 1 < n - 2) by omega, show n - 1 ≠ n - 2 by omega]
      exact ha.symm
    have hwu : w = u := by
      rcases adj_of_last_two_ne hn hvw hv_diff with hsame | ⟨hpre, hw2, hw1⟩
      · exfalso
        have hw_cl : w ∈ baseClique (appendCoord p a₀) := by
          intro i
          exact (hsame ⟨i.val, by omega⟩ i.isLt).symm.trans (hv_cl i)
        exact Set.eq_empty_iff_forall_notMem.mp hempty w ⟨hwD, hw_cl⟩
      · funext i
        have hilt := i.isLt
        by_cases hi1 : i.val < n - 2
        · have h1 := (hpre i hi1).symm
          simpa [v, u, appendTwo, hi1] using h1
        · by_cases hi2 : i.val = n - 2
          · have hieq : i = ⟨n - 2, by omega⟩ := Fin.ext hi2
            rw [hieq]
            simpa [v, u, appendTwo, show ¬ (n - 1 < n - 2) by omega,
              show n - 1 ≠ n - 2 by omega] using hw2
          · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hieq]
            simpa [v, u, appendTwo, show ¬ (n - 1 < n - 2) by omega,
              show n - 1 ≠ n - 2 by omega] using hw1
    have huD : u ∈ D := hwu ▸ hwD
    have huv : (sierpinskiGraph n m).Adj u v := (hwu ▸ hvw).symm
    have hv_not_cl : v ∉ baseClique (appendCoord p a) := by
      intro hv_a
      have h1 := hv_a ⟨n - 2, by omega⟩
      simp [v, appendTwo, appendCoord] at h1
      exact ha h1.symm
    have hsub : insert v (baseClique (appendCoord p a) \ D) ⊆
        (sierpinskiGraph n m).neighborSet u \ D := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨hza, hzD⟩
      · exact ⟨huv, hvD⟩
      · refine ⟨adj_same_prefix (by omega) ?_ ?_, hzD⟩
        · intro t ht
          exact (hu_cl ⟨t.val, ht⟩).trans (hza ⟨t.val, ht⟩).symm
        · intro hlast
          apply hzD
          have hzu : z = u := by
            funext i
            have hilt := i.isLt
            by_cases hi : i.val < n - 1
            · exact (hza ⟨i.val, hi⟩).trans (hu_cl ⟨i.val, hi⟩).symm
            · have hieq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hieq]; exact hlast.symm
          rwa [hzu]
    have hle : (insert v (baseClique (appendCoord p a) \ D)).ncard ≤ k :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hD.2 u huD)
    rw [Set.ncard_insert_of_notMem (fun h => hv_not_cl h.1) (Set.toFinite _)] at hle
    have htot := ncard_sdiff_add_inter (baseClique (appendCoord p a)) D
    rw [baseClique_ncard (by omega), Set.inter_comm] at htot
    omega
  rw [superBlock_ncard_eq_sum hn]
  have hsum : ∑ a ∈ (Finset.univ : Finset (Fin m)).erase a₀, (m - k + 1) ≤
      ∑ a : Fin m, (D ∩ baseClique (appendCoord p a)).ncard := by
    calc ∑ a ∈ (Finset.univ : Finset (Fin m)).erase a₀, (m - k + 1)
        ≤ ∑ a ∈ (Finset.univ : Finset (Fin m)).erase a₀,
            (D ∩ baseClique (appendCoord p a)).ncard :=
          Finset.sum_le_sum (fun a ha => hother a (Finset.ne_of_mem_erase ha))
      _ ≤ ∑ a : Fin m, (D ∩ baseClique (appendCoord p a)).ncard :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset a₀ Finset.univ)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have halg : m * (m - k) + (k - 1) = (m - 1) * (m - k + 1) := by
    zify [show k ≤ m by omega, show 1 ≤ m by omega, show 1 ≤ k by omega]
    ring
  omega

private lemma superBlock_ncard_ge {n m k : ℕ} (hn : 2 ≤ n)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) {D : Set (Fin n → Fin m)}
    (hD : IsKLimitedDominatingSet (sierpinskiGraph n m) k D)
    (p : Fin (n - 2) → Fin m) :
    m * (m - k) ≤ (D ∩ superBlock p).ncard := by
  by_cases hex : ∃ a₀ : Fin m, D ∩ baseClique (appendCoord p a₀) = ∅
  · rcases hex with ⟨a₀, ha₀⟩
    have h := superBlock_empty_clique_surplus hn hk1 hkm hD p ha₀
    omega
  · push Not at hex
    rw [superBlock_ncard_eq_sum hn]
    calc m * (m - k) = ∑ _a : Fin m, (m - k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ a : Fin m, (D ∩ baseClique (appendCoord p a)).ncard :=
          Finset.sum_le_sum (fun a _ =>
            baseClique_inter_ge_of_nonempty (by omega) hD (hex a))

private lemma card_ge_of_isKLimited {n m k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1)
    {D : Set (Fin n → Fin m)} (hD : IsKLimitedDominatingSet (sierpinskiGraph n m) k D) :
    (m - k) * m ^ (n - 1) ≤ D.ncard := by
  by_cases hn1 : n = 1
  · subst hn1
    have hne : D.Nonempty := by
      let v₀ : Fin 1 → Fin m := fun _ => ⟨0, by omega⟩
      by_cases hv : v₀ ∈ D
      · exact ⟨v₀, hv⟩
      · obtain ⟨u, hu, _⟩ := hD.1 v₀ hv
        exact ⟨u, hu⟩
    let y₀ : Fin (1 - 1) → Fin m := fun i => Fin.elim0 i
    have hcl : baseClique y₀ = Set.univ := by
      ext u; simp [baseClique]
    have hge := baseClique_inter_ge_of_nonempty (le_refl 1) hD (y := y₀)
      (by simpa [hcl] using hne)
    simpa [hcl] using hge
  · have hn2 : 2 ≤ n := by omega
    rw [ncard_eq_sum_superBlock]
    calc (m - k) * m ^ (n - 1)
        = m ^ (n - 2) * (m * (m - k)) := by
          have hpow : m ^ (n - 1) = m ^ (n - 2) * m := by
            rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
          rw [hpow]; ring
      _ = ∑ _p : Fin (n - 2) → Fin m, m * (m - k) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            smul_eq_mul]
      _ ≤ ∑ p : Fin (n - 2) → Fin m, (D ∩ superBlock p).ncard :=
          Finset.sum_le_sum (fun p _ => superBlock_ncard_ge hn2 hk1 hkm hD p)

/-! ### Part D: Empty-base-clique constructions refuting the Section 5 proof claim -/

private lemma mod_add_one_ne_self {m x : ℕ} (hm : 2 ≤ m) (hx : x < m) :
    x ≠ (x + 1) % m := by
  by_cases h : x + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have hxeq : x + 1 = m := by omega
    rw [hxeq, Nat.mod_self]; omega

private lemma mod_add_two_ne_self {m x : ℕ} (hm : 3 ≤ m) (hx : x < m) :
    x ≠ ((x + 1) % m + 1) % m := by
  by_cases h1 : x + 1 < m
  · rw [Nat.mod_eq_of_lt h1]
    by_cases h2 : x + 2 < m
    · rw [Nat.mod_eq_of_lt h2]; omega
    · have hxeq : x + 1 + 1 = m := by omega
      rw [hxeq, Nat.mod_self]; omega
  · have hxeq : x + 1 = m := by omega
    rw [hxeq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private def nonConstPrefix {n m : ℕ} (hm : 2 ≤ m) : Fin (n - 1) → Fin m :=
  fun i => if i.val = n - 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private def emptyCliqueMinSet (n m : ℕ) (hn : 3 ≤ n) : Set (Fin n → Fin m) :=
  {u | (u ⟨n - 2, by omega⟩).val ≠ ((u ⟨n - 3, by omega⟩).val + 1) % m}

private lemma emptyCliqueMinSet_ncard {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    (emptyCliqueMinSet n m hn).ncard = (m - 1) * m ^ (n - 1) := by
  open scoped Classical in
  rw [ncard_eq_sum_baseClique]
  have hy_val : ∀ y : Fin (n - 1) → Fin m,
      (emptyCliqueMinSet n m hn ∩ baseClique y).ncard =
        if (y ⟨n - 2, by omega⟩).val ≠ ((y ⟨n - 3, by omega⟩).val + 1) % m then m else 0 := by
    intro y
    split_ifs with hy
    · have hsub : baseClique y ⊆ emptyCliqueMinSet n m hn := by
        intro u hu
        have h2 := hu ⟨n - 2, by omega⟩
        have h3 := hu ⟨n - 3, by omega⟩
        simpa [emptyCliqueMinSet, h2, h3] using hy
      rw [Set.inter_eq_right.mpr hsub, baseClique_ncard (by omega)]
    · have hdisj : emptyCliqueMinSet n m hn ∩ baseClique y = ∅ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro huD huy
        have h2 := huy ⟨n - 2, by omega⟩
        have h3 := huy ⟨n - 3, by omega⟩
        exact hy (by simpa [emptyCliqueMinSet, h2, h3] using huD)
      rw [hdisj, Set.ncard_empty]
  simp_rw [hy_val]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hcnt : (Finset.univ.filter (fun y : Fin (n - 1) → Fin m =>
      (y ⟨n - 2, by omega⟩).val ≠ ((y ⟨n - 3, by omega⟩).val + 1) % m)).card =
      (m - 1) * m ^ (n - 2) := by
    let e : (Fin (n - 1) → Fin m) ≃ (Fin (n - 2) → Fin m) × Fin m :=
      splitLastEquiv (n := n - 1) (by omega)
    have hidx : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hbij : (Finset.univ.filter (fun y : Fin (n - 1) → Fin m =>
        (y ⟨n - 2, by omega⟩).val ≠ ((y ⟨n - 3, by omega⟩).val + 1) % m)).card =
        (Finset.univ.filter (fun p : (Fin (n - 2) → Fin m) × Fin m =>
          p.2.val ≠ ((p.1 ⟨n - 3, by omega⟩).val + 1) % m)).card := by
      refine Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simpa [e, splitLastEquiv, prefixOf, hidx] using hy
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h2 : (e.symm p) ⟨n - 2, by omega⟩ = p.2 := by
          simp [e, splitLastEquiv, show ¬ (n - 2 < n - 1 - 1) by omega]
        have h3 : (e.symm p) ⟨n - 3, by omega⟩ = p.1 ⟨n - 3, by omega⟩ := by
          simp [e, splitLastEquiv, show n - 3 < n - 1 - 1 by omega]
        simpa [h2, h3] using hp
    rw [hbij]
    have hfib : (Finset.univ.filter (fun p : (Fin (n - 2) → Fin m) × Fin m =>
        p.2.val ≠ ((p.1 ⟨n - 3, by omega⟩).val + 1) % m)).card =
        ∑ q : Fin (n - 2) → Fin m,
          (Finset.univ.filter (fun a : Fin m =>
            a.val ≠ ((q ⟨n - 3, by omega⟩).val + 1) % m)).card := by
      rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro q _
      rw [← Finset.card_filter]
    rw [hfib]
    have hinner : ∀ q : Fin (n - 2) → Fin m,
        (Finset.univ.filter (fun a : Fin m =>
          a.val ≠ ((q ⟨n - 3, by omega⟩).val + 1) % m)).card = m - 1 := by
      intro q
      let bad : Fin m := ⟨((q ⟨n - 3, by omega⟩).val + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hset : Finset.univ.filter (fun a : Fin m =>
          a.val ≠ ((q ⟨n - 3, by omega⟩).val + 1) % m) = Finset.univ.erase bad := by
        ext a; simp [Fin.ext_iff, bad]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ bad), Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  rw [hcnt]
  have hpow : m ^ (n - 1) = m ^ (n - 2) * m := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  rw [hpow]; ring

private lemma emptyCliqueMinSet_isOneLimited {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    IsKLimitedDominatingSet (sierpinskiGraph n m) 1 (emptyCliqueMinSet n m hn) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [emptyCliqueMinSet, Set.mem_ofPred_eq, not_not] at hv
    by_cases hlast : v ⟨n - 1, by omega⟩ ≠ v ⟨n - 2, by omega⟩
    · let w : Fin n → Fin m := fun i =>
        if i.val < n - 2 then v i
        else if i.val = n - 2 then v ⟨n - 1, by omega⟩
        else v ⟨n - 2, by omega⟩
      refine ⟨w, ?_, adj_swap_last_two (by omega) (fun t ht => by simp [w, ht]) ?_ ?_ ?_⟩
      · simp only [emptyCliqueMinSet, Set.mem_ofPred_eq, w,
          show n - 3 < n - 2 by omega, ↓reduceIte, lt_self_iff_false]
        intro heq
        exact hlast (Fin.ext (heq.trans hv.symm))
      · simp [w]
        exact hlast.symm
      · simp [w]
      · simp [w, show ¬ (n - 1 < n - 2) by omega, show n - 1 ≠ n - 2 by omega]
    · push Not at hlast
      let w : Fin n → Fin m := fun i =>
        if i.val < n - 3 then v i
        else if i.val = n - 3 then v ⟨n - 2, by omega⟩
        else v ⟨n - 3, by omega⟩
      have hne3 : v ⟨n - 3, by omega⟩ ≠ v ⟨n - 2, by omega⟩ := by
        intro heq
        have hv0 := congrArg Fin.val heq
        rw [hv] at hv0
        exact mod_add_one_ne_self (by omega) (v ⟨n - 3, by omega⟩).isLt hv0
      refine ⟨w, ?_, ⟨⟨n - 3, by omega⟩, fun t ht => by simp [w, show t.val < n - 3 from ht],
        ?_, fun t ht => ?_⟩⟩
      · simp only [emptyCliqueMinSet, Set.mem_ofPred_eq, w,
          show ¬ (n - 2 < n - 3) by omega, show n - 2 ≠ n - 3 by omega,
          lt_self_iff_false, ↓reduceIte]
        rw [hv]
        exact mod_add_two_ne_self hm (v ⟨n - 3, by omega⟩).isLt
      · simp [w]
        exact hne3
      · have hgt3 : n - 3 < t.val := ht
        have htlt := t.isLt
        have hcase : t = ⟨n - 2, by omega⟩ ∨ t = ⟨n - 1, by omega⟩ := by
          by_cases ht2 : t.val = n - 2
          · left; exact Fin.ext ht2
          · right; exact Fin.ext (by dsimp; omega)
        rcases hcase with hteq | hteq
        · rw [hteq]; simp [w, show ¬ (n - 2 < n - 3) by omega, show n - 2 ≠ n - 3 by omega]
        · rw [hteq]; simp [w, hlast, show ¬ (n - 1 < n - 3) by omega, show n - 1 ≠ n - 3 by omega]
  · intro u hu
    have hsub : ((sierpinskiGraph n m).neighborSet u \ emptyCliqueMinSet n m hn).Subsingleton := by
      intro w₁ hw₁ w₂ hw₂
      have hout : ∀ w ∈ (sierpinskiGraph n m).neighborSet u \ emptyCliqueMinSet n m hn,
          ¬ ∀ t : Fin n, t.val < n - 1 → u t = w t := by
        intro w ⟨_, hwD⟩ hsame
        apply hwD
        have h2 := hsame ⟨n - 2, by omega⟩ (show n - 2 < n - 1 by omega)
        have h3 := hsame ⟨n - 3, by omega⟩ (show n - 3 < n - 1 by omega)
        simpa [emptyCliqueMinSet, ← h2, ← h3] using hu
      exact linking_neighbor_unique (by omega) hw₁.1 hw₂.1 (hout w₁ hw₁) (hout w₂ hw₂)
    exact ncard_le_one_of_subsingleton hsub

end SierpinskiKLimitedDom

/-! ### Exported main theorems -/

public section

namespace SierpinskiKLimitedDom

/-- Upper bound for Conjecture 12 of Božović (`arXiv:2610.01584v1`):
$\gamma_k^{\mathrm{L}}(S(n, m)) \le (m - k)\, m^{n - 1}$ for all $n \ge 1$ and
$1 \le k \le m - 1$. -/
theorem kLimitedDomNum_sierpinski_le {n m k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    kLimitedDomNum (sierpinskiGraph n m) k ≤ (m - k) * m ^ (n - 1) := by
  by_cases hn1 : n = 1
  · subst hn1
    let D : Set (Fin 1 → Fin m) := {u | (u 0).val < m - k}
    have hD_card : D.ncard = m - k := by
      open scoped Classical in
      rw [Set.ncard_eq_toFinset_card']
      have hbij : D.toFinset.card = (Finset.range (m - k)).card := by
        refine Finset.card_bij (fun u _ => (u 0).val) ?_ ?_ ?_
        · intro u hu
          rw [Set.mem_toFinset] at hu
          exact Finset.mem_range.mpr hu
        · intro u₁ _ u₂ _ heq
          funext i
          fin_cases i
          exact Fin.ext heq
        · intro a ha
          rw [Finset.mem_range] at ha
          refine ⟨fun _ => ⟨a, by omega⟩, ?_, rfl⟩
          rw [Set.mem_toFinset]; exact ha
      rw [hbij, Finset.card_range]
    have hD_valid : IsKLimitedDominatingSet (sierpinskiGraph 1 m) k D := by
      refine ⟨?_, ?_⟩
      · intro v hv
        let u₀ : Fin 1 → Fin m := fun _ => ⟨0, by omega⟩
        have hu₀ : u₀ ∈ D := by show 0 < m - k; omega
        refine ⟨u₀, hu₀, adj_same_prefix (le_refl 1) (fun t ht => by omega) ?_⟩
        intro h0
        apply hv
        have hveq : v = u₀ := by funext i; fin_cases i; exact h0
        rwa [hveq]
      · intro u _
        have hsub : (sierpinskiGraph 1 m).neighborSet u \ D ⊆ Set.univ \ D :=
          Set.sdiff_subset_sdiff_left (Set.subset_univ _)
        have htot := ncard_sdiff_add_inter (Set.univ : Set (Fin 1 → Fin m)) D
        rw [Set.univ_inter, hD_card, Set.ncard_univ, Nat.card_eq_fintype_card,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one] at htot
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by omega)
    simpa [hD_card] using kLimitedDomNum_le hD_valid
  · have hn2 : 2 ≤ n := by omega
    calc kLimitedDomNum (sierpinskiGraph n m) k
        ≤ (circDom n m k hn2).ncard := kLimitedDomNum_le (circDom_isKLimited hn2 hk1 hkm)
      _ = (m - k) * m ^ (n - 1) := circDom_ncard hn2 hk1 hkm

/-- Lower bound for Conjecture 12 of Božović (`arXiv:2610.01584v1`):
$(m - k)\, m^{n - 1} \le \gamma_k^{\mathrm{L}}(S(n, m))$ for all $n \ge 1$ and
$1 \le k \le m - 1$. -/
theorem kLimitedDomNum_sierpinski_ge {n m k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    (m - k) * m ^ (n - 1) ≤ kLimitedDomNum (sierpinskiGraph n m) k :=
  le_kLimitedDomNum (fun _ hD => card_ge_of_isKLimited hn hk1 hkm hD)

/-- **Proof of Conjecture 12 of Božović (`arXiv:2610.01584v1`)**:
For all integers $n \ge 1$ and $1 \le k \le m - 1$,
$$\gamma_k^{\mathrm{L}}(S(n, m)) = (m - k)\, m^{n - 1}.$$ -/
theorem conjecture_12 {n m k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    kLimitedDomNum (sierpinskiGraph n m) k = (m - k) * m ^ (n - 1) :=
  le_antisymm (kLimitedDomNum_sierpinski_le hn hk1 hkm) (kLimitedDomNum_sierpinski_ge hn hk1 hkm)

/-- **Refutation of the base-clique claim in Theorems 10 and 11 of `arXiv:2610.01584v1`**:
For all $n \ge 3$, $m \ge 2$, and $k \ge 1$, there exists a $k$-limited dominating set of
$S(n, m)$ that is completely disjoint from a base clique. -/
theorem exists_kLimitedDom_with_empty_base_clique {n m k : ℕ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ∃ (D : Set (Fin n → Fin m)) (y : Fin (n - 1) → Fin m),
      IsKLimitedDominatingSet (sierpinskiGraph n m) k D ∧ D ∩ baseClique y = ∅ := by
  let y : Fin (n - 1) → Fin m := nonConstPrefix hm
  let D : Set (Fin n → Fin m) := (baseClique y)ᶜ
  refine ⟨D, y, ⟨?_, ?_⟩, Set.compl_inter_self _⟩
  · intro v hv
    have hv_cl : v ∈ baseClique y := not_not.mp hv
    have hv3 : v ⟨n - 3, by omega⟩ = ⟨0, by omega⟩ := by
      have h := hv_cl ⟨n - 3, by omega⟩
      simpa [y, nonConstPrefix, show n - 3 ≠ n - 2 by omega] using h
    have hv2 : v ⟨n - 2, by omega⟩ = ⟨1, by omega⟩ := by
      have h := hv_cl ⟨n - 2, by omega⟩
      simpa [y, nonConstPrefix] using h
    by_cases hlast : v ⟨n - 1, by omega⟩ ≠ ⟨1, by omega⟩
    · let w : Fin n → Fin m := fun i =>
        if i.val < n - 2 then v i
        else if i.val = n - 2 then v ⟨n - 1, by omega⟩
        else ⟨1, by omega⟩
      refine ⟨w, ?_, adj_swap_last_two (by omega) (fun t ht => by simp [w, ht]) ?_ ?_ ?_⟩
      · intro hw_cl
        have hw2 := hw_cl ⟨n - 2, by omega⟩
        simp [w, y, nonConstPrefix] at hw2
        exact hlast hw2
      · simp [w, hv2]
        exact hlast.symm
      · simp [w]
      · simp [w, hv2, show ¬ (n - 1 < n - 2) by omega, show n - 1 ≠ n - 2 by omega]
    · push Not at hlast
      let w : Fin n → Fin m := fun i =>
        if i.val < n - 3 then v i
        else if i.val = n - 3 then ⟨1, by omega⟩
        else ⟨0, by omega⟩
      refine ⟨w, ?_, ⟨⟨n - 3, by omega⟩, fun t ht => by simp [w, show t.val < n - 3 from ht],
        ?_, fun t ht => ?_⟩⟩
      · intro hw_cl
        have hw2 := hw_cl ⟨n - 2, by omega⟩
        simp [w, y, nonConstPrefix, show ¬ (n - 2 < n - 3) by omega,
          show n - 2 ≠ n - 3 by omega] at hw2
      · simp [w, hv3]
      · have hgt3 : n - 3 < t.val := ht
        have htlt := t.isLt
        have hcase : t = ⟨n - 2, by omega⟩ ∨ t = ⟨n - 1, by omega⟩ := by
          by_cases ht2 : t.val = n - 2
          · left; exact Fin.ext ht2
          · right; exact Fin.ext (by dsimp; omega)
        rcases hcase with hteq | hteq
        · rw [hteq]; simp [w, hv2, hv3, show ¬ (n - 2 < n - 3) by omega, show n - 2 ≠ n - 3 by omega]
        · rw [hteq]; simp [w, hlast, hv3, show ¬ (n - 1 < n - 3) by omega, show n - 1 ≠ n - 3 by omega]
  · intro u hu
    have hsub : ((sierpinskiGraph n m).neighborSet u \ D).Subsingleton := by
      intro w₁ hw₁ w₂ hw₂
      have hout : ∀ w ∈ (sierpinskiGraph n m).neighborSet u \ D,
          ¬ ∀ t : Fin n, t.val < n - 1 → u t = w t := by
        intro w ⟨_, hwD⟩ hsame
        have hw_cl : w ∈ baseClique y := not_not.mp hwD
        exact hu (fun i => (hsame ⟨i.val, by omega⟩ i.isLt).trans (hw_cl i))
      exact linking_neighbor_unique (by omega) hw₁.1 hw₂.1 (hout w₁ hw₁) (hout w₂ hw₂)
    exact (ncard_le_one_of_subsingleton hsub).trans hk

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
  let y : Fin (n - 1) → Fin m := nonConstPrefix (by omega)
  refine ⟨emptyCliqueMinSet n m hn, y, emptyCliqueMinSet_isOneLimited hn hm, ?_, ?_⟩
  · rw [emptyCliqueMinSet_ncard hn hm, conjecture_12 (by omega) (le_refl 1) (by omega)]
  · ext u
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro huD huy
    have h2 : u ⟨n - 2, by omega⟩ = ⟨1, by omega⟩ := by
      have h := huy ⟨n - 2, by omega⟩
      simpa [y, nonConstPrefix] using h
    have h3 : u ⟨n - 3, by omega⟩ = ⟨0, by omega⟩ := by
      have h := huy ⟨n - 3, by omega⟩
      simpa [y, nonConstPrefix, show n - 3 ≠ n - 2 by omega] using h
    simp only [emptyCliqueMinSet, Set.mem_ofPred_eq, h2, h3] at huD
    exact huD (by rw [Nat.mod_eq_of_lt (by omega)])

/-- **Exact rigidity for $k \ge 2$**: For all $n \ge 1$ and $2 \le k \le m - 1$, every
minimum $k$-limited dominating set $D$ of $S(n, m)$ intersects every base clique in
exact cardinality $m - k$. -/
theorem card_inter_baseClique_eq_of_min_kLimitedDom {n m k : ℕ}
    (hn : 1 ≤ n) (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) {D : Set (Fin n → Fin m)}
    (hD : IsKLimitedDominatingSet (sierpinskiGraph n m) k D)
    (hmin : D.ncard = kLimitedDomNum (sierpinskiGraph n m) k)
    (y : Fin (n - 1) → Fin m) :
    (D ∩ baseClique y).ncard = m - k := by
  have hk1 : 1 ≤ k := by omega
  rw [conjecture_12 hn hk1 hkm] at hmin
  by_cases hn1 : n = 1
  · subst hn1
    have hcl : baseClique y = Set.univ := by ext u; simp [baseClique]
    simpa [hcl] using hmin
  · have hn2 : 2 ≤ n := by omega
    have hnonempty : ∀ y' : Fin (n - 1) → Fin m, (D ∩ baseClique y').Nonempty := by
      intro y'
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      let p₀ : Fin (n - 2) → Fin m := fun i => y' ⟨i.val, by omega⟩
      let a₀ : Fin m := y' ⟨n - 2, by omega⟩
      have hy'_eq : appendCoord p₀ a₀ = y' := by
        funext i
        have hilt := i.isLt
        simp only [appendCoord, p₀, a₀]
        split_ifs with hi
        · rfl
        · congr 1; ext; dsimp; omega
      have hsurp : m * (m - k) + (k - 1) ≤ (D ∩ superBlock p₀).ncard :=
        superBlock_empty_clique_surplus hn2 hk1 hkm hD p₀ (hy'_eq.symm ▸ hempty)
      have hsum : (m - k) * m ^ (n - 1) + (k - 1) ≤ D.ncard := by
        rw [ncard_eq_sum_superBlock, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
        have hrest : ∑ _p ∈ (Finset.univ : Finset (Fin (n - 2) → Fin m)).erase p₀, m * (m - k) ≤
            ∑ p ∈ (Finset.univ : Finset (Fin (n - 2) → Fin m)).erase p₀,
              (D ∩ superBlock p).ncard :=
          Finset.sum_le_sum (fun p _ => superBlock_ncard_ge hn2 hk1 hkm hD p)
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p₀),
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at hrest
        have hpow : m ^ (n - 1) = m ^ (n - 2) * m := by
          rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
        have hpos : 1 ≤ m ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
        have hmul : (m - k) * m ^ (n - 1) =
            m * (m - k) + (m ^ (n - 2) - 1) * (m * (m - k)) := by
          rw [hpow]
          zify [hpos]
          ring
        omega
      omega
    have hall : ∀ y' : Fin (n - 1) → Fin m, m - k ≤ (D ∩ baseClique y').ncard :=
      fun y' => baseClique_inter_ge_of_nonempty hn hD (hnonempty y')
    have hsum_eq : ∑ y' : Fin (n - 1) → Fin m, (D ∩ baseClique y').ncard =
        ∑ _y' : Fin (n - 1) → Fin m, (m - k) := by
      rw [← ncard_eq_sum_baseClique, hmin]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    have hle_sum : ∀ y' ∈ (Finset.univ : Finset (Fin (n - 1) → Fin m)),
        m - k ≤ (D ∩ baseClique y').ncard := fun y' _ => hall y'
    exact ((Finset.sum_eq_sum_iff_of_le hle_sum).mp hsum_eq.symm y (Finset.mem_univ y)).symm

end SierpinskiKLimitedDom

end
