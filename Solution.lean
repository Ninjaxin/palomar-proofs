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

public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-!
# Complete Resolution and Disproof of Conjecture 4.2 of Maki (arXiv:2612.03786v1)

In Section 4 of T. Maki,
*Extremal elements of the family of subtraction sets with common $\mathcal{P}$-positions in
subtraction games*,
[arXiv:2612.03786v1](https://arxiv.org/abs/2612.03786) (Dec 2026),
for an $n$-pile subtraction game on $\mathcal{X} = (\mathbb{N}_0)^n$ ($n \ge 1$) with
$\mathcal{P}$-position set $W \subseteq \mathcal{X}$, the family of subtraction sets realizing
$W$ is $\mathscr{S}(W) := \{S \subseteq \mathcal{X} \setminus \{\vec{0}\} \mid \mathcal{P}(S) = W\}$,
with maximum element $M := (W - W)^c$ whenever $\mathscr{S}(W) \ne \emptyset$.

Maki proved (Theorem 1.3 / Theorem 3.1) that $(S - M) \cap W = \{\vec{0}\}$ is a sufficient
condition for $S \in \mathscr{S}(W)$ to be the minimum element of $\mathscr{S}(W)$, and posed
its converse as:

> **Conjecture 4.2.** If $S$ is minimum in $\mathscr{S}(W)$, then $(S - M) \cap W = \{\vec{0}\}$,
> where $M = (W - W)^c$.

Conditioned on Conjecture 4.2, Maki deduced:
- **Theorem 4.3:** If $\mathscr{S}(W)$ has a minimum element, then $W \setminus \{\vec{0}\}$ is
  reflexive (and claimed in the immediately following Example that for $\mathcal{X} = \mathbb{N}_0$
  and $W = 5\mathbb{N}_0 + \{0, 1\}$, $\mathscr{S}(W)$ has no minimum element under Conjecture 4.2).
- **Corollary 4.5:** If $\mathscr{S}(W)$ has a minimum element, then $(W \setminus \{\vec{0}\})^*$
  is minimum in $\mathscr{S}(W)$.
- **Corollary 4.6:** $\mathscr{S}(W)$ has a minimum element iff
  $((W \setminus \{\vec{0}\})^* - (W - W)^c) \cap W = \{\vec{0}\}$.

We completely resolve Section 4 of Maki's paper:

1. **Exact Necessary and Sufficient Criterion (`isMinInSubFamily_iff_subset_essentialMoves`,
   `exists_minInSubFamily_iff`):**
   In every dimension $n \ge 1$, define the set of *essential moves*
   $$\operatorname{Ess}(W) := \{s \in M \mid \exists w \in W,\; (\{w + s\} - M) \cap W = \{w\}\}.$$
   We prove that for any $S \in \mathscr{S}(W)$, $S$ is minimum in $\mathscr{S}(W)$ if and only if
   $S \subseteq \operatorname{Ess}(W)$ (and $\mathscr{S}(W)$ has a minimum element iff
   $\operatorname{Ess}(W) \in \mathscr{S}(W)$, in which case $\operatorname{Min}(\mathscr{S}(W)) =
   \operatorname{Ess}(W)$). Maki's Theorem 3.1 is precisely the special case $w = \vec{0}$ for every
   $s \in S$; Conjecture 4.2 fails whenever an essential move is forced only at a nonzero $w \in W$.

2. **Refutation of Conjecture 4.2, Theorem 4.3, Corollary 4.5, and Corollary 4.6 in Every Dimension
   $n \ge 1$ with Unbounded Failure (`maki_example_has_min_element`, `not_conjecture_4_2`,
   `conjecture_4_2_unbounded_failure`, `not_theorem_4_3_conclusion`,
   `not_corollary_4_5_conclusion`, `not_corollary_4_6_conclusion`):**
   For every dimension $n \ge 1$ and every integer $m \ge 1$, let
   $$W_{n,m} := \{x \in (\mathbb{N}_0)^n \mid x_0 \bmod (3m + 2) \le m\}, \qquad
     S_{n,m} := \{(m+1)e_0,\; (2m+1)e_0\}.$$
   (For $n = 1, m = 1$, $W_{1,1} = 5\mathbb{N}_0 + \{0, 1\}$ is verbatim Maki's own Example following
   Theorem 4.3, and $S_{1,1} = \{2, 3\}$.) We prove that:
   - $S_{n,m}$ is the unique minimum element of $\mathscr{S}(W_{n,m})$ (with $(m+1)e_0$ forced at
     $w = \vec{0}$ and $(2m+1)e_0$ forced at $w = m e_0 \ne \vec{0}$);
   - $(S_{n,m} - M_{n,m}) \cap W_{n,m} = \{k e_0 \mid 0 \le k \le m\}$ has exact cardinality
     $m + 1$ (disproving Conjecture 4.2 with unbounded failure as $m \to \infty$);
   - $W_{n,m} \setminus \{\vec{0}\}$ is **not** reflexive, $(W_{n,m} \setminus \{\vec{0}\})^*
     \notin \mathscr{S}(W_{n,m})$, and $((W_{n,m} \setminus \{\vec{0}\})^* - M_{n,m}) \cap W_{n,m}
     \ne \{\vec{0}\}$ (unconditionally disproving the conclusions of Theorem 4.3, Corollary 4.5,
     and Corollary 4.6 in every dimension $n \ge 1$).
-/

@[expose] public section

namespace SubtractionGameExtremal

/-! ### Part 1: Verbatim definitions and foundations of $n$-pile subtraction games -/

/-- The board $\mathcal{X} = (\mathbb{N}_0)^n$ of positions in an $n$-pile subtraction game. -/
abbrev Pos (n : ℕ) : Type := Fin n → ℕ

/-- Minkowski sum $U + V := \{x \in \mathcal{X} \mid \exists u \in U,\; \exists v \in V,\; x = u + v\}$. -/
def setAdd {n : ℕ} (U V : Set (Pos n)) : Set (Pos n) :=
  {x | ∃ u ∈ U, ∃ v ∈ V, x = u + v}

/-- Exact subtraction $U - V := \{x \in \mathcal{X} \mid \exists u \in U,\; \exists v \in V,\; x + v = u\}$
within $\mathcal{X} = (\mathbb{N}_0)^n$ (coordinatewise exact difference, without truncation). -/
def setSub {n : ℕ} (U V : Set (Pos n)) : Set (Pos n) :=
  {x | ∃ u ∈ U, ∃ v ∈ V, x + v = u}

/-- Total number of tokens across all $n$ piles (the termination measure). -/
def coordSum {n : ℕ} (x : Pos n) : ℕ :=
  ∑ i : Fin n, x i

/-- A single legal move $x \to y$ in the subtraction game $G(S)$: $y \in x - (S \setminus \{\vec{0}\})$. -/
def Move {n : ℕ} (S : Set (Pos n)) (y x : Pos n) : Prop :=
  ∃ s ∈ S, s ≠ 0 ∧ y + s = x

lemma move_coordSum_lt {n : ℕ} {S : Set (Pos n)} {y x : Pos n} (h : Move S y x) :
    coordSum y < coordSum x := by
  rcases h with ⟨s, _, hs0, rfl⟩
  have hex : ∃ i : Fin n, 0 < s i := by
    by_contra hall
    push Not at hall
    apply hs0
    funext i
    exact Nat.eq_zero_of_le_zero (hall i)
  rcases hex with ⟨i₀, hi₀⟩
  unfold coordSum
  have hadd : (∑ i : Fin n, (y + s) i) = (∑ i : Fin n, y i) + ∑ i : Fin n, s i := by
    simpa [Pi.add_apply] using Finset.sum_add_distrib (f := y) (g := s) (s := Finset.univ)
  rw [hadd]
  have hpos : 0 < ∑ i : Fin n, s i :=
    lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
  omega

/-- Well-founded normal-play recursion defining the $\mathcal{P}$-positions of $G(S)$:
a position $x$ is a $\mathcal{P}$-position iff every legal option $y \in x - S$ is an
$\mathcal{N}$-position. -/
def isPPositionAux {n : ℕ} (S : Set (Pos n)) : Pos n → Prop :=
  WellFounded.fix (InvImage.wf coordSum wellFounded_lt) fun x rec =>
    ∀ y, (h : Move S y x) → ¬ rec y (move_coordSum_lt h)

/-- The set $\mathcal{P}(S)$ of $\mathcal{P}$-positions of the normal-play subtraction game $G(S)$. -/
def pPositions {n : ℕ} (S : Set (Pos n)) : Set (Pos n) :=
  {x | isPPositionAux S x}

/-- The set $\mathcal{N}(S) = \mathcal{P}(S)^c$ of $\mathcal{N}$-positions of $G(S)$. -/
def nPositions {n : ℕ} (S : Set (Pos n)) : Set (Pos n) :=
  (pPositions S)ᶜ

/-- The dual $S^* := \mathcal{P}(S) \setminus \{\vec{0}\}$ of a subtraction set $S$. -/
def dual {n : ℕ} (S : Set (Pos n)) : Set (Pos n) :=
  pPositions S \ {0}

/-- A subtraction set $S$ is *reflexive* if $(S^*)^* = S$. -/
def IsReflexive {n : ℕ} (S : Set (Pos n)) : Prop :=
  dual (dual S) = S

/-- The family $\mathscr{S}(W) := \{S \subseteq \mathcal{X} \setminus \{\vec{0}\} \mid \mathcal{P}(S) = W\}$
of subtraction sets whose $\mathcal{P}$-position set coincides with $W$. -/
def subFamily {n : ℕ} (W : Set (Pos n)) : Set (Set (Pos n)) :=
  {S | (0 : Pos n) ∉ S ∧ pPositions S = W}

/-- The candidate maximum subtraction set $M = (W - W)^c$ associated to $W$. -/
def maxSubSet {n : ℕ} (W : Set (Pos n)) : Set (Pos n) :=
  (setSub W W)ᶜ

/-- $S$ is the minimum element of $\mathscr{S}(W)$ under set inclusion. -/
def IsMinInSubFamily {n : ℕ} (S W : Set (Pos n)) : Prop :=
  S ∈ subFamily W ∧ ∀ S' ∈ subFamily W, S ⊆ S'

/-- The set of *essential moves* for $W$: moves $s \in M = (W - W)^c$ that uniquely cover some
$\mathcal{N}$-position $w + s \in W^c$, i.e. $(\{w + s\} - M) \cap W = \{w\}$. -/
def essentialMoves {n : ℕ} (W : Set (Pos n)) : Set (Pos n) :=
  {s ∈ maxSubSet W | ∃ w ∈ W, setSub {w + s} (maxSubSet W) ∩ W = {w}}

/-- Basis vector $k \cdot e_0 \in (\mathbb{N}_0)^n$ with $k$ in coordinate $0$ and $0$ elsewhere. -/
def e0 {n : ℕ} (_hn : 1 ≤ n) (k : ℕ) : Pos n :=
  fun i => if i.val = 0 then k else 0

/-- The periodic $\mathcal{P}$-position set
$W_{n,m} := \{x \in (\mathbb{N}_0)^n \mid x_0 \bmod (3m + 2) \le m\}$.
For $n = 1, m = 1$, this is verbatim Maki's Example $W = 5\mathbb{N}_0 + \{0, 1\}$. -/
def counterW {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : Set (Pos n) :=
  {x | x ⟨0, hn⟩ % (3 * m + 2) ≤ m}

/-- The two-element subtraction set $S_{n,m} := \{(m + 1) e_0,\; (2m + 1) e_0\}$.
For $n = 1, m = 1$, this is $S = \{2, 3\}$. -/
def counterS {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : Set (Pos n) :=
  {e0 hn (m + 1), e0 hn (2 * m + 1)}


/-- Defining recurrence of $\mathcal{P}(S)$ from normal play. -/
lemma mem_pPositions_iff {n : ℕ} {S : Set (Pos n)} {x : Pos n} :
    x ∈ pPositions S ↔ ∀ y, Move S y x → y ∉ pPositions S := by
  change isPPositionAux S x ↔ _
  unfold isPPositionAux
  rw [WellFounded.fix_eq]
  rfl

lemma zero_mem_pPositions {n : ℕ} (S : Set (Pos n)) : (0 : Pos n) ∈ pPositions S := by
  rw [mem_pPositions_iff]
  rintro y ⟨s, _, hs0, hys⟩
  exfalso
  apply hs0
  funext i
  have hi : y i + s i = 0 := congrFun hys i
  simp only [Pi.zero_apply]
  omega

lemma zero_notMem_dual {n : ℕ} (S : Set (Pos n)) : (0 : Pos n) ∉ dual S := by
  simp [dual]

/-- Lemma 2.2 of Maki: $(T + V) \cap U = \emptyset \iff T \cap (U - V) = \emptyset$. -/
lemma disjoint_setAdd_iff_disjoint_setSub {n : ℕ} (T U V : Set (Pos n)) :
    setAdd T V ∩ U = ∅ ↔ T ∩ setSub U V = ∅ := by
  constructor
  · intro h
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ht ⟨u, hu, v, hv, htv⟩
    have hmem : u ∈ setAdd T V ∩ U := ⟨⟨t, ht, v, hv, htv.symm⟩, hu⟩
    rw [h] at hmem
    exact hmem
  · intro h
    ext u
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨t, ht, v, hv, rfl⟩ hu
    have hmem : t ∈ T ∩ setSub U V := ⟨ht, ⟨t + v, hu, v, hv, rfl⟩⟩
    rw [h] at hmem
    exact hmem

/-- Theorem 2.1 of Maki: for $S \subseteq \mathcal{X} \setminus \{\vec{0}\}$,
$A = \mathcal{P}(S) \iff A^c = A + S$. -/
theorem pPositions_eq_iff {n : ℕ} {S : Set (Pos n)} (hS : (0 : Pos n) ∉ S) (A : Set (Pos n)) :
    A = pPositions S ↔ Aᶜ = setAdd A S := by
  constructor
  · rintro rfl
    ext x
    rw [Set.mem_compl_iff, mem_pPositions_iff]
    simp only [not_forall, not_not, setAdd, Set.mem_ofPred_eq, Move]
    constructor
    · rintro ⟨y, ⟨s, hs, _, hys⟩, hy⟩
      exact ⟨y, hy, s, hs, hys.symm⟩
    · rintro ⟨y, hy, s, hs, rfl⟩
      exact ⟨y, ⟨s, hs, fun h0 => hS (h0 ▸ hs), rfl⟩, hy⟩
  · intro hAc
    have hiff : ∀ k : ℕ, ∀ x : Pos n, coordSum x = k → (x ∈ A ↔ x ∈ pPositions S) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hkx
        rw [mem_pPositions_iff]
        have hxA : x ∈ A ↔ x ∉ setAdd A S := by
          rw [← hAc]
          simp
        rw [hxA]
        simp only [setAdd, Set.mem_ofPred_eq, not_exists, not_and, Move]
        constructor
        · intro hno y ⟨s, hs, hs0, hys⟩ hyP
          have hlt : coordSum y < k := hkx ▸ move_coordSum_lt ⟨s, hs, hs0, hys⟩
          have hyA : y ∈ A := (ih (coordSum y) hlt y rfl).2 hyP
          exact hno y hyA s hs hys.symm
        · intro hno y hyA s hs hxs
          have hs0 : s ≠ 0 := fun h0 => hS (h0 ▸ hs)
          have hmov : Move S y x := ⟨s, hs, hs0, hxs.symm⟩
          have hlt : coordSum y < k := hkx ▸ move_coordSum_lt hmov
          exact hno y hmov ((ih (coordSum y) hlt y rfl).1 hyA)
    ext x
    exact hiff (coordSum x) x rfl

lemma pPositions_disjoint_setAdd {n : ℕ} {S : Set (Pos n)} (hS : (0 : Pos n) ∉ S) :
    pPositions S ∩ setAdd (pPositions S) S = ∅ := by
  have h := (pPositions_eq_iff hS (pPositions S)).1 rfl
  rw [← h, Set.inter_compl_self]

lemma compl_pPositions_eq_setAdd {n : ℕ} {S : Set (Pos n)} (hS : (0 : Pos n) ∉ S) :
    (pPositions S)ᶜ = setAdd (pPositions S) S :=
  (pPositions_eq_iff hS (pPositions S)).1 rfl

lemma zero_notMem_maxSubSet {n : ℕ} {W : Set (Pos n)} (h0 : (0 : Pos n) ∈ W) :
    (0 : Pos n) ∉ maxSubSet W := by
  simp only [maxSubSet, Set.mem_compl_iff, not_not, setSub, Set.mem_ofPred_eq]
  exact ⟨0, h0, 0, h0, add_zero 0⟩

lemma setAdd_subset_compl_of_subset_maxSubSet {n : ℕ} {W S : Set (Pos n)}
    (hS : S ⊆ maxSubSet W) : setAdd W S ⊆ Wᶜ := by
  rintro x ⟨w, hw, s, hs, rfl⟩ hw'
  have hsub : s ∈ setSub W W := ⟨w + s, hw', w, hw, add_comm s w⟩
  exact hS hs hsub

lemma subset_maxSubSet_of_mem_subFamily {n : ℕ} {W S : Set (Pos n)}
    (hmem : S ∈ subFamily W) : S ⊆ maxSubSet W := by
  rcases hmem with ⟨hS0, hPW⟩
  intro s hs hWW
  rcases hWW with ⟨a, ha, b, hb, hsba⟩
  have ha' : a ∈ (pPositions S)ᶜ := by
    rw [compl_pPositions_eq_setAdd hS0]
    exact ⟨b, hPW.symm ▸ hb, s, hs, by rw [add_comm, hsba]⟩
  exact ha' (hPW.symm ▸ ha)

/-- Theorems 1.1 and 2.3 of Maki: whenever $\mathscr{S}(W) \ne \emptyset$,
$M = (W - W)^c$ is the maximum element of $\mathscr{S}(W)$. -/
theorem maxSubSet_is_maximum {n : ℕ} {W : Set (Pos n)} (hne : (subFamily W).Nonempty) :
    maxSubSet W ∈ subFamily W ∧ ∀ S ∈ subFamily W, S ⊆ maxSubSet W := by
  rcases hne with ⟨S₀, hS₀⟩
  have h0W : (0 : Pos n) ∈ W := hS₀.2 ▸ zero_mem_pPositions S₀
  have hM0 : (0 : Pos n) ∉ maxSubSet W := zero_notMem_maxSubSet h0W
  have hS₀M : S₀ ⊆ maxSubSet W := subset_maxSubSet_of_mem_subFamily hS₀
  have hWc : Wᶜ = setAdd W (maxSubSet W) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : x ∈ setAdd W S₀ := by
        have h := compl_pPositions_eq_setAdd hS₀.1
        rw [hS₀.2] at h
        rwa [← h]
      rcases hx' with ⟨w, hw, s, hs, rfl⟩
      exact ⟨w, hw, s, hS₀M hs, rfl⟩
    · exact setAdd_subset_compl_of_subset_maxSubSet (subset_refl _)
  refine ⟨⟨hM0, ((pPositions_eq_iff hM0 W).2 hWc).symm⟩, ?_⟩
  intro S hS
  exact subset_maxSubSet_of_mem_subFamily hS

/-- Theorems 1.2 and 2.4 of Maki: $\mathscr{S}(W) \ne \emptyset \iff \mathcal{P}(M) = W$
(with $\vec{0} \in W$). -/
theorem subFamily_nonempty_iff {n : ℕ} {W : Set (Pos n)} :
    (subFamily W).Nonempty ↔ (0 : Pos n) ∈ W ∧ pPositions (maxSubSet W) = W := by
  constructor
  · intro hne
    rcases hne with ⟨S₀, hS₀⟩
    have h0W : (0 : Pos n) ∈ W := hS₀.2 ▸ zero_mem_pPositions S₀
    exact ⟨h0W, (maxSubSet_is_maximum ⟨S₀, hS₀⟩).1.2⟩
  · rintro ⟨h0W, hPM⟩
    exact ⟨maxSubSet W, zero_notMem_maxSubSet h0W, hPM⟩

/-- Theorem 1.4 of Maki: $\mathscr{S}(W)$ is order-convex under inclusion. -/
theorem subFamily_convex {n : ℕ} {W S₁ S₂ S : Set (Pos n)}
    (h1 : S₁ ∈ subFamily W) (h2 : S₂ ∈ subFamily W) (h1S : S₁ ⊆ S) (hS2 : S ⊆ S₂) :
    S ∈ subFamily W := by
  have hS0 : (0 : Pos n) ∉ S := fun h0 => h2.1 (hS2 h0)
  have hSM : S ⊆ maxSubSet W := hS2.trans (subset_maxSubSet_of_mem_subFamily h2)
  refine ⟨hS0, ((pPositions_eq_iff hS0 W).2 ?_).symm⟩
  apply Set.Subset.antisymm
  · intro x hx
    have hx1 : x ∈ setAdd W S₁ := by
      have h := compl_pPositions_eq_setAdd h1.1
      rw [h1.2] at h
      rwa [← h]
    rcases hx1 with ⟨w, hw, s, hs, rfl⟩
    exact ⟨w, hw, s, h1S hs, rfl⟩
  · exact setAdd_subset_compl_of_subset_maxSubSet hSM

/-- Theorem 1.3 / Theorem 3.1 of Maki: $(S - M) \cap W = \{\vec{0}\}$ is sufficient for
$S \in \mathscr{S}(W)$ to be the minimum element of $\mathscr{S}(W)$. -/
theorem isMinInSubFamily_of_inter_eq_zero {n : ℕ} {W S : Set (Pos n)}
    (hS : S ∈ subFamily W) (hinter : setSub S (maxSubSet W) ∩ W = {0}) :
    IsMinInSubFamily S W := by
  refine ⟨hS, fun S₁ hS₁ s hs => ?_⟩
  have h0W : (0 : Pos n) ∈ W := hS.2 ▸ zero_mem_pPositions S
  have hsNc : s ∈ Wᶜ := by
    have h := compl_pPositions_eq_setAdd hS.1
    rw [hS.2] at h
    rw [h]
    exact ⟨0, h0W, s, hs, (zero_add s).symm⟩
  have hsAdd : s ∈ setAdd W S₁ := by
    have h := compl_pPositions_eq_setAdd hS₁.1
    rw [hS₁.2] at h
    rwa [← h]
  rcases hsAdd with ⟨w, hw, s₁, hs₁, hsw⟩
  have hs₁M : s₁ ∈ maxSubSet W := subset_maxSubSet_of_mem_subFamily hS₁ hs₁
  have hwmem : w ∈ setSub S (maxSubSet W) ∩ W := ⟨⟨s, hs, s₁, hs₁M, hsw.symm⟩, hw⟩
  rw [hinter, Set.mem_singleton_iff] at hwmem
  subst hwmem
  rw [hsw, zero_add]
  exact hs₁

/-- Necessary half of Larsson's reflexivity theorem (Theorem 4.4 of Maki):
if $S \subseteq \mathcal{X} \setminus \{\vec{0}\}$ is reflexive, then
$(S - S) \setminus \{\vec{0}\} \subseteq \mathcal{N}(S)$. -/
theorem isReflexive_imp_diff_subset_nPositions {n : ℕ} {S : Set (Pos n)}
    (hRef : IsReflexive S) :
    setSub S S \ {0} ⊆ nPositions S := by
  rintro x ⟨⟨s₁, hs₁, s₂, hs₂, hxs⟩, hx0⟩ hxP
  have hxDual : x ∈ dual S := ⟨hxP, hx0⟩
  have hdual0 : (0 : Pos n) ∉ dual S := zero_notMem_dual S
  have hs₁P : s₁ ∈ pPositions (dual S) := by
    have hs₁' : s₁ ∈ dual (dual S) := hRef.symm ▸ hs₁
    exact hs₁'.1
  have hs₂P : s₂ ∈ pPositions (dual S) := by
    have hs₂' : s₂ ∈ dual (dual S) := hRef.symm ▸ hs₂
    exact hs₂'.1
  have hs₁N : s₁ ∈ (pPositions (dual S))ᶜ := by
    rw [compl_pPositions_eq_setAdd hdual0]
    exact ⟨s₂, hs₂P, x, hxDual, by rw [add_comm, hxs]⟩
  exact hs₁N hs₁P

/-! ### Part 2: Exact necessary and sufficient characterization of minimum elements -/

lemma mem_essentialMoves_iff {n : ℕ} {W : Set (Pos n)} {s : Pos n} :
    s ∈ essentialMoves W ↔
      s ∈ maxSubSet W ∧ ∃ w ∈ W, ∀ w' ∈ W, ∀ s' ∈ maxSubSet W, w' + s' = w + s → w' = w := by
  simp only [essentialMoves, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hsM
  constructor
  · rintro ⟨w, hw, hEq⟩
    refine ⟨w, hw, fun w' hw' s' hs' heq => ?_⟩
    have hmem : w' ∈ setSub {w + s} (maxSubSet W) ∩ W := ⟨⟨w + s, rfl, s', hs', heq⟩, hw'⟩
    rwa [hEq, Set.mem_singleton_iff] at hmem
  · rintro ⟨w, hw, huniq⟩
    refine ⟨w, hw, Set.Subset.antisymm ?_ ?_⟩
    · rintro w' ⟨⟨u, hu, s', hs', hws⟩, hw'⟩
      rw [Set.mem_singleton_iff] at hu ⊢
      exact huniq w' hw' s' hs' (hu ▸ hws)
    · rintro w' hw'
      rw [Set.mem_singleton_iff] at hw'
      rw [hw']
      exact ⟨⟨w + s, rfl, s, hsM, rfl⟩, hw⟩

/-- **Exact characterization of forced moves (all dimensions $n \ge 1$):**
when $\mathscr{S}(W) \ne \emptyset$, a move $s \in \mathcal{X}$ lies in every
$S' \in \mathscr{S}(W)$ if and only if $s$ is an essential move of $W$. -/
theorem mem_all_subFamily_iff_mem_essentialMoves {n : ℕ} {W : Set (Pos n)}
    (hne : (subFamily W).Nonempty) (s : Pos n) :
    (∀ S' ∈ subFamily W, s ∈ S') ↔ s ∈ essentialMoves W := by
  have hM := maxSubSet_is_maximum hne
  constructor
  · intro hall
    have hsM : s ∈ maxSubSet W := hall (maxSubSet W) hM.1
    rw [mem_essentialMoves_iff]
    refine ⟨hsM, ?_⟩
    by_contra hno
    push Not at hno
    -- Show M \ {s} still lies in subFamily W, contradicting hall.
    let M' : Set (Pos n) := maxSubSet W \ {s}
    have hM'0 : (0 : Pos n) ∉ M' := fun h0 => hM.1.1 h0.1
    have hM'sub : M' ⊆ maxSubSet W := Set.sdiff_subset
    have hWc : Wᶜ = setAdd W M' := by
      apply Set.Subset.antisymm
      · intro x hx
        have hxM : x ∈ setAdd W (maxSubSet W) := by
          have h := compl_pPositions_eq_setAdd hM.1.1
          rw [hM.1.2] at h
          rwa [← h]
        rcases hxM with ⟨w, hw, t, htM, rfl⟩
        by_cases hts : t = s
        · subst hts
          rcases hno w hw with ⟨w', hw', s', hs'M, hws, hw'ne⟩
          have hs'ne : s' ≠ t := by
            intro heq
            subst heq
            apply hw'ne
            funext i
            have hi := congrFun hws i
            simp only [Pi.add_apply] at hi
            omega
          exact ⟨w', hw', s', ⟨hs'M, hs'ne⟩, hws.symm⟩
        · exact ⟨w, hw, t, ⟨htM, hts⟩, rfl⟩
      · exact setAdd_subset_compl_of_subset_maxSubSet hM'sub
    have hM'mem : M' ∈ subFamily W := ⟨hM'0, ((pPositions_eq_iff hM'0 W).2 hWc).symm⟩
    exact (hall M' hM'mem).2 rfl
  · intro hsEss S' hS'
    rw [mem_essentialMoves_iff] at hsEss
    rcases hsEss with ⟨hsM, w, hw, huniq⟩
    have hws_notW : w + s ∈ Wᶜ := setAdd_subset_compl_of_subset_maxSubSet (subset_refl _)
      ⟨w, hw, s, hsM, rfl⟩
    have hws_add : w + s ∈ setAdd W S' := by
      have h := compl_pPositions_eq_setAdd hS'.1
      rw [hS'.2] at h
      rwa [← h]
    rcases hws_add with ⟨w', hw', s', hs', heq⟩
    have hs'M : s' ∈ maxSubSet W := subset_maxSubSet_of_mem_subFamily hS' hs'
    have hw'eq : w' = w := huniq w' hw' s' hs'M heq.symm
    subst hw'eq
    have hs'eq : s' = s := by
      funext i
      have hi := congrFun heq i
      simp only [Pi.add_apply] at hi
      omega
    exact hs'eq ▸ hs'

/-- **Exact Replacement for Maki's Conjecture 4.2 (all dimensions $n \ge 1$):**
For $S \in \mathscr{S}(W)$, $S$ is the minimum element of $\mathscr{S}(W)$ if and only if
$S \subseteq \operatorname{Ess}(W)$, i.e., for every $s \in S$ there exists some $w \in W$
(not necessarily $\vec{0}$!) such that $(\{w + s\} - M) \cap W = \{w\}$. -/
theorem isMinInSubFamily_iff_subset_essentialMoves {n : ℕ} {W S : Set (Pos n)}
    (hS : S ∈ subFamily W) :
    IsMinInSubFamily S W ↔ S ⊆ essentialMoves W := by
  constructor
  · rintro ⟨_, hmin⟩ s hs
    exact (mem_all_subFamily_iff_mem_essentialMoves ⟨S, hS⟩ s).1 (fun S' hS' => hmin S' hS' hs)
  · intro hsub
    refine ⟨hS, fun S' hS' s hs => ?_⟩
    exact (mem_all_subFamily_iff_mem_essentialMoves ⟨S, hS⟩ s).2 (hsub hs) S' hS'

/-- **Exact Replacement for Maki's Corollary 4.6 (all dimensions $n \ge 1$):**
$\mathscr{S}(W)$ has a minimum element if and only if $\operatorname{Ess}(W) \in \mathscr{S}(W)$,
and in that case $\operatorname{Ess}(W)$ is the unique minimum element. -/
theorem exists_minInSubFamily_iff {n : ℕ} {W : Set (Pos n)} :
    (∃ S, IsMinInSubFamily S W) ↔ essentialMoves W ∈ subFamily W := by
  constructor
  · rintro ⟨S, hSmin⟩
    have hSub : S ⊆ essentialMoves W :=
      (isMinInSubFamily_iff_subset_essentialMoves hSmin.1).1 hSmin
    have hEssM : essentialMoves W ⊆ maxSubSet W := fun _ h => h.1
    have hM := (maxSubSet_is_maximum ⟨S, hSmin.1⟩).1
    exact subFamily_convex hSmin.1 hM hSub hEssM
  · intro hEss
    exact ⟨essentialMoves W, (isMinInSubFamily_iff_subset_essentialMoves hEss).2 (subset_refl _)⟩

/-! ### Part 3: Infinite counterexample family $W_{n,m}$, $S_{n,m}$ ($n \ge 1$, $m \ge 1$) -/

lemma e0_apply_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : e0 hn k ⟨0, hn⟩ = k := rfl

lemma e0_apply_of_ne_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {i : Fin n} (hi : i.val ≠ 0) :
    e0 hn k i = 0 := by
  simp [e0, hi]

lemma e0_zero {n : ℕ} (hn : 1 ≤ n) : e0 hn 0 = 0 := by
  funext i
  by_cases hi : i.val = 0 <;> simp [e0, hi]

lemma e0_add {n : ℕ} (hn : 1 ≤ n) (a b : ℕ) : e0 hn a + e0 hn b = e0 hn (a + b) := by
  funext i
  by_cases hi : i.val = 0 <;> simp [e0, hi]

lemma e0_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (e0 hn) := by
  intro a b hab
  have h := congrFun hab ⟨0, hn⟩
  simpa [e0] using h

lemma e0_ne_zero {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≠ 0) : e0 hn k ≠ 0 := by
  intro h
  exact hk (e0_injective hn (h.trans (e0_zero hn).symm))

lemma zero_mem_counterW {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : (0 : Pos n) ∈ counterW hn m := by
  simp [counterW]

lemma e0_mem_counterW_of_le {n : ℕ} (hn : 1 ≤ n) {m k : ℕ} (hk : k ≤ m) :
    e0 hn k ∈ counterW hn m := by
  change k % (3 * m + 2) ≤ m
  rw [Nat.mod_eq_of_lt (by omega)]
  exact hk

/-- Exact characterization of $M_{n,m} = (W_{n,m} - W_{n,m})^c$. -/
lemma mem_maxSubSet_counterW {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x : Pos n) :
    x ∈ maxSubSet (counterW hn m) ↔
      m + 1 ≤ x ⟨0, hn⟩ % (3 * m + 2) ∧ x ⟨0, hn⟩ % (3 * m + 2) ≤ 2 * m + 1 := by
  let P := 3 * m + 2
  have hWW : x ∈ setSub (counterW hn m) (counterW hn m) ↔
      x ⟨0, hn⟩ % P ≤ m ∨ 2 * m + 2 ≤ x ⟨0, hn⟩ % P := by
    constructor
    · rintro ⟨a, ha, b, hb, hxba⟩
      have h0 : x ⟨0, hn⟩ + b ⟨0, hn⟩ = a ⟨0, hn⟩ := congrFun hxba ⟨0, hn⟩
      change a ⟨0, hn⟩ % P ≤ m at ha
      change b ⟨0, hn⟩ % P ≤ m at hb
      have hmod : (x ⟨0, hn⟩ % P + b ⟨0, hn⟩ % P) % P = a ⟨0, hn⟩ % P := by
        rw [← Nat.add_mod, h0]
      by_contra hnot
      push Not at hnot
      have hlt : x ⟨0, hn⟩ % P + b ⟨0, hn⟩ % P < P := by omega
      rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
    · intro hor
      rcases hor with hle | hge
      · exact ⟨x, hle, 0, zero_mem_counterW hn m, add_zero x⟩
      · have hrlt : x ⟨0, hn⟩ % P < P := Nat.mod_lt _ (by omega)
        let d : ℕ := P - x ⟨0, hn⟩ % P
        have hd_le : d ≤ m := by omega
        have hbW : e0 hn d ∈ counterW hn m := e0_mem_counterW_of_le hn hd_le
        have haW : x + e0 hn d ∈ counterW hn m := by
          change (x ⟨0, hn⟩ + d) % P ≤ m
          have hdiv : x ⟨0, hn⟩ + d = (x ⟨0, hn⟩ / P + 1) * P := by
            have hdm := Nat.div_add_mod (x ⟨0, hn⟩) P
            have hmul : (x ⟨0, hn⟩ / P + 1) * P = P * (x ⟨0, hn⟩ / P) + P := by ring
            dsimp only [d]
            omega
          rw [hdiv, Nat.mul_mod_left]
          exact Nat.zero_le m
        exact ⟨x + e0 hn d, haW, e0 hn d, hbW, rfl⟩
  have hrlt : x ⟨0, hn⟩ % P < P := Nat.mod_lt _ (by omega)
  change ¬ (x ∈ setSub (counterW hn m) (counterW hn m)) ↔ _
  rw [hWW]
  dsimp only [P] at hrlt ⊢
  omega

lemma counterS_mem_subFamily {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    counterS hn m ∈ subFamily (counterW hn m) := by
  let P := 3 * m + 2
  have hS0 : (0 : Pos n) ∉ counterS hn m := by
    rintro (h1 | h2)
    · exact e0_ne_zero hn (by omega : m + 1 ≠ 0) h1.symm
    · exact e0_ne_zero hn (by omega : 2 * m + 1 ≠ 0) h2.symm
  refine ⟨hS0, ((pPositions_eq_iff hS0 (counterW hn m)).2 ?_).symm⟩
  ext x
  simp only [Set.mem_compl_iff, setAdd, Set.mem_ofPred_eq, counterS, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hx
    change ¬ (x ⟨0, hn⟩ % P ≤ m) at hx
    have hrlt : x ⟨0, hn⟩ % P < P := Nat.mod_lt _ (by omega)
    have hge_m1 : m + 1 ≤ x ⟨0, hn⟩ % P := by omega
    have hx0_ge : m + 1 ≤ x ⟨0, hn⟩ := le_trans hge_m1 (Nat.mod_le _ _)
    by_cases hmid : x ⟨0, hn⟩ % P ≤ 2 * m + 1
    · let w : Pos n := fun i => if i.val = 0 then x i - (m + 1) else x i
      have hwW : w ∈ counterW hn m := by
        change (x ⟨0, hn⟩ - (m + 1)) % P ≤ m
        have hdm := Nat.div_add_mod (x ⟨0, hn⟩) P
        have hsub : x ⟨0, hn⟩ - (m + 1) = P * (x ⟨0, hn⟩ / P) + (x ⟨0, hn⟩ % P - (m + 1)) := by
          omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨w, hwW, e0 hn (m + 1), Or.inl rfl, ?_⟩
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0
        simp only [Pi.add_apply, w, e0, ↓reduceIte]
        omega
      · simp [w, e0, hi]
    · have hge_2m2 : 2 * m + 2 ≤ x ⟨0, hn⟩ % P := by omega
      have hx0_ge2 : 2 * m + 1 ≤ x ⟨0, hn⟩ := le_trans (by omega) (Nat.mod_le (x ⟨0, hn⟩) P)
      let w : Pos n := fun i => if i.val = 0 then x i - (2 * m + 1) else x i
      have hwW : w ∈ counterW hn m := by
        change (x ⟨0, hn⟩ - (2 * m + 1)) % P ≤ m
        have hdm := Nat.div_add_mod (x ⟨0, hn⟩) P
        have hsub : x ⟨0, hn⟩ - (2 * m + 1) =
            P * (x ⟨0, hn⟩ / P) + (x ⟨0, hn⟩ % P - (2 * m + 1)) := by omega
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨w, hwW, e0 hn (2 * m + 1), Or.inr rfl, ?_⟩
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0
        simp only [Pi.add_apply, w, e0, ↓reduceIte]
        omega
      · simp [w, e0, hi]
  · rintro ⟨w, hwW, s, rfl | rfl, rfl⟩
    · change ¬ ((w ⟨0, hn⟩ + (m + 1)) % P ≤ m)
      change w ⟨0, hn⟩ % P ≤ m at hwW
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : m + 1 < P), Nat.mod_eq_of_lt (by omega)]
      omega
    · change ¬ ((w ⟨0, hn⟩ + (2 * m + 1)) % P ≤ m)
      change w ⟨0, hn⟩ % P ≤ m at hwW
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * m + 1 < P), Nat.mod_eq_of_lt (by omega)]
      omega

/-- For every dimension $n \ge 1$ and every $m \ge 1$, $S_{n,m} = \{(m+1)e_0, (2m+1)e_0\}$
is the unique minimum element of $\mathscr{S}(W_{n,m})$. -/
theorem counterexample_isMin {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    IsMinInSubFamily (counterS hn m) (counterW hn m) := by
  have hmem := counterS_mem_subFamily hn m
  rw [isMinInSubFamily_iff_subset_essentialMoves hmem]
  rintro s (rfl | rfl)
  · rw [mem_essentialMoves_iff]
    refine ⟨?_, 0, zero_mem_counterW hn m, ?_⟩
    · rw [mem_maxSubSet_counterW]
      rw [e0_apply_zero, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro w' _ s' hs'M hws
      rw [zero_add] at hws
      rw [mem_maxSubSet_counterW] at hs'M
      have h0 : w' ⟨0, hn⟩ + s' ⟨0, hn⟩ = m + 1 := congrFun hws ⟨0, hn⟩
      have hs'_ge : m + 1 ≤ s' ⟨0, hn⟩ := le_trans hs'M.1 (Nat.mod_le _ _)
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0
        simp only [Pi.zero_apply]
        omega
      · have hi_eq : w' i + s' i = 0 := by
          have h := congrFun hws i
          simpa [e0, hi] using h
        simp only [Pi.zero_apply]
        omega
  · rw [mem_essentialMoves_iff]
    refine ⟨?_, e0 hn m, e0_mem_counterW_of_le hn (le_refl m), ?_⟩
    · rw [mem_maxSubSet_counterW]
      rw [e0_apply_zero, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro w' hw' s' hs'M hws
      rw [e0_add] at hws
      rw [mem_maxSubSet_counterW] at hs'M
      have h0 : w' ⟨0, hn⟩ + s' ⟨0, hn⟩ = m + (2 * m + 1) := congrFun hws ⟨0, hn⟩
      have hw'_lt : w' ⟨0, hn⟩ < 3 * m + 2 := by omega
      have hs'_lt : s' ⟨0, hn⟩ < 3 * m + 2 := by omega
      change w' ⟨0, hn⟩ % (3 * m + 2) ≤ m at hw'
      rw [Nat.mod_eq_of_lt hw'_lt] at hw'
      rw [Nat.mod_eq_of_lt hs'_lt] at hs'M
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0
        simp only [e0_apply_zero]
        omega
      · have hi_eq : w' i + s' i = 0 := by
          have h := congrFun hws i
          simpa [e0, hi] using h
        simp only [e0_apply_of_ne_zero hn m hi]
        omega

/-- Exact description of $(S_{n,m} - M_{n,m}) \cap W_{n,m} = \{k e_0 \mid 0 \le k \le m\}$. -/
theorem counterexample_inter_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    setSub (counterS hn m) (maxSubSet (counterW hn m)) ∩ counterW hn m =
      (fun k => e0 hn k) '' Set.Icc 0 m := by
  ext x
  constructor
  · rintro ⟨⟨s, hs, t, _, hxt⟩, hxW⟩
    have hs_other : ∀ i : Fin n, i.val ≠ 0 → s i = 0 := by
      rcases hs with rfl | rfl <;> intro i hi <;> exact e0_apply_of_ne_zero hn _ hi
    have hs0_le : s ⟨0, hn⟩ ≤ 2 * m + 1 := by
      rcases hs with rfl | rfl <;> simp only [e0_apply_zero] <;> omega
    have hx_eq : x = e0 hn (x ⟨0, hn⟩) := by
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0
        rfl
      · have hti : x i + t i = 0 := by
          have h := congrFun hxt i
          simpa [hs_other i hi] using h
        simp only [e0_apply_of_ne_zero hn _ hi]
        omega
    have hx0_lt : x ⟨0, hn⟩ < 3 * m + 2 := by
      have h0 : x ⟨0, hn⟩ + t ⟨0, hn⟩ = s ⟨0, hn⟩ := congrFun hxt ⟨0, hn⟩
      omega
    change x ⟨0, hn⟩ % (3 * m + 2) ≤ m at hxW
    rw [Nat.mod_eq_of_lt hx0_lt] at hxW
    exact ⟨x ⟨0, hn⟩, ⟨Nat.zero_le _, hxW⟩, hx_eq.symm⟩
  · rintro ⟨k, ⟨_, hkm⟩, rfl⟩
    refine ⟨⟨e0 hn (2 * m + 1), Or.inr rfl, e0 hn (2 * m + 1 - k), ?_, ?_⟩,
      e0_mem_counterW_of_le hn hkm⟩
    · rw [mem_maxSubSet_counterW, e0_apply_zero, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [e0_add]
      congr 1
      omega

/-- Exact cardinality $|(S_{n,m} - M_{n,m}) \cap W_{n,m}| = m + 1$. -/
theorem counterexample_inter_ncard {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (setSub (counterS hn m) (maxSubSet (counterW hn m)) ∩ counterW hn m).ncard = m + 1 := by
  rw [counterexample_inter_eq]
  have hset : ((fun k => e0 hn k) '' Set.Icc 0 m) =
      (((Finset.Icc 0 m).image (e0 hn) : Finset (Pos n)) : Set (Pos n)) := by
    ext x
    simp
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (e0_injective hn), Nat.card_Icc]
  omega

/-- For every $n \ge 1$ and $m \ge 1$, $(S_{n,m} - M_{n,m}) \cap W_{n,m} \ne \{\vec{0}\}$,
directly contradicting Conjecture 4.2 of Maki. -/
theorem counterexample_inter_ne_zero {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    setSub (counterS hn m) (maxSubSet (counterW hn m)) ∩ counterW hn m ≠ {0} := by
  intro hEq
  have h1 : e0 hn 1 ∈ setSub (counterS hn m) (maxSubSet (counterW hn m)) ∩ counterW hn m := by
    rw [counterexample_inter_eq]
    exact ⟨1, ⟨Nat.zero_le 1, hm⟩, rfl⟩
  rw [hEq, Set.mem_singleton_iff] at h1
  exact e0_ne_zero hn (by decide) h1

/-- Key structural lemma for the dual of $T = W_{n,m} \setminus \{\vec{0}\}$:
$(2m + 2) e_0 \in T^* = \mathcal{P}(T) \setminus \{\vec{0}\}$. -/
lemma counterexample_2m2_mem_dual {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    e0 hn (2 * m + 2) ∈ dual (counterW hn m \ {0}) := by
  let T : Set (Pos n) := counterW hn m \ {0}
  have hstepA : ∀ k : ℕ, 1 ≤ k → k ≤ m → e0 hn k ∉ pPositions T := by
    intro k hk1 hkm hP
    have hkT : e0 hn k ∈ T := ⟨e0_mem_counterW_of_le hn hkm, e0_ne_zero hn (by omega)⟩
    have hmov : Move T 0 (e0 hn k) := ⟨e0 hn k, hkT, e0_ne_zero hn (by omega), zero_add _⟩
    exact (mem_pPositions_iff.1 hP 0 hmov) (zero_mem_pPositions T)
  have hstepB : e0 hn (m + 1) ∈ pPositions T := by
    rw [mem_pPositions_iff]
    rintro y ⟨t, htT, ht0, hyt⟩
    have hy_other : ∀ i : Fin n, i.val ≠ 0 → y i = 0 := by
      intro i hi
      have h := congrFun hyt i
      simp only [Pi.add_apply, e0_apply_of_ne_zero hn _ hi] at h
      omega
    have ht_other : ∀ i : Fin n, i.val ≠ 0 → t i = 0 := by
      intro i hi
      have h := congrFun hyt i
      simp only [Pi.add_apply, e0_apply_of_ne_zero hn _ hi] at h
      omega
    have ht0_pos : 1 ≤ t ⟨0, hn⟩ := by
      by_contra h0
      apply ht0
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0
        simp only [Pi.zero_apply]
        omega
      · exact ht_other i hi
    have h0 : y ⟨0, hn⟩ + t ⟨0, hn⟩ = m + 1 := congrFun hyt ⟨0, hn⟩
    have ht0_le : t ⟨0, hn⟩ ≤ m := by
      have htW : t ⟨0, hn⟩ % (3 * m + 2) ≤ m := htT.1
      rwa [Nat.mod_eq_of_lt (by omega)] at htW
    have hy_eq : y = e0 hn (y ⟨0, hn⟩) := by
      funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        subst hi0; rfl
      · simp only [e0_apply_of_ne_zero hn _ hi]
        exact hy_other i hi
    rw [hy_eq]
    exact hstepA (y ⟨0, hn⟩) (by omega) (by omega)
  have hstepC : ∀ k : ℕ, m + 2 ≤ k → k ≤ 2 * m + 1 → e0 hn k ∉ pPositions T := by
    intro k hk1 hk2 hP
    let t := e0 hn (k - (m + 1))
    have htT : t ∈ T := ⟨e0_mem_counterW_of_le hn (by omega), e0_ne_zero hn (by omega)⟩
    have hmov : Move T (e0 hn (m + 1)) (e0 hn k) := by
      refine ⟨t, htT, e0_ne_zero hn (by omega), ?_⟩
      dsimp only [t]
      rw [e0_add]
      congr 1
      omega
    exact (mem_pPositions_iff.1 hP _ hmov) hstepB
  refine ⟨?_, e0_ne_zero hn (by omega)⟩
  rw [mem_pPositions_iff]
  rintro y ⟨t, htT, ht0, hyt⟩
  have hy_other : ∀ i : Fin n, i.val ≠ 0 → y i = 0 := by
    intro i hi
    have h := congrFun hyt i
    simp only [Pi.add_apply, e0_apply_of_ne_zero hn _ hi] at h
    omega
  have ht_other : ∀ i : Fin n, i.val ≠ 0 → t i = 0 := by
    intro i hi
    have h := congrFun hyt i
    simp only [Pi.add_apply, e0_apply_of_ne_zero hn _ hi] at h
    omega
  have ht0_pos : 1 ≤ t ⟨0, hn⟩ := by
    by_contra h0
    apply ht0
    funext i
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
      subst hi0
      simp only [Pi.zero_apply]
      omega
    · exact ht_other i hi
  have h0 : y ⟨0, hn⟩ + t ⟨0, hn⟩ = 2 * m + 2 := congrFun hyt ⟨0, hn⟩
  have ht0_le : t ⟨0, hn⟩ ≤ m := by
    have htW : t ⟨0, hn⟩ % (3 * m + 2) ≤ m := htT.1
    rwa [Nat.mod_eq_of_lt (by omega)] at htW
  have hy_eq : y = e0 hn (y ⟨0, hn⟩) := by
    funext i
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
      subst hi0; rfl
    · simp only [e0_apply_of_ne_zero hn _ hi]
      exact hy_other i hi
  rw [hy_eq]
  exact hstepC (y ⟨0, hn⟩) (by omega) (by omega)

/-- For every $n \ge 1$ and $m \ge 1$, $W_{n,m} \setminus \{\vec{0}\}$ is **not** reflexive,
refuting the conclusion of Maki's conditional Theorem 4.3. -/
theorem counterexample_not_reflexive {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsReflexive (counterW hn m \ {0}) := by
  intro hRef
  let T : Set (Pos n) := counterW hn m \ {0}
  have hdiff : e0 hn (2 * m + 2) ∈ setSub T T \ {0} := by
    refine ⟨⟨e0 hn (3 * m + 2), ?_, e0 hn m, ?_, ?_⟩, e0_ne_zero hn (by omega)⟩
    · refine ⟨?_, e0_ne_zero hn (by omega)⟩
      change (3 * m + 2) % (3 * m + 2) ≤ m
      rw [Nat.mod_self]
      exact Nat.zero_le m
    · exact ⟨e0_mem_counterW_of_le hn (le_refl m), e0_ne_zero hn (by omega)⟩
    · rw [e0_add]
      congr 1
      omega
  have hN : e0 hn (2 * m + 2) ∈ nPositions T :=
    isReflexive_imp_diff_subset_nPositions hRef hdiff
  exact hN (counterexample_2m2_mem_dual hn hm).1

/-- For every $n \ge 1$ and $m \ge 1$, $(W_{n,m} \setminus \{\vec{0}\})^* \notin \mathscr{S}(W_{n,m})$,
refuting the conclusion of Maki's conditional Corollary 4.5. -/
theorem counterexample_dual_not_mem_subFamily {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    dual (counterW hn m \ {0}) ∉ subFamily (counterW hn m) := by
  intro hmem
  have hsub := subset_maxSubSet_of_mem_subFamily hmem
  have hM := hsub (counterexample_2m2_mem_dual hn hm)
  rw [mem_maxSubSet_counterW, e0_apply_zero, Nat.mod_eq_of_lt (by omega)] at hM
  omega

/-- For every $n \ge 1$ and $m \ge 1$, $((W_{n,m} \setminus \{\vec{0}\})^* - M_{n,m}) \cap W_{n,m}
\ne \{\vec{0}\}$, refuting condition (II) of Maki's conditional Corollary 4.6 even though
$\mathscr{S}(W_{n,m})$ has a minimum element. -/
theorem counterexample_cor_4_6_condition_false {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    setSub (dual (counterW hn m \ {0})) (maxSubSet (counterW hn m)) ∩ counterW hn m ≠ {0} := by
  intro hEq
  have h1 : e0 hn 1 ∈
      setSub (dual (counterW hn m \ {0})) (maxSubSet (counterW hn m)) ∩ counterW hn m := by
    refine ⟨⟨e0 hn (2 * m + 2), counterexample_2m2_mem_dual hn hm, e0 hn (2 * m + 1), ?_, ?_⟩,
      e0_mem_counterW_of_le hn hm⟩
    · rw [mem_maxSubSet_counterW, e0_apply_zero, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [e0_add]
      congr 1
      omega
  rw [hEq, Set.mem_singleton_iff] at h1
  exact e0_ne_zero hn (by decide) h1

/-! ### Part 4: Flagship disproof theorems -/

/-- **Maki's own Section 4 Example ($n = 1$, $W = 5\mathbb{N}_0 + \{0, 1\}$):**
Contrary to the claim in Maki's Example following Theorem 4.3 (which relied on Conjecture 4.2),
$\mathscr{S}(5\mathbb{N}_0 + \{0, 1\})$ *does* have a minimum element, namely $S = \{2, 3\}$,
while $(S - M) \cap W = \{0, 1\} \ne \{0\}$ and $W \setminus \{0\}$ is not reflexive. -/
theorem maki_example_has_min_element :
    IsMinInSubFamily (counterS (le_refl 1) 1) (counterW (le_refl 1) 1) ∧
      setSub (counterS (le_refl 1) 1) (maxSubSet (counterW (le_refl 1) 1)) ∩
        counterW (le_refl 1) 1 ≠ {0} ∧
      ¬ IsReflexive (counterW (le_refl 1) 1 \ {0}) :=
  ⟨counterexample_isMin (le_refl 1) 1,
   counterexample_inter_ne_zero (le_refl 1) (le_refl 1),
   counterexample_not_reflexive (le_refl 1) (le_refl 1)⟩

/-- **Main Theorem 1 (Disproof of Conjecture 4.2 of Maki, arXiv:2612.03786v1):**
In every dimension $n \ge 1$, it is false that every minimum element $S$ of $\mathscr{S}(W)$
satisfies $(S - M) \cap W = \{\vec{0}\}$. -/
theorem not_conjecture_4_2 (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ (W S : Set (Pos n)), IsMinInSubFamily S W →
      setSub S (maxSubSet W) ∩ W = {0}) := by
  intro hconj
  exact counterexample_inter_ne_zero hn (le_refl 1)
    (hconj (counterW hn 1) (counterS hn 1) (counterexample_isMin hn 1))

/-- **Main Theorem 2 (Unbounded Failure of Conjecture 4.2):**
In every dimension $n \ge 1$ and for every $K \in \mathbb{N}$, there exist $W \subseteq \mathcal{X}$
and a finite two-element minimum subtraction set $S$ of $\mathscr{S}(W)$ such that
$W \setminus \{\vec{0}\}$ is not reflexive and $|(S - M) \cap W| \ge K$. -/
theorem conjecture_4_2_unbounded_failure (n : ℕ) (hn : 1 ≤ n) (K : ℕ) :
    ∃ (W S : Set (Pos n)),
      IsMinInSubFamily S W ∧
      S.ncard = 2 ∧
      ¬ IsReflexive (W \ {0}) ∧
      K ≤ (setSub S (maxSubSet W) ∩ W).ncard := by
  let m := max 1 K
  have hm : 1 ≤ m := le_max_left 1 K
  refine ⟨counterW hn m, counterS hn m, counterexample_isMin hn m, ?_,
    counterexample_not_reflexive hn hm, ?_⟩
  · have hne : e0 hn (m + 1) ≠ e0 hn (2 * m + 1) := fun h => by
      have := e0_injective hn h
      omega
    change ({e0 hn (m + 1), e0 hn (2 * m + 1)} : Set (Pos n)).ncard = 2
    rw [Set.ncard_pair hne]
  · rw [counterexample_inter_ncard hn m]
    have hK : K ≤ m := le_max_right 1 K
    omega

/-- **Main Theorem 3 (Unconditional Disproof of the Conclusion of Theorem 4.3 of Maki):**
In every dimension $n \ge 1$, the existence of a minimum element in $\mathscr{S}(W)$ does *not*
imply that $W \setminus \{\vec{0}\}$ is reflexive. -/
theorem not_theorem_4_3_conclusion (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ (W : Set (Pos n)), (∃ S, IsMinInSubFamily S W) → IsReflexive (W \ {0})) := by
  intro hthm
  exact counterexample_not_reflexive hn (le_refl 1)
    (hthm (counterW hn 1) ⟨counterS hn 1, counterexample_isMin hn 1⟩)

/-- **Main Theorem 4 (Unconditional Disproof of the Conclusion of Corollary 4.5 of Maki):**
In every dimension $n \ge 1$, when $\mathscr{S}(W)$ has a minimum element,
$(W \setminus \{\vec{0}\})^*$ need *not* be minimum in $\mathscr{S}(W)$ (indeed it need not even
belong to $\mathscr{S}(W)$). -/
theorem not_corollary_4_5_conclusion (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ (W : Set (Pos n)), (∃ S, IsMinInSubFamily S W) →
      IsMinInSubFamily (dual (W \ {0})) W) := by
  intro hcor
  have h := hcor (counterW hn 1) ⟨counterS hn 1, counterexample_isMin hn 1⟩
  exact counterexample_dual_not_mem_subFamily hn (le_refl 1) h.1

/-- **Main Theorem 5 (Unconditional Disproof of the Conclusion of Corollary 4.6 of Maki):**
In every dimension $n \ge 1$, the existence of a minimum element in $\mathscr{S}(W)$ is *not*
equivalent to $((W \setminus \{\vec{0}\})^* - (W - W)^c) \cap W = \{\vec{0}\}$. -/
theorem not_corollary_4_6_conclusion (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ (W : Set (Pos n)), (∃ S, IsMinInSubFamily S W) ↔
      setSub (dual (W \ {0})) (maxSubSet W) ∩ W = {0}) := by
  intro hcor
  have h := (hcor (counterW hn 1)).1 ⟨counterS hn 1, counterexample_isMin hn 1⟩
  exact counterexample_cor_4_6_condition_false hn (le_refl 1) h

end SubtractionGameExtremal
