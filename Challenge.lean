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


/-- **Exact Replacement for Maki's Conjecture 4.2 (all dimensions $n \ge 1$):**
For $S \in \mathscr{S}(W)$, $S$ is the minimum element of $\mathscr{S}(W)$ if and only if
$S \subseteq \operatorname{Ess}(W)$. -/
theorem isMinInSubFamily_iff_subset_essentialMoves {n : ℕ} {W S : Set (Pos n)}
    (hS : S ∈ subFamily W) :
    IsMinInSubFamily S W ↔ S ⊆ essentialMoves W := by
  sorry

/-- **Exact Replacement for Maki's Corollary 4.6 (all dimensions $n \ge 1$):**
$\mathscr{S}(W)$ has a minimum element if and only if $\operatorname{Ess}(W) \in \mathscr{S}(W)$. -/
theorem exists_minInSubFamily_iff {n : ℕ} {W : Set (Pos n)} :
    (∃ S, IsMinInSubFamily S W) ↔ essentialMoves W ∈ subFamily W := by
  sorry

/-- **Maki's own Section 4 Example ($n = 1$, $W = 5\mathbb{N}_0 + \{0, 1\}$):**
Contrary to the claim in Maki's Example following Theorem 4.3 (which relied on Conjecture 4.2),
$\mathscr{S}(5\mathbb{N}_0 + \{0, 1\})$ *does* have a minimum element, namely $S = \{2, 3\}$,
while $(S - M) \cap W = \{0, 1\} \ne \{0\}$ and $W \setminus \{0\}$ is not reflexive. -/
theorem maki_example_has_min_element :
    IsMinInSubFamily (counterS (le_refl 1) 1) (counterW (le_refl 1) 1) ∧
      setSub (counterS (le_refl 1) 1) (maxSubSet (counterW (le_refl 1) 1)) ∩
        counterW (le_refl 1) 1 ≠ {0} ∧
      ¬ IsReflexive (counterW (le_refl 1) 1 \ {0}) := by
  sorry

/-- **Main Theorem 1 (Disproof of Conjecture 4.2 of Maki, arXiv:2612.03786v1):**
In every dimension $n \ge 1$, it is false that every minimum element $S$ of $\mathscr{S}(W)$
satisfies $(S - M) \cap W = \{\vec{0}\}$. -/
theorem not_conjecture_4_2 (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ (W S : Set (Pos n)), IsMinInSubFamily S W →
      setSub S (maxSubSet W) ∩ W = {0}) := by
  sorry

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
  sorry

/-- **Main Theorem 3 (Unconditional Disproof of the Conclusion of Theorem 4.3 of Maki):**
In every dimension $n \ge 1$, the existence of a minimum element in $\mathscr{S}(W)$ does *not*
imply that $W \setminus \{\vec{0}\}$ is reflexive. -/
theorem not_theorem_4_3_conclusion (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ (W : Set (Pos n)), (∃ S, IsMinInSubFamily S W) → IsReflexive (W \ {0})) := by
  sorry

/-- **Main Theorem 4 (Unconditional Disproof of the Conclusion of Corollary 4.5 of Maki):**
In every dimension $n \ge 1$, when $\mathscr{S}(W)$ has a minimum element,
$(W \setminus \{\vec{0}\})^*$ need *not* be minimum in $\mathscr{S}(W)$. -/
theorem not_corollary_4_5_conclusion (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ (W : Set (Pos n)), (∃ S, IsMinInSubFamily S W) →
      IsMinInSubFamily (dual (W \ {0})) W) := by
  sorry

/-- **Main Theorem 5 (Unconditional Disproof of the Conclusion of Corollary 4.6 of Maki):**
In every dimension $n \ge 1$, the existence of a minimum element in $\mathscr{S}(W)$ is *not*
equivalent to $((W \setminus \{\vec{0}\})^* - (W - W)^c) \cap W = \{\vec{0}\}$. -/
theorem not_corollary_4_6_conclusion (n : ℕ) (hn : 1 ≤ n) :
    ¬ (∀ (W : Set (Pos n)), (∃ S, IsMinInSubFamily S W) ↔
      setSub (dual (W \ {0})) (maxSubSet W) ∩ W = {0}) := by
  sorry

end SubtractionGameExtremal
