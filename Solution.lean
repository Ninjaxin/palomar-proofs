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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Solution to Problem 9.2 of Chardine (arXiv:2612.03291v1)

Complete elementary proof that $3 W \le 5 D$, i.e. $W \le \frac{5}{3} D$, for every
integer walk $u : \mathbb{N} \to \mathbb{Z}$ and every $N \in \mathbb{N}$, solving
**Problem 9.2** of Clément Chardine, *Recamán's sequence at high altitude*
([arXiv:2612.03291v1](https://arxiv.org/abs/2612.03291v1), 02 Dec 2026).

## Problem statement (verbatim from Section 3, Section 7, and Problem 9.2)

A *walk* is a function $u : \mathbb{Z}_{\ge 0} \to \mathbb{Z}$ with $u_{t+1} = u_t \pm 1$.
Time $s < t$ *witnesses* step $t$ (Definition 3.1) if
$$u_t = u_s + 1 \qquad \text{and} \qquad \sum_{s \le i < t} (u_i - u_s) = -1.$$
Among the first $N$ steps ($0 \le t < N$), let $W$ be the number of up-steps
($u_{t+1} = u_t + 1$) that have a witness $s < t$, and let $D$ be the number of
down-steps ($u_{t+1} = u_t - 1$).

- Proposition 7.2 of Chardine proves $W \le 2 D$.
- **Problem 9.2 (open):** Prove that $W \le c D$ for some $c < 2$.

We prove $W \le \frac{5}{3} D$ (strictly improving $c = 2$ to $c = 5/3$). By Theorem 7.1
(the dial) of Chardine, $c = 5/3$ improves the dial reach-rate bound from $\rho \le 1/3$
to $\rho \le 1/4$ and the dial Recamán growth bound from $\limsup a(N)/N^2 \le 1/6$ to
$\limsup a(N)/N^2 \le 1/8$.

## Main results

- `Chardine261203291.three_mul_W_le_five_mul_D`: `3 * W u N ≤ 5 * D u N`
- `Chardine261203291.W_le_five_thirds_D`: `(W u N : ℚ) ≤ (5 / 3 : ℚ) * (D u N : ℚ)`
- `Chardine261203291.chardine_problem_9_2`: `∃ c : ℚ, c < 2 ∧ ∀ u, IsWalk u → ∀ N, (W u N : ℚ) ≤ c * (D u N : ℚ)`
- `Chardine261203291.chardine_problem_9_2_real`: real-valued version of Problem 9.2
- `Chardine261203291.height_le_of_three_mul_W_le_five_mul_D`: `4 * (u N - u 0) ≤ (N : ℤ) + 3 * (unwitnessedUp u N : ℤ)`
-/

@[expose] public section

namespace Chardine261203291

/-- A walk is a function `u : ℕ → ℤ` with unit steps `u (t + 1) = u t ± 1`. -/
def IsWalk (u : ℕ → ℤ) : Prop :=
  ∀ t, u (t + 1) = u t + 1 ∨ u (t + 1) = u t - 1

/-- Definition 3.1 of Chardine (`arXiv:2612.03291v1`): time `s < t` witnesses step `t`
if `u t = u s + 1` and `∑_{s ≤ i < t} (u i - u s) = -1`. -/
def Wit (u : ℕ → ℤ) (s t : ℕ) : Prop :=
  s < t ∧ u t = u s + 1 ∧ ∑ i ∈ Finset.Ico s t, (u i - u s) = -1

/-- Step `t` has a witness `s < t`. -/
def HasWit (u : ℕ → ℤ) (t : ℕ) : Prop :=
  ∃ s < t, u t = u s + 1 ∧ ∑ i ∈ Finset.Ico s t, (u i - u s) = -1

instance instDecidableHasWit (u : ℕ → ℤ) (t : ℕ) : Decidable (HasWit u t) := by
  unfold HasWit
  infer_instance

/-- The set of witnessed up-steps among the first `N` steps (`0 ≤ t < N`). -/
def WSet (u : ℕ → ℤ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun t => u (t + 1) = u t + 1 ∧ HasWit u t)

/-- `W`: the number of witnessed up-steps among the first `N` steps. -/
def W (u : ℕ → ℤ) (N : ℕ) : ℕ :=
  (WSet u N).card

/-- The set of down-steps among the first `N` steps (`0 ≤ t < N`). -/
def DSetAll (u : ℕ → ℤ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun t => u (t + 1) = u t - 1)

/-- `D`: the number of down-steps among the first `N` steps. -/
def D (u : ℕ → ℤ) (N : ℕ) : ℕ :=
  (DSetAll u N).card

/-- Chardine's dial predicate `Dial c` (Section 7 and `Recaman/Dial.lean`):
`W ≤ c * D` holds for every walk `u` and every `N`. -/
def Dial (c : ℝ) : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ N : ℕ, (W u N : ℝ) ≤ c * (D u N : ℝ)

/-- The number of unwitnessed up-steps among the first `N` steps. -/
def unwitnessedUp (u : ℕ → ℤ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun t => u (t + 1) = u t + 1 ∧ ¬ HasWit u t)).card

theorem hasWit_iff (u : ℕ → ℤ) (t : ℕ) : HasWit u t ↔ ∃ s, Wit u s t := by
  simp [HasWit, Wit]

/-! ### Height-indexed decomposition and local definitions -/

private def DSet (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Finset ℕ :=
  (Finset.range N).filter (fun t => u t = r ∧ u (t + 1) = r - 1)

private def RSet (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Finset ℕ :=
  (Finset.range N).filter (fun t =>
    u t = r - 1 ∧ u (t + 1) = r ∧ HasWit u t ∧ ∃ d < t, u d = r ∧ u (d + 1) = r - 1)

private def FSet (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Finset ℕ :=
  (Finset.range N).filter (fun t =>
    u t = r + 1 ∧ u (t + 1) = r + 2 ∧ HasWit u t ∧ ¬ ∃ d < t, u d = r + 2 ∧ u (d + 1) = r + 1)

private def DAt (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : ℕ :=
  (DSet u N r).card

private def RAt (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : ℕ :=
  (RSet u N r).card

private def FAt (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : ℕ :=
  (FSet u N r).card

private def IsBad (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Prop :=
  DAt u N r = 1 ∧ RAt u N r = 1 ∧ FAt u N r = 1

private instance instDecidableIsBad (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Decidable (IsBad u N r) := by
  unfold IsBad
  infer_instance

private def IsTypeA (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Prop :=
  IsBad u N r ∧ ∃ d ∈ DSet u N r, ∃ a ∈ RSet u N r, d + 1 < a

private instance instDecidableIsTypeA (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Decidable (IsTypeA u N r) := by
  unfold IsTypeA
  infer_instance

private def IsTypeB (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Prop :=
  IsBad u N r ∧ ∃ d ∈ DSet u N r, ∃ a ∈ RSet u N r, a = d + 1

private instance instDecidableIsTypeB (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Decidable (IsTypeB u N r) := by
  unfold IsTypeB
  infer_instance

private def H (u : ℕ → ℤ) (N : ℕ) : Finset ℤ :=
  Finset.Icc (u 0 - (N : ℤ) - 3) (u 0 + (N : ℤ) + 3)

private def outg (u : ℕ → ℤ) (N : ℕ) (h : ℤ) : ℤ :=
  if IsBad u N h then 1 else 0

private def inc (u : ℕ → ℤ) (N : ℕ) (h : ℤ) : ℤ :=
  (if IsTypeA u N (h - 1) then 1 else 0) +
  (if IsTypeB u N (h + 1) ∧ IsBad u N (h - 1) then 1 else 0) +
  (if IsTypeB u N (h + 2) ∧ ¬ IsBad u N h then 1 else 0)

/-! ### Elementary walk lemmas -/

private lemma walk_bound {u : ℕ → ℤ} (hu : IsWalk u) :
    ∀ n : ℕ, u 0 - (n : ℤ) ≤ u n ∧ u n ≤ u 0 + (n : ℤ)
  | 0 => by simp
  | n + 1 => by
      have ih := walk_bound hu n
      rcases hu n with h | h <;> push_cast <;> omega

private lemma walk_parity {u : ℕ → ℤ} (hu : IsWalk u) (m : ℕ) :
    ∀ k : ℕ, (u (m + k) - u m) % 2 = (k : ℤ) % 2
  | 0 => by simp
  | k + 1 => by
      have ih := walk_parity hu m k
      have hk := hu (m + k)
      have hstep : m + (k + 1) = (m + k) + 1 := by omega
      rw [hstep]
      rcases hk with h | h <;> push_cast <;> omega

private lemma walk_even_of_eq {u : ℕ → ℤ} (hu : IsWalk u) {m n : ℕ}
    (hmn : m ≤ n) (heq : u m = u n) : (n - m) % 2 = 0 := by
  have hp := walk_parity hu m (n - m)
  rw [Nat.add_sub_of_le hmn, heq, sub_self] at hp
  omega

/-- Discrete intermediate value theorem for down-steps of a walk. -/
private lemma walk_exists_down_between {u : ℕ → ℤ} (hu : IsWalk u) :
    ∀ {i j : ℕ} {r : ℤ}, i ≤ j → r ≤ u i → u j ≤ r - 1 →
      ∃ d, i ≤ d ∧ d < j ∧ u d = r ∧ u (d + 1) = r - 1 := by
  intro i j r hij hi hj
  induction j with
  | zero =>
      have : i = 0 := by omega
      subst this
      omega
  | succ j ih =>
      by_cases hij' : i = j + 1
      · subst hij'
        omega
      · have hle : i ≤ j := by omega
        by_cases hju : u j ≤ r - 1
        · rcases ih hle hju with ⟨d, hd1, hd2, hd3, hd4⟩
          exact ⟨d, hd1, by omega, hd3, hd4⟩
        · have hstep := hu j
          refine ⟨j, hle, by omega, ?_, ?_⟩ <;> rcases hstep with h | h <;> omega

/-! ### Global partitions by height -/

private lemma sum_DAt_eq_D {u : ℕ → ℤ} (hu : IsWalk u) (N : ℕ) :
    ∑ r ∈ H u N, DAt u N r = D u N := by
  have hdisj : Set.PairwiseDisjoint (H u N : Set ℤ) (DSet u N) := by
    intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [DSet, Finset.mem_filter] at ht₁ ht₂
    exact hne (ht₁.2.1.symm.trans ht₂.2.1)
  have hunion : (H u N).biUnion (DSet u N) = DSetAll u N := by
    ext t
    simp only [Finset.mem_biUnion, DSet, DSetAll, Finset.mem_filter, Finset.mem_range, H,
      Finset.mem_Icc]
    constructor
    · rintro ⟨r, _, htN, hr1, hr2⟩
      exact ⟨htN, by omega⟩
    · rintro ⟨htN, hdown⟩
      have hb := walk_bound hu t
      refine ⟨u t, ⟨by omega, by omega⟩, htN, rfl, hdown⟩
  unfold DAt D
  rw [← Finset.card_biUnion hdisj, hunion]

private lemma sum_RAt_add_FAt_eq_W {u : ℕ → ℤ} (hu : IsWalk u) (N : ℕ) :
    ∑ r ∈ H u N, (RAt u N r + FAt u N r) = W u N := by
  let WRet := (WSet u N).filter (fun t => ∃ d < t, u d = u t + 1 ∧ u (d + 1) = u t)
  let WFirst := (WSet u N).filter (fun t => ¬ ∃ d < t, u d = u t + 1 ∧ u (d + 1) = u t)
  have hWsplit : W u N = WRet.card + WFirst.card := by
    unfold W
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext t
      simp only [WRet, WFirst, Finset.mem_union, Finset.mem_filter]
      by_cases h : ∃ d < t, u d = u t + 1 ∧ u (d + 1) = u t <;> simp [h]
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [WRet, WFirst, Finset.mem_filter] at ht1 ht2
      exact ht2.2 ht1.2
  have hRdisj : Set.PairwiseDisjoint (H u N : Set ℤ) (RSet u N) := by
    intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    simp only [RSet, Finset.mem_filter] at ht1 ht2
    exact hne (ht1.2.2.1.symm.trans ht2.2.2.1)
  have hRunion : (H u N).biUnion (RSet u N) = WRet := by
    ext t
    simp only [Finset.mem_biUnion, RSet, WRet, WSet, Finset.mem_filter, Finset.mem_range, H,
      Finset.mem_Icc]
    constructor
    · rintro ⟨r, _, htN, hr1, hr2, hwit, d, hdt, hd1, hd2⟩
      refine ⟨⟨htN, by omega, hwit⟩, d, hdt, by omega, by omega⟩
    · rintro ⟨⟨htN, hup, hwit⟩, d, hdt, hd1, hd2⟩
      have hb := walk_bound hu t
      refine ⟨u t + 1, ⟨by omega, by omega⟩, htN, by omega, hup, hwit, d, hdt, hd1, by omega⟩
  have hFdisj : Set.PairwiseDisjoint (H u N : Set ℤ) (FSet u N) := by
    intro r₁ _ r₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    simp only [FSet, Finset.mem_filter] at ht1 ht2
    omega
  have hFunion : (H u N).biUnion (FSet u N) = WFirst := by
    ext t
    simp only [Finset.mem_biUnion, FSet, WFirst, WSet, Finset.mem_filter, Finset.mem_range, H,
      Finset.mem_Icc]
    constructor
    · rintro ⟨r, _, htN, hr1, hr2, hwit, hno⟩
      refine ⟨⟨htN, by omega, hwit⟩, ?_⟩
      rintro ⟨d, hdt, hd1, hd2⟩
      exact hno ⟨d, hdt, by omega, by omega⟩
    · rintro ⟨⟨htN, hup, hwit⟩, hno⟩
      have hb := walk_bound hu t
      refine ⟨u t - 1, ⟨by omega, by omega⟩, htN, by omega, by omega, hwit, ?_⟩
      rintro ⟨d, hdt, hd1, hd2⟩
      exact hno ⟨d, hdt, by omega, by omega⟩
  rw [Finset.sum_add_distrib, hWsplit]
  unfold RAt FAt
  rw [← Finset.card_biUnion hRdisj, hRunion, ← Finset.card_biUnion hFdisj, hFunion]

/-! ### Local cardinality bounds -/

private lemma RAt_le_DAt {u : ℕ → ℤ} (hu : IsWalk u) (N : ℕ) (r : ℤ) :
    RAt u N r ≤ DAt u N r := by
  let f : ℕ → ℕ := fun t =>
    if h : ((DSet u N r).filter (· < t)).Nonempty then
      ((DSet u N r).filter (· < t)).max' h
    else 0
  have hne_of_mem : ∀ t ∈ RSet u N r, ((DSet u N r).filter (· < t)).Nonempty := by
    intro t ht
    simp only [RSet, Finset.mem_filter, Finset.mem_range] at ht
    rcases ht.2.2.2.2 with ⟨d, hdt, hd1, hd2⟩
    refine ⟨d, ?_⟩
    simp only [DSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨by omega, hd1, hd2⟩, hdt⟩
  have hf_mem : ∀ t ∈ RSet u N r, f t ∈ DSet u N r ∧ f t < t := by
    intro t ht
    have hne := hne_of_mem t ht
    have hmem : ((DSet u N r).filter (· < t)).max' hne ∈ (DSet u N r).filter (· < t) :=
      Finset.max'_mem _ hne
    simp only [f, hne, ↓reduceDIte]
    exact Finset.mem_filter.mp hmem
  have hf_ge : ∀ t ∈ RSet u N r, ∀ d ∈ DSet u N r, d < t → d ≤ f t := by
    intro t ht d hd hdt
    have hne := hne_of_mem t ht
    simp only [f, hne, ↓reduceDIte]
    exact Finset.le_max' _ d (Finset.mem_filter.mpr ⟨hd, hdt⟩)
  unfold RAt DAt
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    exact (hf_mem t ht).1
  · intro t₁ ht₁ t₂ ht₂ hfeq
    by_contra hne
    have hlt_case : ∀ a b, a ∈ RSet u N r → b ∈ RSet u N r → a < b → f a < f b := by
      intro a b ha hb hab
      have ha' := ha
      have hb' := hb
      simp only [RSet, Finset.mem_filter, Finset.mem_range] at ha' hb'
      have ha1 : a + 1 ≤ b := by omega
      rcases walk_exists_down_between hu ha1 (by omega : r ≤ u (a + 1)) (by omega : u b ≤ r - 1)
        with ⟨d, hd1, hd2, hd3, hd4⟩
      have hd_mem : d ∈ DSet u N r := by
        simp only [DSet, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hd3, hd4⟩
      have hfa_lt : f a < a := (hf_mem a ha).2
      have hd_le : d ≤ f b := hf_ge b hb d hd_mem hd2
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hlt_case t₁ t₂ ht₁ ht₂ hlt
      omega
    · have := hlt_case t₂ t₁ ht₂ ht₁ hgt
      omega

private lemma le_of_mem_FSet {u : ℕ → ℤ} (hu : IsWalk u) {N : ℕ} {r : ℤ} {t : ℕ}
    (ht : t ∈ FSet u N r) : ∀ i ≤ t, u i ≤ r + 1 := by
  simp only [FSet, Finset.mem_filter, Finset.mem_range] at ht
  intro i hi
  by_contra hgt
  have hge : r + 2 ≤ u i := by omega
  rcases walk_exists_down_between hu hi hge (by omega : u t ≤ (r + 2) - 1)
    with ⟨d, _, hdt, hd1, hd2⟩
  exact ht.2.2.2.2 ⟨d, hdt, hd1, by omega⟩

private lemma FAt_le_one {u : ℕ → ℤ} (hu : IsWalk u) (N : ℕ) (r : ℤ) :
    FAt u N r ≤ 1 := by
  unfold FAt
  rw [Finset.card_le_one]
  intro t₁ ht₁ t₂ ht₂
  by_contra hne
  have himp : ∀ a b, a ∈ FSet u N r → b ∈ FSet u N r → a < b → False := by
    intro a b ha hb hab
    have hle := le_of_mem_FSet hu hb (a + 1) (by omega)
    simp only [FSet, Finset.mem_filter] at ha
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact himp t₁ t₂ ht₁ ht₂ hlt
  · exact himp t₂ t₁ ht₂ ht₁ hgt

private lemma DAt_pos_of_mem_FSet {u : ℕ → ℤ} (hu : IsWalk u) {N : ℕ} {r : ℤ} {t : ℕ}
    (ht : t ∈ FSet u N r) : 1 ≤ DAt u N r := by
  simp only [FSet, Finset.mem_filter, Finset.mem_range] at ht
  rcases ht.2.2.2.1 with ⟨s, hst, hus, hsum⟩
  have hsr : u s = r := by omega
  have hex : ∃ j ∈ Finset.Ico s t, u j ≤ r - 1 := by
    by_contra hall
    push Not at hall
    have hnn : 0 ≤ ∑ i ∈ Finset.Ico s t, (u i - u s) := by
      apply Finset.sum_nonneg
      intro i hi
      have := hall i hi
      omega
    omega
  rcases hex with ⟨j, hj, huj⟩
  rw [Finset.mem_Ico] at hj
  rcases walk_exists_down_between hu hj.1 (by omega : r ≤ u s) huj with ⟨d, _, hdj, hd1, hd2⟩
  have hd_mem : d ∈ DSet u N r := by
    simp only [DSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hd1, hd2⟩
  exact Finset.one_le_card.mpr ⟨d, hd_mem⟩

private lemma DAt_eq_zero_imp {u : ℕ → ℤ} (hu : IsWalk u) {N : ℕ} {r : ℤ}
    (hD : DAt u N r = 0) : RAt u N r = 0 ∧ FAt u N r = 0 := by
  have hR : RAt u N r = 0 := by
    have := RAt_le_DAt hu N r
    omega
  have hF : FAt u N r = 0 := by
    by_contra hne
    have hpos : 0 < (FSet u N r).card := Nat.pos_of_ne_zero hne
    rcases Finset.card_pos.mp hpos with ⟨t, ht⟩
    have := DAt_pos_of_mem_FSet hu ht
    omega
  exact ⟨hR, hF⟩

/-! ### Structure of unique-down-step levels (`DAt = 1`) -/

private lemma unique_DSet {u : ℕ → ℤ} {N : ℕ} {r : ℤ} (hD : DAt u N r = 1)
    {d d' : ℕ} (hd : d ∈ DSet u N r) (hd' : d' ∈ DSet u N r) : d' = d :=
  Finset.card_le_one.mp (by unfold DAt at hD; omega) d' hd' d hd

private lemma unique_RSet {u : ℕ → ℤ} {N : ℕ} {r : ℤ} (hR : RAt u N r = 1)
    {a a' : ℕ} (ha : a ∈ RSet u N r) (ha' : a' ∈ RSet u N r) : a' = a :=
  Finset.card_le_one.mp (by unfold RAt at hR; omega) a' ha' a ha

private lemma lt_of_unique_DSet_RSet {u : ℕ → ℤ} {N : ℕ} {r : ℤ}
    (hD : DAt u N r = 1) {d a : ℕ} (hd : d ∈ DSet u N r) (ha : a ∈ RSet u N r) : d < a := by
  simp only [RSet, Finset.mem_filter, Finset.mem_range] at ha
  rcases ha.2.2.2.2 with ⟨d', hd'a, hd'1, hd'2⟩
  have hd'_mem : d' ∈ DSet u N r := by
    simp only [DSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hd'1, hd'2⟩
  have heq := unique_DSet hD hd hd'_mem
  omega

private lemma le_pred_between_unique {u : ℕ → ℤ} (hu : IsWalk u) {N : ℕ} {r : ℤ}
    (hD : DAt u N r = 1) {d a : ℕ} (hd : d ∈ DSet u N r) (ha : a ∈ RSet u N r) :
    ∀ i, d < i → i ≤ a → u i ≤ r - 1 := by
  intro i hdi hia
  by_contra hgt
  have ha' := ha
  simp only [RSet, Finset.mem_filter, Finset.mem_range] at ha'
  rcases walk_exists_down_between hu hia (by omega : r ≤ u i) (by omega : u a ≤ r - 1)
    with ⟨d', hd'1, hd'2, hd'3, hd'4⟩
  have hd'_mem : d' ∈ DSet u N r := by
    simp only [DSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hd'3, hd'4⟩
  have := unique_DSet hD hd hd'_mem
  omega

private lemma ge_after_unique {u : ℕ → ℤ} (hu : IsWalk u) {N : ℕ} {r : ℤ}
    (hD : DAt u N r = 1) {d a : ℕ} (hd : d ∈ DSet u N r) (ha : a ∈ RSet u N r) :
    ∀ i, a < i → i ≤ N → r ≤ u i := by
  have hda := lt_of_unique_DSet_RSet hD hd ha
  have ha' := ha
  simp only [RSet, Finset.mem_filter, Finset.mem_range] at ha'
  intro i hai hiN
  by_contra hlt
  rcases walk_exists_down_between hu (by omega : a + 1 ≤ i) (by omega : r ≤ u (a + 1))
    (by omega : u i ≤ r - 1) with ⟨d', hd'1, hd'2, hd'3, hd'4⟩
  have hd'_mem : d' ∈ DSet u N r := by
    simp only [DSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hd'3, hd'4⟩
  have := unique_DSet hD hd hd'_mem
  omega

private lemma ge_before_unique {u : ℕ → ℤ} (hu : IsWalk u) {N : ℕ} {r : ℤ}
    (hD : DAt u N r = 1) {d : ℕ} (hd : d ∈ DSet u N r) :
    ∀ s ≤ d, r ≤ u s → ∀ i, s ≤ i → i ≤ d → r ≤ u i := by
  have hd' := hd
  simp only [DSet, Finset.mem_filter, Finset.mem_range] at hd'
  intro s _ hus i hsi hid
  by_contra hlt
  rcases walk_exists_down_between hu hsi hus (by omega : u i ≤ r - 1)
    with ⟨d', _, hd'2, hd'3, hd'4⟩
  have hd'_mem : d' ∈ DSet u N r := by
    simp only [DSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hd'3, hd'4⟩
  have := unique_DSet hD hd hd'_mem
  omega

private lemma isBad_iff_typeA_or_typeB {u : ℕ → ℤ} {N : ℕ} {r : ℤ} :
    IsBad u N r ↔ IsTypeA u N r ∨ IsTypeB u N r := by
  constructor
  · intro hbad
    rcases Finset.card_eq_one.mp hbad.1 with ⟨d, hd_eq⟩
    rcases Finset.card_eq_one.mp hbad.2.1 with ⟨a, ha_eq⟩
    have hd : d ∈ DSet u N r := by rw [hd_eq]; simp
    have ha : a ∈ RSet u N r := by rw [ha_eq]; simp
    have hda := lt_of_unique_DSet_RSet hbad.1 hd ha
    by_cases h : a = d + 1
    · exact Or.inr ⟨hbad, d, hd, a, ha, h⟩
    · exact Or.inl ⟨hbad, d, hd, a, ha, by omega⟩
  · rintro (hA | hB)
    · exact hA.1
    · exact hB.1

private lemma not_typeA_and_typeB {u : ℕ → ℤ} {N : ℕ} {r : ℤ} :
    ¬ (IsTypeA u N r ∧ IsTypeB u N r) := by
  rintro ⟨⟨hbad, d₁, hd₁, a₁, ha₁, hlt⟩, ⟨_, d₂, hd₂, a₂, ha₂, heq⟩⟩
  have hd : d₁ = d₂ := unique_DSet hbad.1 hd₂ hd₁
  have ha : a₁ = a₂ := unique_RSet hbad.2.1 ha₂ ha₁
  omega

/-! ### Key Theorem A: Type A bad level forces `3 ≤ DAt (r + 1)` -/

private lemma typeA_implies_DAt_succ_ge_three {u : ℕ → ℤ} (hu : IsWalk u) {N : ℕ} {r : ℤ}
    (hA : IsTypeA u N r) : 3 ≤ DAt u N (r + 1) := by
  rcases hA with ⟨hbad, d, hd, a, ha, hda_gt⟩
  rcases Finset.card_eq_one.mp hbad.2.2 with ⟨t, ht_eq⟩
  have ht : t ∈ FSet u N r := by rw [ht_eq]; simp
  have ht' := ht
  have hd' := hd
  have ha' := ha
  simp only [FSet, Finset.mem_filter, Finset.mem_range] at ht'
  simp only [DSet, Finset.mem_filter, Finset.mem_range] at hd'
  simp only [RSet, Finset.mem_filter, Finset.mem_range] at ha'
  rcases ht'.2.2.2.1 with ⟨s, hst, hus, hsum⟩
  have hsr : u s = r := by omega
  -- Witness interval `[s, t)` must contain a point `< r`, forcing `s ≤ d < t`.
  have hex : ∃ j ∈ Finset.Ico s t, u j ≤ r - 1 := by
    by_contra hall
    push Not at hall
    have hnn : 0 ≤ ∑ i ∈ Finset.Ico s t, (u i - u s) := by
      apply Finset.sum_nonneg
      intro i hi
      have := hall i hi
      omega
    omega
  rcases hex with ⟨j, hj, huj⟩
  rw [Finset.mem_Ico] at hj
  rcases walk_exists_down_between hu hj.1 (by omega : r ≤ u s) huj with ⟨d', hd'1, hd'2, hd'3, hd'4⟩
  have hd'_mem : d' ∈ DSet u N r := by
    simp only [DSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hd'3, hd'4⟩
  have hd'_eq : d' = d := unique_DSet hbad.1 hd hd'_mem
  have hsd : s ≤ d := by omega
  have hdt : d < t := by omega
  -- Since `u t = r + 1` while `u i ≤ r - 1` on `(d, a]`, we must have `a < t`.
  have hat : a < t := by
    by_contra hle
    have := le_pred_between_unique hu hbad.1 hd ha t hdt (by omega)
    omega
  -- Parity of walk from `d + 1` to `a` (both at height `r - 1`) forces `d + 3 ≤ a`.
  have heven : (a - (d + 1)) % 2 = 0 :=
    walk_even_of_eq hu (by omega) (by omega : u (d + 1) = u a)
  have hd3a : d + 3 ≤ a := by omega
  -- Step `d + 2` lies in `(d, a]`, so `u (d + 2) ≤ r - 1`, forcing `u (d + 2) = r - 2`.
  have hud2_le : u (d + 2) ≤ r - 1 :=
    le_pred_between_unique hu hbad.1 hd ha (d + 2) (by omega) (by omega)
  have hud2 : u (d + 2) = r - 2 := by
    have hstep : u (d + 2) = u (d + 1) + 1 ∨ u (d + 2) = u (d + 1) - 1 := hu (d + 1)
    rcases hstep with h | h <;> omega
  -- Dip interval `I_dip = [d + 1, a + 1)` contributes at least `4` to `∑ (r - u i)`.
  let I_dip := Finset.Ico (d + 1) (a + 1)
  have hdip_sub : I_dip ⊆ Finset.Ico s t := by
    intro i hi
    simp only [I_dip, Finset.mem_Ico] at hi ⊢
    omega
  have hdip_pos : ∀ i ∈ I_dip, (0 : ℤ) ≤ r - u i := by
    intro i hi
    simp only [I_dip, Finset.mem_Ico] at hi
    have := le_pred_between_unique hu hbad.1 hd ha i (by omega) (by omega)
    omega
  let T3 : Finset ℕ := {d + 1, d + 2, a}
  have hT3_sub : T3 ⊆ I_dip := by
    intro i hi
    simp only [T3, I_dip, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hi ⊢
    rcases hi with rfl | rfl | rfl <;> omega
  have hdip_ge4 : (4 : ℤ) ≤ ∑ i ∈ I_dip, (r - u i) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hT3_sub (fun i hi _ => hdip_pos i hi)
    have hT3_val : ∑ i ∈ T3, (r - u i) = 4 := by
      have h1 : d + 1 ∉ ({d + 2, a} : Finset ℕ) := by simp; omega
      have h2 : d + 2 ∉ ({a} : Finset ℕ) := by simp; omega
      simp only [T3, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      omega
    omega
  -- Split `Ico s t` into `B = Ico s t \ I_dip` and `I_dip`.
  let B := Finset.Ico s t \ I_dip
  have hsplit : ∑ i ∈ B, (u i - r) + ∑ i ∈ I_dip, (u i - r) = ∑ i ∈ Finset.Ico s t, (u i - r) :=
    Finset.sum_sdiff hdip_sub
  have hsum_r : ∑ i ∈ Finset.Ico s t, (u i - r) = -1 := by
    simpa [hsr] using hsum
  have hdip_neg : ∑ i ∈ I_dip, (u i - r) = - ∑ i ∈ I_dip, (r - u i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hB_ge3 : (3 : ℤ) ≤ ∑ i ∈ B, (u i - r) := by linarith
  -- Every `i ∈ B` has `u i ∈ {r, r + 1}`, so at least 3 indices in `B` have `u i = r + 1`.
  let P := B.filter (fun i => u i = r + 1)
  have hB_le : ∑ i ∈ B, (u i - r) ≤ ∑ i ∈ B, (if u i = r + 1 then (1 : ℤ) else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    simp only [B, I_dip, Finset.mem_sdiff, Finset.mem_Ico] at hi
    have hle_r1 : u i ≤ r + 1 := le_of_mem_FSet hu ht i (le_of_lt hi.1.2)
    have hge_r : r ≤ u i := by
      by_cases hid : i ≤ d
      · exact ge_before_unique hu hbad.1 hd s hsd (by linarith) i hi.1.1 hid
      · exact ge_after_unique hu hbad.1 hd ha i (by omega) (le_of_lt (lt_trans hi.1.2 ht'.1))
    split_ifs with h
    · linarith
    · have : u i ≤ r := Int.le_of_lt_add_one (lt_of_le_of_ne hle_r1 h)
      linarith
  have hP_card : (P.card : ℤ) = ∑ i ∈ B, (if u i = r + 1 then (1 : ℤ) else 0) := by
    simp [P, Finset.sum_boole]
  have hP_ge3_int : (3 : ℤ) ≤ (P.card : ℤ) := by linarith
  have hP_ge3 : 3 ≤ P.card := by exact_mod_cast hP_ge3_int
  -- Each `i ∈ P` has `u i = r + 1` and `u (i + 1) ≤ r + 1`, so `i ∈ DSet u N (r + 1)`.
  have hP_sub : P ⊆ DSet u N (r + 1) := by
    intro i hi
    simp only [P, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ico] at hi
    have hnext_le : u (i + 1) ≤ r + 1 := le_of_mem_FSet hu ht (i + 1) (Nat.succ_le_of_lt hi.1.1.2)
    have hnext_eq : u (i + 1) = (r + 1) - 1 := by
      have hui : u i = r + 1 := hi.2
      rcases hu i with h | h <;> linarith
    simp only [DSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨lt_trans hi.1.1.2 ht'.1, hi.2, hnext_eq⟩
  exact le_trans hP_ge3 (Finset.card_le_card hP_sub)

/-! ### Key Theorem B: Type B bad level forces `1 ≤ DAt (r - 2)` and `¬ IsTypeB (r - 2)` -/

private lemma typeB_implies_below {u : ℕ → ℤ} (hu : IsWalk u) {N : ℕ} {r : ℤ}
    (hB : IsTypeB u N r) : 1 ≤ DAt u N (r - 2) ∧ ¬ IsTypeB u N (r - 2) := by
  rcases hB with ⟨_, d, hd, a, ha, had⟩
  have hd' := hd
  have ha' := ha
  simp only [DSet, Finset.mem_filter, Finset.mem_range] at hd'
  simp only [RSet, Finset.mem_filter, Finset.mem_range] at ha'
  rcases ha'.2.2.2.1 with ⟨s, hsa, hus, hsum⟩
  have hsr2 : u s = r - 2 := by omega
  have hsd : s < d := by
    have : s ≠ d := by intro h; subst h; omega
    omega
  -- Let `m` be the last time in `[s, d)` with `u m ≤ r - 2`.
  let S := (Finset.Ico s d).filter (fun i => u i ≤ r - 2)
  have hS_ne : S.Nonempty := by
    refine ⟨s, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨le_rfl, hsd⟩, by omega⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hm_range : s ≤ m ∧ m < d ∧ u m ≤ r - 2 := by
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hm_mem
    exact ⟨hm_mem.1.1, hm_mem.1.2, hm_mem.2⟩
  have hm_after : ∀ i, m < i → i < d → r - 1 ≤ u i := by
    intro i hmi hid
    by_contra hle
    have hi_mem : i ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, hid⟩, by omega⟩
    have := Finset.le_max' S i hi_mem
    omega
  have hm1_lt_d : m + 1 < d := by
    have hstep := hu m
    have hne : m + 1 ≠ d := by
      intro h
      rw [h] at hstep
      rcases hstep with h1 | h1 <;> omega
    omega
  have hum1_ge : r - 1 ≤ u (m + 1) := hm_after (m + 1) (by omega) hm1_lt_d
  have hum : u m = r - 2 ∧ u (m + 1) = r - 1 := by
    rcases hu m with h | h <;> omega
  -- On `[m, a) = [m, d + 1)`, every term `u i - (r - 2)` is `≥ 0`, and `{m + 1, d}` give `1 + 2 = 3`.
  have htail_nn : ∀ i ∈ Finset.Ico m a, (0 : ℤ) ≤ u i - (r - 2) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    by_cases him : i = m
    · subst him; omega
    · by_cases hid : i = d
      · subst hid; omega
      · have := hm_after i (by omega) (by omega)
        omega
  let T2 : Finset ℕ := {m + 1, d}
  have hT2_sub : T2 ⊆ Finset.Ico m a := by
    intro i hi
    simp only [T2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hi ⊢
    rcases hi with rfl | rfl <;> omega
  have htail_ge3 : (3 : ℤ) ≤ ∑ i ∈ Finset.Ico m a, (u i - (r - 2)) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hT2_sub (fun i hi _ => htail_nn i hi)
    have hne : m + 1 ∉ ({d} : Finset ℕ) := by simp; omega
    have hval : ∑ i ∈ T2, (u i - (r - 2)) = 3 := by
      simp only [T2, Finset.sum_insert hne, Finset.sum_singleton]
      omega
    omega
  -- Split `Ico s a` at `m` to get `∑_{Ico s m} ((r - 2) - u i) ≥ 4`.
  have hsplit :
      ∑ i ∈ Finset.Ico s m, (u i - (r - 2)) + ∑ i ∈ Finset.Ico m a, (u i - (r - 2)) =
      ∑ i ∈ Finset.Ico s a, (u i - (r - 2)) :=
    Finset.sum_Ico_consecutive (fun i => u i - (r - 2)) hm_range.1 (by omega)
  have hsum_r2 : ∑ i ∈ Finset.Ico s a, (u i - (r - 2)) = -1 := by
    simpa [hsr2] using hsum
  have hhead_ge4 : (4 : ℤ) ≤ ∑ i ∈ Finset.Ico s m, ((r - 2) - u i) := by
    have hneg : ∑ i ∈ Finset.Ico s m, ((r - 2) - u i) =
        - ∑ i ∈ Finset.Ico s m, (u i - (r - 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    omega
  -- Hence `[s, m)` contains some `j` with `u j ≤ (r - 2) - 1`, giving `d' ∈ DSet u N (r - 2)`.
  have hex : ∃ j ∈ Finset.Ico s m, u j ≤ (r - 2) - 1 := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ i ∈ Finset.Ico s m, ((r - 2) - u i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      have := hall i hi
      omega
    omega
  rcases hex with ⟨j, hj, huj⟩
  rw [Finset.mem_Ico] at hj
  rcases walk_exists_down_between hu hj.1 (by omega : r - 2 ≤ u s) huj
    with ⟨d', hd'1, hd'2, hd'3, hd'4⟩
  have hd'_mem : d' ∈ DSet u N (r - 2) := by
    simp only [DSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hd'3, hd'4⟩
  refine ⟨Finset.one_le_card.mpr ⟨d', hd'_mem⟩, ?_⟩
  -- Now refute `IsTypeB u N (r - 2)`: a single 1-step dip can contribute at most `1 < 4`.
  rintro ⟨hbad2, d₂, hd₂, a₂, ha₂, ha₂d₂⟩
  have hd'_eq : d' = d₂ := unique_DSet hbad2.1 hd₂ hd'_mem
  have hsd₂ : s ≤ d₂ := by omega
  have hhd₂ := hd₂
  simp only [DSet, Finset.mem_filter, Finset.mem_range] at hhd₂
  have hterm_le : ∀ i ∈ Finset.Ico s m,
      (r - 2) - u i ≤ if i = d₂ + 1 then (1 : ℤ) else 0 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    by_cases h1 : i = d₂ + 1
    · subst h1
      simp only [ite_true]
      omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i ≤ d₂
      · have := ge_before_unique hu hbad2.1 hd₂ s hsd₂ (by omega) i hi.1 h2
        omega
      · have := ge_after_unique hu hbad2.1 hd₂ ha₂ i (by omega) (by omega)
        omega
  have hsum_le1 : ∑ i ∈ Finset.Ico s m, ((r - 2) - u i) ≤ 1 := by
    calc
      ∑ i ∈ Finset.Ico s m, ((r - 2) - u i)
        ≤ ∑ i ∈ Finset.Ico s m, (if i = d₂ + 1 then (1 : ℤ) else 0) :=
          Finset.sum_le_sum hterm_le
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> omega
  omega

/-! ### Discharging conservation and local bound -/

private lemma bad_height_bounds {u : ℕ → ℤ} (hu : IsWalk u) {N : ℕ} {r : ℤ}
    (hbad : IsBad u N r) : u 0 - (N : ℤ) ≤ r ∧ r ≤ u 0 + (N : ℤ) := by
  rcases Finset.card_eq_one.mp hbad.1 with ⟨d, hd_eq⟩
  have hd : d ∈ DSet u N r := by rw [hd_eq]; simp
  simp only [DSet, Finset.mem_filter, Finset.mem_range] at hd
  have hb := walk_bound hu d
  omega

private lemma sum_shift_H {u : ℕ → ℤ} {N : ℕ} (P : ℤ → Prop) [DecidablePred P]
    (hsupp : ∀ r, P r → u 0 - (N : ℤ) ≤ r ∧ r ≤ u 0 + (N : ℤ))
    {k : ℤ} (hk : -2 ≤ k ∧ k ≤ 2) :
    ∑ h ∈ H u N, (if P (h + k) then (1 : ℤ) else 0) =
    ∑ r ∈ H u N, (if P r then (1 : ℤ) else 0) := by
  simp only [Finset.sum_boole]
  norm_cast
  refine Finset.card_bij (fun h _ => h + k) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, H, Finset.mem_Icc] at hh ⊢
    have hs := hsupp (h + k) hh.2
    exact ⟨⟨by omega, by omega⟩, hh.2⟩
  · intro h₁ _ h₂ _ heq
    omega
  · intro r hr
    simp only [Finset.mem_filter, H, Finset.mem_Icc] at hr ⊢
    have hs := hsupp r hr.2
    refine ⟨r - k, ⟨⟨by omega, by omega⟩, ?_⟩, by ring⟩
    simpa [sub_add_cancel] using hr.2

private lemma sum_inc_eq_sum_outg {u : ℕ → ℤ} (hu : IsWalk u) (N : ℕ) :
    ∑ h ∈ H u N, inc u N h = ∑ h ∈ H u N, outg u N h := by
  unfold inc outg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 :
      ∑ h ∈ H u N, (if IsTypeA u N (h - 1) then (1 : ℤ) else 0) =
      ∑ r ∈ H u N, (if IsTypeA u N r then (1 : ℤ) else 0) := by
    have := sum_shift_H (u := u) (N := N) (fun r => IsTypeA u N r)
      (fun r hA => bad_height_bounds hu hA.1) (k := -1) (by omega)
    simpa [sub_eq_add_neg] using this
  have h2 :
      ∑ h ∈ H u N, (if IsTypeB u N (h + 1) ∧ IsBad u N (h - 1) then (1 : ℤ) else 0) =
      ∑ r ∈ H u N, (if IsTypeB u N r ∧ IsBad u N (r - 2) then (1 : ℤ) else 0) := by
    have := sum_shift_H (u := u) (N := N) (fun r => IsTypeB u N r ∧ IsBad u N (r - 2))
      (fun r hB => bad_height_bounds hu hB.1.1) (k := 1) (by omega)
    refine Eq.trans (Finset.sum_congr rfl (fun h _ => ?_)) this
    have heq : h + 1 - 2 = h - 1 := by ring
    rw [heq]
  have h3 :
      ∑ h ∈ H u N, (if IsTypeB u N (h + 2) ∧ ¬ IsBad u N h then (1 : ℤ) else 0) =
      ∑ r ∈ H u N, (if IsTypeB u N r ∧ ¬ IsBad u N (r - 2) then (1 : ℤ) else 0) := by
    have := sum_shift_H (u := u) (N := N) (fun r => IsTypeB u N r ∧ ¬ IsBad u N (r - 2))
      (fun r hB => bad_height_bounds hu hB.1.1) (k := 2) (by omega)
    refine Eq.trans (Finset.sum_congr rfl (fun h _ => ?_)) this
    have heq : h + 2 - 2 = h := by ring
    rw [heq]
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hdisj := not_typeA_and_typeB (u := u) (N := N) (r := r)
  have hiff := isBad_iff_typeA_or_typeB (u := u) (N := N) (r := r)
  by_cases hA : IsTypeA u N r
  · have hnotB : ¬ IsTypeB u N r := fun hB => hdisj ⟨hA, hB⟩
    have hbad : IsBad u N r := hiff.mpr (Or.inl hA)
    simp [hA, hnotB, hbad]
  · by_cases hB : IsTypeB u N r
    · have hbad : IsBad u N r := hiff.mpr (Or.inr hB)
      by_cases hbm2 : IsBad u N (r - 2) <;> simp [hA, hB, hbad, hbm2]
    · have hnotbad : ¬ IsBad u N r := fun hb => by
        rcases hiff.mp hb with ha | hb' <;> contradiction
      simp [hA, hB, hnotbad]

private lemma local_charge_bound {u : ℕ → ℤ} (hu : IsWalk u) (N : ℕ) (h : ℤ) :
    3 * ((RAt u N h : ℤ) + (FAt u N h : ℤ)) + inc u N h - outg u N h ≤
    5 * (DAt u N h : ℤ) := by
  have hR_le : RAt u N h ≤ DAt u N h := RAt_le_DAt hu N h
  have hF_le : FAt u N h ≤ 1 := FAt_le_one hu N h
  -- Consequences of each incoming charge term being nonzero.
  have hc1_imp : IsTypeA u N (h - 1) → 3 ≤ DAt u N h := by
    intro hA
    have := typeA_implies_DAt_succ_ge_three hu hA
    simpa [sub_add_cancel] using this
  have hc2_imp : IsTypeB u N (h + 1) ∧ IsBad u N (h - 1) → 3 ≤ DAt u N h := by
    rintro ⟨hB, hbad⟩
    have hbelow := typeB_implies_below hu hB
    have hnotB : ¬ IsTypeB u N (h - 1) := by
      have heq : h + 1 - 2 = h - 1 := by ring
      simpa [heq] using hbelow.2
    have hA : IsTypeA u N (h - 1) := by
      rcases isBad_iff_typeA_or_typeB.mp hbad with ha | hb
      · exact ha
      · exact absurd hb hnotB
    exact hc1_imp hA
  have hc3_imp : IsTypeB u N (h + 2) ∧ ¬ IsBad u N h → 1 ≤ DAt u N h := by
    rintro ⟨hB, _⟩
    have hbelow := typeB_implies_below hu hB
    have heq : h + 2 - 2 = h := by ring
    simpa [heq] using hbelow.1
  unfold inc outg
  by_cases hD0 : DAt u N h = 0
  · have hRF := DAt_eq_zero_imp hu hD0
    have h1 : ¬ IsTypeA u N (h - 1) := fun hA => by have := hc1_imp hA; omega
    have h2 : ¬ (IsTypeB u N (h + 1) ∧ IsBad u N (h - 1)) := fun hB => by
      have := hc2_imp hB; omega
    have hnb : ¬ IsBad u N h := fun hb => by have := hb.1; omega
    have h3 : ¬ IsTypeB u N (h + 2) := fun hB => by have := hc3_imp ⟨hB, hnb⟩; omega
    simp [hD0, hRF.1, hRF.2, h1, h2, h3, hnb]
  · by_cases hD1 : DAt u N h = 1
    · have h1 : ¬ IsTypeA u N (h - 1) := fun hA => by have := hc1_imp hA; omega
      have h2 : ¬ (IsTypeB u N (h + 1) ∧ IsBad u N (h - 1)) := fun hB => by
        have := hc2_imp hB; omega
      by_cases hbad : IsBad u N h
      · simp [h1, h2, hbad, hbad.1, hbad.2.1, hbad.2.2]
      · have hRF_le1 : RAt u N h + FAt u N h ≤ 1 := by
          unfold IsBad at hbad
          omega
        simp only [h1, h2, hbad, ↓reduceIte]
        split_ifs <;> omega
    · by_cases hD2 : DAt u N h = 2
      · have h1 : ¬ IsTypeA u N (h - 1) := fun hA => by have := hc1_imp hA; omega
        have h2 : ¬ (IsTypeB u N (h + 1) ∧ IsBad u N (h - 1)) := fun hB => by
          have := hc2_imp hB; omega
        have hnb : ¬ IsBad u N h := fun hb => by have := hb.1; omega
        simp only [h1, h2, hnb, ↓reduceIte]
        split_ifs <;> omega
      · have hD3 : 3 ≤ DAt u N h := by omega
        have hnb : ¬ IsBad u N h := fun hb => by have := hb.1; omega
        simp only [hnb, ↓reduceIte]
        split_ifs <;> omega

/-! ### Main theorems -/

/-- Main integer inequality: `3 * W ≤ 5 * D` for every walk `u` and every `N`. -/
theorem three_mul_W_le_five_mul_D (u : ℕ → ℤ) (hu : IsWalk u) (N : ℕ) :
    3 * W u N ≤ 5 * D u N := by
  have hsum_le :
      ∑ h ∈ H u N, (3 * ((RAt u N h : ℤ) + (FAt u N h : ℤ)) + inc u N h - outg u N h) ≤
      ∑ h ∈ H u N, (5 * (DAt u N h : ℤ)) :=
    Finset.sum_le_sum (fun h _ => local_charge_bound hu N h)
  have hcancel :
      ∑ h ∈ H u N, (3 * ((RAt u N h : ℤ) + (FAt u N h : ℤ)) + inc u N h - outg u N h) =
      3 * ∑ h ∈ H u N, ((RAt u N h : ℤ) + (FAt u N h : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_inc_eq_sum_outg hu N,
      add_sub_cancel_right, ← Finset.mul_sum]
  rw [hcancel, ← Finset.mul_sum] at hsum_le
  have hW : ∑ h ∈ H u N, ((RAt u N h : ℤ) + (FAt u N h : ℤ)) = (W u N : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) (sum_RAt_add_FAt_eq_W hu N)
    simpa using this
  have hD : ∑ h ∈ H u N, (DAt u N h : ℤ) = (D u N : ℤ) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) (sum_DAt_eq_D hu N)
    simpa using this
  rw [hW, hD] at hsum_le
  omega

/-- Rational witness–descent bound `W ≤ (5 / 3) * D`, improving Chardine's
Proposition 7.2 (`W ≤ 2 * D`). -/
theorem W_le_five_thirds_D (u : ℕ → ℤ) (hu : IsWalk u) (N : ℕ) :
    (W u N : ℚ) ≤ (5 / 3 : ℚ) * (D u N : ℚ) := by
  have h := three_mul_W_le_five_mul_D u hu N
  have hq : (3 : ℚ) * (W u N : ℚ) ≤ (5 : ℚ) * (D u N : ℚ) := by exact_mod_cast h
  linarith

/-- `Dial (5 / 3)` holds in Chardine's Section 7 framework (`c = 5/3 < 2`). -/
theorem dial_five_thirds : Dial (5 / 3) := by
  intro u hu N
  have h := three_mul_W_le_five_mul_D u hu N
  have hr : (3 : ℝ) * (W u N : ℝ) ≤ (5 : ℝ) * (D u N : ℝ) := by exact_mod_cast h
  linarith

/-- Solution to Problem 9.2 of Chardine (`arXiv:2612.03291v1`) over `ℚ`:
there exists `c < 2` (namely `c = 5 / 3`) such that `W ≤ c * D` for every walk and `N`. -/
theorem chardine_problem_9_2 :
    ∃ c : ℚ, c < 2 ∧ ∀ (u : ℕ → ℤ), IsWalk u → ∀ N : ℕ, (W u N : ℚ) ≤ c * (D u N : ℚ) :=
  ⟨5 / 3, by norm_num, fun u hu N => W_le_five_thirds_D u hu N⟩

/-- Solution to Problem 9.2 of Chardine (`arXiv:2612.03291v1`) over `ℝ`:
there exists `c < 2` (namely `c = 5 / 3`) such that `W ≤ c * D` for every walk and `N`. -/
theorem chardine_problem_9_2_real :
    ∃ c : ℝ, c < 2 ∧ ∀ (u : ℕ → ℤ), IsWalk u → ∀ N : ℕ, (W u N : ℝ) ≤ c * (D u N : ℝ) := by
  refine ⟨5 / 3, by norm_num, fun u hu N => ?_⟩
  have h := three_mul_W_le_five_mul_D u hu N
  have hr : (3 : ℝ) * (W u N : ℝ) ≤ (5 : ℝ) * (D u N : ℝ) := by exact_mod_cast h
  linarith

/-! ### Quantitative dial height bound (`ρ ≤ 1/4`) -/

private lemma walk_up_down_decomp {u : ℕ → ℤ} (hu : IsWalk u) (N : ℕ) :
    (W u N + unwitnessedUp u N) + D u N = N ∧
    u N - u 0 = ((W u N + unwitnessedUp u N : ℕ) : ℤ) - (D u N : ℤ) := by
  have htele : u N - u 0 = ∑ t ∈ Finset.range N, (u (t + 1) - u t) := by
    induction N with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        ring
  let USet := (Finset.range N).filter (fun t => u (t + 1) = u t + 1)
  have hU_eq : USet.card = W u N + unwitnessedUp u N := by
    unfold W WSet unwitnessedUp
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext t
      simp only [USet, Finset.mem_union, Finset.mem_filter]
      by_cases h : HasWit u t <;> simp [h]
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_filter] at ht1 ht2
      exact ht2.2.2 ht1.2.2
  have hUD_sum : USet.card + (DSetAll u N).card = N := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : USet ∪ DSetAll u N = Finset.range N := by
        ext t
        simp only [USet, DSetAll, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ht
          rcases hu t with h | h
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr ⟨ht, h⟩
      rw [hunion, Finset.card_range]
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [USet, DSetAll, Finset.mem_filter] at ht1 ht2
      omega
  have hstep_sum :
      ∑ t ∈ Finset.range N, (u (t + 1) - u t) = (USet.card : ℤ) - ((DSetAll u N).card : ℤ) := by
    have heq :
        ∑ t ∈ Finset.range N, (u (t + 1) - u t) =
        ∑ t ∈ Finset.range N, ((if u (t + 1) = u t + 1 then (1 : ℤ) else 0) -
                               (if u (t + 1) = u t - 1 then (1 : ℤ) else 0)) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rcases hu t with h | h <;> split_ifs <;> omega
    rw [heq, Finset.sum_sub_distrib]
    simp [USet, DSetAll, Finset.sum_boole]
  unfold D
  constructor
  · omega
  · rw [htele, hstep_sum, hU_eq]

/-- Quantitative dial bound corresponding to `c = 5 / 3`:
for every walk `u` and every `N`, `4 * (u N - u 0) ≤ N + 3 * unwitnessedUp u N`.
In particular, whenever `unwitnessedUp u N = o(N)` (as in plays of Recamán's sequence),
the asymptotic altitude rate satisfies `ρ ≤ 1 / 4`. -/
theorem height_le_of_three_mul_W_le_five_mul_D (u : ℕ → ℤ) (hu : IsWalk u) (N : ℕ) :
    4 * (u N - u 0) ≤ (N : ℤ) + 3 * (unwitnessedUp u N : ℤ) := by
  have hWD := three_mul_W_le_five_mul_D u hu N
  have hdec := walk_up_down_decomp hu N
  omega

end Chardine261203291
