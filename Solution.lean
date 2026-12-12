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
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic

@[expose] public section

namespace DiscreteVoronoiLine

/-! ### Core Definitions (verbatim from arXiv:2609.24936v1, Sections 1 and 4) -/

/-- Distance from a voter `v ∈ ℝ` to a nonempty finite set of facilities `X ⊂ ℝ`:
`dist(v, X) := min_{x ∈ X} |v - x|`. -/
def pointDist (v : ℝ) (X : Finset ℝ) (hX : X.Nonempty) : ℝ :=
  X.inf' hX (fun x => |v - x|)

/-- The submultiset `V[P ≻ Q]` of voters won by player `P` (ties go to `P`):
all `v ∈ V` with `dist(v, P) ≤ dist(v, Q)`. -/
noncomputable def votersWonByP (V : Multiset ℝ) (P Q : Finset ℝ)
    (hP : P.Nonempty) (hQ : Q.Nonempty) : Multiset ℝ :=
  open scoped Classical in
  V.filter (fun v => pointDist v P hP ≤ pointDist v Q hQ)

/-- The submultiset `V \ V[P ≻ Q]` of voters strictly won by player `Q`:
all `v ∈ V` with `dist(v, Q) < dist(v, P)`. -/
noncomputable def votersWonByQ (V : Multiset ℝ) (P Q : Finset ℝ)
    (hP : P.Nonempty) (hQ : Q.Nonempty) : Multiset ℝ :=
  open scoped Classical in
  V.filter (fun v => pointDist v Q hQ < pointDist v P hP)

/-- Player `P` wins the `(k, ℓ)` one-round discrete Voronoi game on voter multiset `V`
if there exists a `k`-point placement `P ⊂ ℝ` such that for every `ℓ`-point response
`Q ⊂ ℝ`, `P` keeps at least `|V| / 2` voters. -/
def PlayerPWins (k ℓ : ℕ) (V : Multiset ℝ) : Prop :=
  ∃ P : Finset ℝ, ∃ hP : P.Nonempty, P.card = k ∧
    ∀ Q : Finset ℝ, ∀ hQ : Q.Nonempty, Q.card = ℓ →
      (V.card : ℝ) / 2 ≤ ((votersWonByP V P Q hP hQ).card : ℝ)

/-- Disjoint-placement variant where `Q` must be disjoint from `P` (`Disjoint P Q`). -/
def PlayerPWinsDisjoint (k ℓ : ℕ) (V : Multiset ℝ) : Prop :=
  ∃ P : Finset ℝ, ∃ hP : P.Nonempty, P.card = k ∧
    ∀ Q : Finset ℝ, ∀ hQ : Q.Nonempty, Q.card = ℓ → Disjoint P Q →
      (V.card : ℝ) / 2 ≤ ((votersWonByP V P Q hP hQ).card : ℝ)

/-- The game value `Γ_{k,ℓ}(V) := max_{|P|=k} min_{|Q|=ℓ} |V[P ≻ Q]|`
from Section 1 of arXiv:2609.24936v1. -/
noncomputable def gameValue (k ℓ : ℕ) (V : Multiset ℝ) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset ℝ, ∃ hP : P.Nonempty, P.card = k ∧
    m = sInf {c : ℕ | ∃ Q : Finset ℝ, ∃ hQ : Q.Nonempty, Q.card = ℓ ∧
      c = (votersWonByP V P Q hP hQ).card}}

/-- `UniversalWin k ℓ` holds when `P` wins every finite multiset `V ⊂ ℝ` with `k`
facilities against `ℓ` facilities. -/
def UniversalWin (k ℓ : ℕ) : Prop :=
  ∀ V : Multiset ℝ, PlayerPWins k ℓ V

/-- The facility advantage `k*(ℓ)` (Definition 1 of arXiv:2609.24936v1):
the least `k ≥ 1` such that `P` wins every finite multiset `V ⊂ ℝ` against `ℓ`. -/
noncomputable def facilityAdvantage (ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ UniversalWin k ℓ}

/-- The facility advantage restricted to sets of distinct voters (multiplicity 1)
and disjoint responder placements `P ∩ Q = ∅`. -/
noncomputable def facilityAdvantageDistinctDisjoint (ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∀ S : Finset ℝ, PlayerPWinsDisjoint k ℓ S.val}

/-! ### Basic Distance and Partition Lemmas -/

lemma pointDist_le_pointDist_iff (v : ℝ) (P Q : Finset ℝ) (hP : P.Nonempty) (hQ : Q.Nonempty) :
    pointDist v P hP ≤ pointDist v Q hQ ↔ ∀ q ∈ Q, ∃ p ∈ P, |v - p| ≤ |v - q| := by
  unfold pointDist
  rw [Finset.le_inf'_iff]
  simp only [Finset.inf'_le_iff]

lemma pointDist_lt_pointDist_iff (v : ℝ) (P Q : Finset ℝ) (hP : P.Nonempty) (hQ : Q.Nonempty) :
    pointDist v Q hQ < pointDist v P hP ↔ ∃ q ∈ Q, ∀ p ∈ P, |v - q| < |v - p| := by
  unfold pointDist
  rw [Finset.inf'_lt_iff]
  simp only [Finset.lt_inf'_iff]

open scoped Classical in
lemma card_votersWonByP_add_card_votersWonByQ (V : Multiset ℝ) (P Q : Finset ℝ)
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    (votersWonByP V P Q hP hQ).card + (votersWonByQ V P Q hP hQ).card = V.card := by
  unfold votersWonByP votersWonByQ
  have hconv : V.filter (fun v => pointDist v Q hQ < pointDist v P hP) =
      V.filter (fun v => ¬ pointDist v P hP ≤ pointDist v Q hQ) := by
    apply Multiset.filter_congr
    intro v _
    exact not_le.symm
  rw [hconv]
  have hadd := congrArg Multiset.card
    (Multiset.filter_add_not (fun v => pointDist v P hP ≤ pointDist v Q hQ) V)
  simpa [Multiset.card_add] using hadd

lemma votersWonByP_ge_half_iff (V : Multiset ℝ) (P Q : Finset ℝ)
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    (V.card : ℝ) / 2 ≤ ((votersWonByP V P Q hP hQ).card : ℝ) ↔
      2 * (votersWonByQ V P Q hP hQ).card ≤ V.card := by
  have hsum := card_votersWonByP_add_card_votersWonByQ V P Q hP hQ
  constructor
  · intro h
    have h1 : (V.card : ℝ) ≤ 2 * ((votersWonByP V P Q hP hQ).card : ℝ) := by linarith
    have h2 : V.card ≤ 2 * (votersWonByP V P Q hP hQ).card := by exact_mod_cast h1
    omega
  · intro h
    have h2 : V.card ≤ 2 * (votersWonByP V P Q hP hQ).card := by omega
    have h1 : (V.card : ℝ) ≤ 2 * ((votersWonByP V P Q hP hQ).card : ℝ) := by exact_mod_cast h2
    linarith

lemma votersWonByP_lt_half_iff (V : Multiset ℝ) (P Q : Finset ℝ)
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    ((votersWonByP V P Q hP hQ).card : ℝ) < (V.card : ℝ) / 2 ↔
      V.card < 2 * (votersWonByQ V P Q hP hQ).card := by
  rw [← not_le, votersWonByP_ge_half_iff, not_le]

lemma playerPWins_imp_disjoint {k ℓ : ℕ} {V : Multiset ℝ}
    (h : PlayerPWins k ℓ V) : PlayerPWinsDisjoint k ℓ V := by
  rcases h with ⟨P, hP, hcard, hwin⟩
  exact ⟨P, hP, hcard, fun Q hQ hQcard _ => hwin Q hQ hQcard⟩

open scoped Classical in
/-- Union bound: voters strictly won by `Q` have cardinality at most the sum over `q ∈ Q`
of voters strictly closer to `q` than to every point of `P`. -/
lemma card_votersWonByQ_le_sum (V : Multiset ℝ) (P Q : Finset ℝ)
    (hP : P.Nonempty) (hQ : Q.Nonempty) :
    (votersWonByQ V P Q hP hQ).card ≤
      ∑ q ∈ Q, (V.filter (fun v => ∀ x ∈ P, |v - q| < |v - x|)).card := by
  let f (q : ℝ) : Multiset ℝ := V.filter (fun u => ∀ x ∈ P, |u - q| < |u - x|)
  have hcount : ∀ v : ℝ, (votersWonByQ V P Q hP hQ).count v ≤ (∑ q ∈ Q, f q).count v := by
    intro v
    rw [Multiset.count_sum']
    unfold votersWonByQ
    rw [Multiset.count_filter]
    split_ifs with hv
    · rcases (pointDist_lt_pointDist_iff v P Q hP hQ).mp hv with ⟨q, hqQ, hq_win⟩
      have hq_cnt : (f q).count v = V.count v := by
        dsimp [f]
        rw [Multiset.count_filter, ite_eq_left_iff]
        intro hnot; exact absurd hq_win hnot
      calc V.count v
          = (f q).count v := hq_cnt.symm
        _ ≤ ∑ q' ∈ Q, (f q').count v :=
            Finset.single_le_sum (f := fun q' => (f q').count v) (fun _ _ => Nat.zero_le _) hqQ
    · exact Nat.zero_le _
  have hle : votersWonByQ V P Q hP hQ ≤ ∑ q ∈ Q, f q :=
    Multiset.le_iff_count.mpr hcount
  calc (votersWonByQ V P Q hP hQ).card
      ≤ (∑ q ∈ Q, f q).card := Multiset.card_le_card hle
    _ = ∑ q ∈ Q, (f q).card := by
        simp only [Multiset.card_sum]

/-- Exact equivalence between `PlayerPWins k ℓ V` and `Γ_{k,ℓ}(V) ≥ |V| / 2`. -/
theorem playerPWins_iff_gameValue {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (V : Multiset ℝ) :
    PlayerPWins k ℓ V ↔ (V.card : ℝ) / 2 ≤ (gameValue k ℓ V : ℝ) := by
  let S (P : Finset ℝ) (hP : P.Nonempty) : Set ℕ :=
    {c : ℕ | ∃ Q : Finset ℝ, ∃ hQ : Q.Nonempty, Q.card = ℓ ∧
      c = (votersWonByP V P Q hP hQ).card}
  let T : Set ℕ :=
    {m : ℕ | ∃ P : Finset ℝ, ∃ hP : P.Nonempty, P.card = k ∧ m = sInf (S P hP)}
  have hS_ne : ∀ P hP, (S P hP).Nonempty := by
    intro P hP
    let Q0 : Finset ℝ := (Finset.range ℓ).image (Nat.cast : ℕ → ℝ)
    have hQ0_card : Q0.card = ℓ := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hQ0_ne : Q0.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨_, Q0, hQ0_ne, hQ0_card, rfl⟩
  have hT_ne : T.Nonempty := by
    let P0 : Finset ℝ := (Finset.range k).image (Nat.cast : ℕ → ℝ)
    have hP0_card : P0.card = k := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hP0_ne : P0.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨sInf (S P0 hP0_ne), P0, hP0_ne, hP0_card, rfl⟩
  have hT_bdd : BddAbove T := by
    refine ⟨V.card, ?_⟩
    rintro m ⟨P, hP, -, rfl⟩
    rcases Nat.sInf_mem (hS_ne P hP) with ⟨Q, hQ, -, heq⟩
    rw [heq]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  have hT_mem : sSup T ∈ T := Nat.sSup_mem hT_ne hT_bdd
  have hgv : gameValue k ℓ V = sSup T := rfl
  rw [hgv]
  constructor
  · rintro ⟨P, hP, hPcard, hwin⟩
    have hle : sInf (S P hP) ≤ sSup T := le_csSup hT_bdd ⟨P, hP, hPcard, rfl⟩
    rcases Nat.sInf_mem (hS_ne P hP) with ⟨Q, hQ, hQcard, heq⟩
    have h1 := hwin Q hQ hQcard
    have h2 : ((votersWonByP V P Q hP hQ).card : ℝ) ≤ ((sSup T : ℕ) : ℝ) := by
      exact_mod_cast (heq ▸ hle)
    linarith
  · intro hge
    rcases hT_mem with ⟨P, hP, hPcard, hEq⟩
    refine ⟨P, hP, hPcard, fun Q hQ hQcard => ?_⟩
    have hmin : sInf (S P hP) ≤ (votersWonByP V P Q hP hQ).card :=
      Nat.sInf_le ⟨Q, hQ, hQcard, rfl⟩
    have hmin' : ((sSup T : ℕ) : ℝ) ≤ ((votersWonByP V P Q hP hQ).card : ℝ) := by
      exact_mod_cast (hEq ▸ hmin)
    linarith

/-! ### Unified Gap Structure on the Line -/

/-- For a strictly increasing tuple `p : Fin k → ℝ`, `inGap p i v` asserts that `v`
lies strictly inside the `i`-th open gap of `p`:
- `(-∞, p 0)` for `i = 0`,
- `(p (i - 1), p i)` for `0 < i < k`,
- `(p (k - 1), +∞)` for `i = k`,
- `(-∞, +∞)` for `k = 0`. -/
def inGap {k : ℕ} (p : Fin k → ℝ) (i : Fin (k + 1)) (v : ℝ) : Prop :=
  (∀ h : 0 < i.val, p ⟨i.val - 1, by omega⟩ < v) ∧
  (∀ h : i.val < k, v < p ⟨i.val, h⟩)

lemma inGap_disjoint {k : ℕ} {p : Fin k → ℝ} (hp : StrictMono p)
    {i j : Fin (k + 1)} (hij : i ≠ j) {v : ℝ} :
    ¬ (inGap p i v ∧ inGap p j v) := by
  rintro ⟨hi, hj⟩
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hi_lt : i.val < k := by omega
    have hj_pos : 0 < j.val := by omega
    have h1 : v < p ⟨i.val, hi_lt⟩ := hi.2 hi_lt
    have h2 : p ⟨j.val - 1, by omega⟩ < v := hj.1 hj_pos
    have h3 : p ⟨i.val, hi_lt⟩ ≤ p ⟨j.val - 1, by omega⟩ :=
      hp.monotone (show (⟨i.val, hi_lt⟩ : Fin k) ≤ ⟨j.val - 1, by omega⟩ by
        simp only [Fin.le_def]; omega)
    linarith
  · have hj_lt : j.val < k := by omega
    have hi_pos : 0 < i.val := by omega
    have h1 : v < p ⟨j.val, hj_lt⟩ := hj.2 hj_lt
    have h2 : p ⟨i.val - 1, by omega⟩ < v := hi.1 hi_pos
    have h3 : p ⟨j.val, hj_lt⟩ ≤ p ⟨i.val - 1, by omega⟩ :=
      hp.monotone (show (⟨j.val, hj_lt⟩ : Fin k) ≤ ⟨i.val - 1, by omega⟩ by
        simp only [Fin.le_def]; omega)
    linarith

lemma not_mem_of_inGap {k : ℕ} {p : Fin k → ℝ} (hp : StrictMono p)
    {i : Fin (k + 1)} {v : ℝ} (hv : inGap p i v) :
    v ∉ Finset.univ.image p := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨j, -, rfl⟩
  by_cases hji : j.val < i.val
  · have hi_pos : 0 < i.val := by omega
    have h1 : p ⟨i.val - 1, by omega⟩ < p j := hv.1 hi_pos
    have h2 : p j ≤ p ⟨i.val - 1, by omega⟩ :=
      hp.monotone (show j ≤ ⟨i.val - 1, by omega⟩ by simp only [Fin.le_def]; omega)
    linarith
  · have hi_lt : i.val < k := by omega
    have h1 : p j < p ⟨i.val, hi_lt⟩ := hv.2 hi_lt
    have h2 : p ⟨i.val, hi_lt⟩ ≤ p j :=
      hp.monotone (show ⟨i.val, hi_lt⟩ ≤ j by simp only [Fin.le_def]; omega)
    linarith

open scoped Classical in
lemma exists_inGap_of_not_mem {k : ℕ} {p : Fin k → ℝ} (hp : StrictMono p)
    {x : ℝ} (hx : x ∉ Finset.univ.image p) :
    ∃ i : Fin (k + 1), inGap p i x := by
  let s : Finset (Fin k) := Finset.univ.filter (fun j => p j < x)
  have hs_le : s.card ≤ k := by
    calc s.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = k := Fintype.card_fin k
  have hlt_eq : s = Finset.univ.filter (fun t : Fin k => t.val < s.card) := by
    have hdown : ∀ a b : Fin k, a ≤ b → b ∈ s → a ∈ s := by
      intro a b hab hb
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact lt_of_le_of_lt (hp.monotone hab) hb
    have hcard_eq : (Finset.univ.filter (fun t : Fin k => t.val < s.card)).card = s.card := by
      have hbij : Finset.univ.filter (fun t : Fin k => t.val < s.card) =
          (Finset.range s.card).attach.image
            (fun m => ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro ht; exact ⟨t.val, ht, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact hm
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    apply Finset.eq_of_subset_of_card_le _ hcard_eq.le
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hge
    push Not at hge
    have hsub : Finset.univ.filter (fun u : Fin k => u.val ≤ t.val) ⊆ s := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hdown u t hu ht
    have hle_card := Finset.card_le_card hsub
    have ht_card : (Finset.univ.filter (fun u : Fin k => u.val ≤ t.val)).card = t.val + 1 := by
      have hbij : Finset.univ.filter (fun u : Fin k => u.val ≤ t.val) =
          (Finset.range (t.val + 1)).attach.image
            (fun m => ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hu; exact ⟨u.val, by omega, Fin.ext rfl⟩
        · rintro ⟨m, hm, hEq⟩
          have hval : m = u.val := congrArg Fin.val hEq
          omega
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    omega
  have hs_down : ∀ j : Fin k, p j < x ↔ j.val < s.card := by
    intro j
    have hmem : j ∈ s ↔ j ∈ Finset.univ.filter (fun t : Fin k => t.val < s.card) := by
      conv_lhs => rw [hlt_eq]
    simpa [s] using hmem
  refine ⟨⟨s.card, by omega⟩, ?_, ?_⟩
  · intro hpos
    dsimp only at hpos ⊢
    exact (hs_down ⟨s.card - 1, by omega⟩).mpr (by dsimp; omega)
  · intro hlt
    dsimp only at hlt ⊢
    have hnotlt : ¬ p ⟨s.card, hlt⟩ < x := by
      rw [hs_down]; simp
    have hne : p ⟨s.card, hlt⟩ ≠ x := by
      intro heq
      exact hx (Finset.mem_image.mpr ⟨⟨s.card, hlt⟩, Finset.mem_univ _, heq⟩)
    exact lt_of_le_of_ne (le_of_not_gt hnotlt) hne.symm

/-- Locality Lemma (Lemma 1 of arXiv:2609.24936v1): if `q` lies in gap `i` of `P`,
then every voter `v` strictly closer to `q` than to every point of `P` also lies in gap `i`. -/
lemma inGap_of_closer {k : ℕ} {p : Fin k → ℝ} {i : Fin (k + 1)} {q v : ℝ}
    (hq : inGap p i q) (hclose : ∀ x ∈ Finset.univ.image p, |v - q| < |v - x|) :
    inGap p i v := by
  constructor
  · intro hpos
    set a := p ⟨i.val - 1, by omega⟩
    have haq : a < q := hq.1 hpos
    have hlt : |v - q| < |v - a| := hclose a (Finset.mem_image_of_mem p (Finset.mem_univ _))
    by_contra hle
    push Not at hle
    have h1 : |v - a| = a - v := by rw [abs_of_nonpos (by linarith)]; ring
    have h2 : |v - q| = q - v := by rw [abs_of_nonpos (by linarith)]; ring
    linarith
  · intro hlt_k
    set b := p ⟨i.val, hlt_k⟩
    have hqb : q < b := hq.2 hlt_k
    have hlt : |v - q| < |v - b| := hclose b (Finset.mem_image_of_mem p (Finset.mem_univ _))
    by_contra hle
    push Not at hle
    have h1 : |v - b| = v - b := abs_of_nonneg (by linarith)
    have h2 : |v - q| = v - q := abs_of_nonneg (by linarith)
    linarith

/-! ### Part 1: Upper Bound `k*(ℓ) ≤ 2ℓ - 1` (Theorem 4.1 & Lemma 8 of arXiv:2609.24936v1) -/

open scoped Classical in
/-- Balanced placement above a strict lower bound `lb`: for any `k, B : ℕ` and any multiset
`V` strictly above `lb` with `|V| ≤ (k + 1) * B + k`, there exist `k` strictly increasing
points `p 0 < ... < p (k - 1)` above `lb` such that every gap holds at most `B` voters. -/
lemma exists_balanced_placement_above :
    ∀ (k B : ℕ) (lb : ℝ) (V : Multiset ℝ),
      (∀ v ∈ V, lb < v) →
      V.card ≤ (k + 1) * B + k →
      ∃ p : Fin k → ℝ, StrictMono p ∧ (∀ j, lb < p j) ∧
        ∀ i : Fin (k + 1), (V.filter (inGap p i)).card ≤ B := by
  intro k
  induction k with
  | zero =>
    intro B lb V _ hcard
    refine ⟨Fin.elim0, fun a => Fin.elim0 a, fun j => Fin.elim0 j, fun i => ?_⟩
    have hle : (V.filter (inGap Fin.elim0 i)).card ≤ V.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    omega
  | succ k ih =>
    intro B lb V hlb hcard
    by_cases hsmall : V.card ≤ B
    · -- Place all `k + 1` points strictly to the right of `max(lb, max V)`.
      let M : ℝ := if hV : V.toFinset.Nonempty then max lb (V.toFinset.max' hV) else lb
      have hlbM : lb ≤ M := by
        dsimp [M]; split_ifs with hV
        · exact le_max_left _ _
        · exact le_rfl
      have hVM : ∀ v ∈ V, v ≤ M := by
        intro v hv
        have hne : V.toFinset.Nonempty := ⟨v, Multiset.mem_toFinset.mpr hv⟩
        dsimp [M]
        split_ifs
        exact le_trans (Finset.le_max' _ v (Multiset.mem_toFinset.mpr hv)) (le_max_right _ _)
      let p : Fin (k + 1) → ℝ := fun j => M + (j.val : ℝ) + 1
      refine ⟨p, ?_, ?_, ?_⟩
      · intro a b hab
        dsimp [p]
        have : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
        linarith
      · intro j
        dsimp [p]
        have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        linarith
      · intro i
        by_cases hi : i.val = 0
        · exact le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) hsmall
        · have hzero : V.filter (inGap p i) = 0 := by
            rw [Multiset.eq_zero_iff_forall_notMem]
            intro v hv
            rcases Multiset.mem_filter.mp hv with ⟨hvV, hgap⟩
            have h1 : p ⟨i.val - 1, by omega⟩ < v := hgap.1 (by omega)
            have h2 : v ≤ M := hVM v hvV
            dsimp [p] at h1
            have : (0 : ℝ) ≤ ((i.val - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith
          simp [hzero]
    · -- `B < V.card`: place `x` at the `B`-th order statistic (0-indexed) of `V`.
      push Not at hsmall
      let s : List ℝ := V.sort (· ≤ ·)
      have hs_len : s.length = V.card := Multiset.length_sort _
      have hs_perm : (s : Multiset ℝ) = V := Multiset.sort_eq _ _
      have hs_sorted : s.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
      have hB_lt : B < s.length := by omega
      let x : ℝ := s[B]
      have hx_mem : x ∈ V := by
        rw [← hs_perm]
        exact List.getElem_mem hB_lt
      have hlbx : lb < x := hlb x hx_mem
      -- Count elements `< x`: at most `B` because indices `B, ..., n-1` are all `≥ x`.
      have hlt_card : (V.filter (· < x)).card ≤ B := by
        rw [← hs_perm, Multiset.filter_coe, Multiset.coe_card]
        have hdrop : (s.drop B).filter (fun v => decide (v < x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro v hv
          rw [List.mem_iff_getElem] at hv
          rcases hv with ⟨j, hj, rfl⟩
          rw [List.getElem_drop]
          simp only [decide_eq_true_eq, not_lt]
          by_cases hj0 : j = 0
          · subst hj0; simp [x]
          · exact List.pairwise_iff_getElem.mp hs_sorted B (B + j) hB_lt (by
              rw [List.length_drop] at hj; omega) (by omega)
        have hsplit : s = s.take B ++ s.drop B := (List.take_append_drop B s).symm
        conv_lhs => rw [hsplit]
        rw [List.filter_append, hdrop, List.append_nil]
        calc (List.filter (fun v => decide (v < x)) (s.take B)).length
            ≤ (s.take B).length := List.length_filter_le _ _
          _ ≤ B := List.length_take_le B s
      -- Count elements `≤ x`: at least `B + 1` because indices `0, ..., B` are all `≤ x`.
      have hle_card : B + 1 ≤ (V.filter (· ≤ x)).card := by
        rw [← hs_perm, Multiset.filter_coe, Multiset.coe_card]
        have htake : (s.take (B + 1)).filter (fun v => decide (v ≤ x)) = s.take (B + 1) := by
          rw [List.filter_eq_self]
          intro v hv
          rw [List.mem_iff_getElem] at hv
          rcases hv with ⟨j, hj, rfl⟩
          rw [List.getElem_take]
          simp only [decide_eq_true_eq]
          have hj_lt : j < B + 1 := by rw [List.length_take] at hj; omega
          by_cases hjeq : j = B
          · subst hjeq; exact le_rfl
          · exact List.pairwise_iff_getElem.mp hs_sorted j B (by omega) hB_lt (by omega)
        have hsplit : s = s.take (B + 1) ++ s.drop (B + 1) := (List.take_append_drop (B + 1) s).symm
        conv_rhs => rw [hsplit]
        rw [List.filter_append, List.length_append, htake, List.length_take]
        omega
      -- Remaining voters strictly above `x`.
      let Vgt : Multiset ℝ := V.filter (x < ·)
      have hVgt_sum : (V.filter (· ≤ x)).card + Vgt.card = V.card := by
        have hconv : Vgt = V.filter (fun v => ¬ v ≤ x) := by
          dsimp [Vgt]
          apply Multiset.filter_congr
          intro v _
          exact not_le.symm
        rw [hconv]
        have hadd := congrArg Multiset.card (Multiset.filter_add_not (· ≤ x) V)
        simpa [Multiset.card_add] using hadd
      have hVgt_card : Vgt.card ≤ (k + 1) * B + k := by
        have hmul : (k + 1 + 1) * B + (k + 1) = (k + 1) * B + k + (B + 1) := by ring
        omega
      have hVgt_lb : ∀ v ∈ Vgt, x < v := fun v hv => (Multiset.mem_filter.mp hv).2
      rcases ih B x Vgt hVgt_lb hVgt_card with ⟨p', hp'_mono, hp'_gt, hp'_gaps⟩
      let p : Fin (k + 1) → ℝ := Fin.cons x p'
      refine ⟨p, ?_, ?_, ?_⟩
      · intro a b hab
        revert hab
        refine Fin.cases ?_ (fun a' => ?_) a
        · refine Fin.cases ?_ (fun b' => ?_) b
          · intro hab; exact absurd hab (lt_irrefl _)
          · intro _; exact hp'_gt b'
        · refine Fin.cases ?_ (fun b' => ?_) b
          · intro hab; exact absurd hab (Fin.not_lt_zero _)
          · intro hab; exact hp'_mono (Fin.succ_lt_succ_iff.mp hab)
      · intro j
        refine Fin.cases hlbx (fun j' => lt_trans hlbx (hp'_gt j')) j
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · -- Gap 0: `v < p 0 = x`.
          have hsub : V.filter (inGap p 0) ≤ V.filter (· < x) := by
            rw [Multiset.le_iff_count]
            intro v
            rw [Multiset.count_filter, Multiset.count_filter]
            split_ifs with hv hlt
            · exact le_rfl
            · exact absurd (hv.2 (Nat.zero_lt_succ k)) hlt
            · exact Nat.zero_le _
            · exact le_rfl
          exact le_trans (Multiset.card_le_card hsub) hlt_card
        · -- Gap `i'.succ`: every `v` in this gap satisfies `x < v` and `inGap p' i' v`.
          have hsub : V.filter (inGap p i'.succ) ≤ Vgt.filter (inGap p' i') := by
            dsimp [Vgt]
            rw [Multiset.filter_filter, Multiset.le_iff_count]
            intro v
            rw [Multiset.count_filter, Multiset.count_filter]
            split_ifs with hv hboth
            · exact le_rfl
            · exfalso
              have hxv : x < v := by
                have h1 := hv.1 (Nat.zero_lt_succ i'.val)
                by_cases hi0 : i'.val = 0
                · have hidx : (⟨i'.succ.val - 1, by omega⟩ : Fin (k + 1)) = 0 := by
                    ext; simp [hi0]
                  rw [hidx] at h1
                  exact h1
                · have h2 : x < p' ⟨i'.val - 1, by omega⟩ := hp'_gt _
                  have hidx : (⟨i'.succ.val - 1, by omega⟩ : Fin (k + 1)) =
                      Fin.succ ⟨i'.val - 1, by omega⟩ := by
                    ext; simp; omega
                  rw [hidx] at h1
                  exact lt_trans h2 h1
              have hv' : inGap p' i' v := by
                constructor
                · intro hpos
                  have h1 := hv.1 (Nat.zero_lt_succ i'.val)
                  have hidx : (⟨i'.succ.val - 1, by omega⟩ : Fin (k + 1)) =
                      Fin.succ ⟨i'.val - 1, by omega⟩ := by
                    ext; simp; omega
                  rw [hidx] at h1
                  exact h1
                · intro hlt_k
                  exact hv.2 (Nat.succ_lt_succ hlt_k)
              exact hboth ⟨hv', hxv⟩
            · exact Nat.zero_le _
            · exact le_rfl
          exact le_trans (Multiset.card_le_card hsub) (hp'_gaps i')

open scoped Classical in
/-- Theorem 4.1 of arXiv:2609.24936v1: `k = 2ℓ - 1` facilities always suffice for `P`
to win every finite multiset `V ⊂ ℝ` against `ℓ` facilities (`k*(ℓ) ≤ 2ℓ - 1`). -/
theorem universalWin_two_mul_sub_one (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    UniversalWin (2 * ℓ - 1) ℓ := by
  intro V
  let k := 2 * ℓ - 1
  let B := V.card / (2 * ℓ)
  have hk_pos : 1 ≤ k := by omega
  have hcard_bound : V.card ≤ (k + 1) * B + k := by
    have hdiv := Nat.div_add_mod V.card (2 * ℓ)
    have hmod : V.card % (2 * ℓ) < 2 * ℓ := Nat.mod_lt _ (by omega)
    have hk1 : k + 1 = 2 * ℓ := by omega
    rw [hk1]
    dsimp only [B, k]
    omega
  let lb : ℝ := if hV : V.toFinset.Nonempty then V.toFinset.min' hV - 1 else 0
  have hlb : ∀ v ∈ V, lb < v := by
    intro v hv
    have hne : V.toFinset.Nonempty := ⟨v, Multiset.mem_toFinset.mpr hv⟩
    dsimp [lb]
    split_ifs
    have := Finset.min'_le _ v (Multiset.mem_toFinset.mpr hv)
    linarith
  rcases exists_balanced_placement_above k B lb V hlb hcard_bound with ⟨p, hp_mono, -, hp_gaps⟩
  let P : Finset ℝ := Finset.univ.image p
  have hP_card : P.card = k := by
    rw [Finset.card_image_of_injective _ hp_mono.injective, Finset.card_fin]
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨P, hP_ne, hP_card, fun Q hQ hQ_card => ?_⟩
  rw [votersWonByP_ge_half_iff]
  -- Every point `q ∈ Q` strictly wins at most `B` voters (by Locality).
  have hsingle : ∀ q : ℝ, (V.filter (fun v => ∀ x ∈ P, |v - q| < |v - x|)).card ≤ B := by
    intro q
    by_cases hqP : q ∈ P
    · have hzero : V.filter (fun v => ∀ x ∈ P, |v - q| < |v - x|) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro v hv
        exact lt_irrefl _ ((Multiset.mem_filter.mp hv).2 q hqP)
      simp [hzero]
    · rcases exists_inGap_of_not_mem hp_mono hqP with ⟨i, hi⟩
      have hsub : V.filter (fun v => ∀ x ∈ P, |v - q| < |v - x|) ≤ V.filter (inGap p i) := by
        rw [Multiset.le_iff_count]
        intro v
        rw [Multiset.count_filter, Multiset.count_filter]
        split_ifs with hv hvgap
        · exact le_rfl
        · exact absurd (inGap_of_closer hi hv) hvgap
        · exact Nat.zero_le _
        · exact le_rfl
      exact le_trans (Multiset.card_le_card hsub) (hp_gaps i)
  have hQ_le : (votersWonByQ V P Q hP_ne hQ).card ≤ ℓ * B := by
    calc (votersWonByQ V P Q hP_ne hQ).card
        ≤ ∑ q ∈ Q, (V.filter (fun v => ∀ x ∈ P, |v - q| < |v - x|)).card :=
          card_votersWonByQ_le_sum V P Q hP_ne hQ
      _ ≤ ∑ _q ∈ Q, B := Finset.sum_le_sum (fun q _ => hsingle q)
      _ = ℓ * B := by rw [Finset.sum_const, smul_eq_mul, hQ_card]
  have h2lB : 2 * (ℓ * B) ≤ V.card := by
    have : 2 * (ℓ * B) = 2 * ℓ * (V.card / (2 * ℓ)) := by ring
    rw [this]
    exact Nat.mul_div_le V.card (2 * ℓ)
  omega

theorem facilityAdvantage_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    facilityAdvantage ℓ ≤ 2 * ℓ - 1 :=
  Nat.sInf_le ⟨by omega, universalWin_two_mul_sub_one ℓ hℓ⟩

/-! ### Part 2: Lower Bound `k*(ℓ) ≥ 2ℓ - 1` for All `ℓ ≥ 2` (Disproof of Conjecture 1) -/

/-- A finite set `S ⊂ ℝ` is doubling if all elements are positive and every two elements
differ by a factor of at least `2`. -/
def IsDoubling (S : Finset ℝ) : Prop :=
  (∀ x ∈ S, 0 < x) ∧ (∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x ≤ y)

/-- Our unweighted counterexample family `expV m = {2^0, 2^1, ..., 2^(m-1)} ⊂ ℝ`. -/
noncomputable def expV (m : ℕ) : Finset ℝ :=
  (Finset.range m).image (fun r => (2 : ℝ) ^ r)

lemma expV_card (m : ℕ) : (expV m).card = m := by
  unfold expV
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have hmono : StrictMono (fun r : ℕ => (2 : ℝ) ^ r) :=
    fun _ _ h => pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h
  exact hmono.injective hab

lemma expV_isDoubling (m : ℕ) : IsDoubling (expV m) := by
  constructor
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, -, rfl⟩
    positivity
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨r₁, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨r₂, -, rfl⟩
    have hr : r₁ < r₂ := by
      by_contra hge; push Not at hge
      have : (2 : ℝ) ^ r₂ ≤ (2 : ℝ) ^ r₁ := pow_le_pow_right₀ (by norm_num) hge
      linarith
    have hstep : r₁ + 1 ≤ r₂ := hr
    calc 2 * (2 : ℝ) ^ r₁ = (2 : ℝ) ^ (r₁ + 1) := by rw [pow_succ']
      _ ≤ (2 : ℝ) ^ r₂ := pow_le_pow_right₀ (by norm_num) hstep

open scoped Classical in
/-- Key single-gap capture lemma for a doubling voter set `S`:
- In either outer gap (`i = 0` or `i = k`), a single point `q ∈ gap i` wins ALL voters in `S ∩ gap i`.
- In every inner gap (`0 < i < k`), a single point `q ∈ gap i` wins at least `|S ∩ gap i| - 1` voters. -/
lemma exists_gap_response {k : ℕ} (hk : 1 ≤ k) {p : Fin k → ℝ} (hp : StrictMono p)
    {S : Finset ℝ} (hS : IsDoubling S) (i : Fin (k + 1)) :
    ∃ q : ℝ, inGap p i q ∧
      (if i.val = 0 ∨ i.val = k then (S.filter (inGap p i)).card else (S.filter (inGap p i)).card - 1) ≤
        ((S.filter (inGap p i)).filter (fun v => ∀ x ∈ Finset.univ.image p, |v - q| < |v - x|)).card := by
  set Si : Finset ℝ := S.filter (inGap p i)
  by_cases h0 : i.val = 0
  · -- Left outer gap `(-∞, p 0)`
    have hcond : i.val = 0 ∨ i.val = k := Or.inl h0
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    by_cases hne : Si.Nonempty
    · let b := Si.max' hne
      have hb_mem : b ∈ S.filter (inGap p i) := Finset.max'_mem Si hne
      have hb_lt : b < p ⟨0, by omega⟩ := by
        have h := (Finset.mem_filter.mp hb_mem).2.2 (by omega)
        have hi0 : (⟨i.val, by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext h0
        rwa [hi0] at h
      refine ⟨(b + p ⟨0, by omega⟩) / 2, ?_, ?_⟩
      · constructor
        · intro hpos; omega
        · intro hlt
          have hi0 : (⟨i.val, hlt⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi0]; linarith
      · refine Finset.card_le_card fun v hv => ?_
        rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
        refine ⟨hv, fun x hx => ?_⟩
        have hvb : v ≤ b := Finset.le_max' Si v hv
        rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
        have hp0j : p ⟨0, by omega⟩ ≤ p j :=
          hp.monotone (show (⟨0, by omega⟩ : Fin k) ≤ j by simp only [Fin.le_def]; omega)
        have h1 : |v - (b + p ⟨0, by omega⟩) / 2| = (b + p ⟨0, by omega⟩) / 2 - v := by
          rw [abs_of_nonpos (by linarith)]; ring
        have h2 : |v - p j| = p j - v := by
          rw [abs_of_nonpos (by linarith)]; ring
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨p ⟨0, by omega⟩ - 1, ?_, ?_⟩
      · constructor
        · intro hpos; omega
        · intro hlt
          have hi0 : (⟨i.val, hlt⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi0]; linarith
      · simp [hne]
  · by_cases hk_eq : i.val = k
    · -- Right outer gap `(p (k - 1), +∞)`
      have hcond : i.val = 0 ∨ i.val = k := Or.inr hk_eq
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      by_cases hne : Si.Nonempty
      · let a := Si.min' hne
        have ha_mem : a ∈ S.filter (inGap p i) := Finset.min'_mem Si hne
        have ha_gt : p ⟨k - 1, by omega⟩ < a := by
          have h := (Finset.mem_filter.mp ha_mem).2.1 (by omega)
          have hik : (⟨i.val - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hik] at h
        refine ⟨(p ⟨k - 1, by omega⟩ + a) / 2, ?_, ?_⟩
        · constructor
          · intro hpos
            have hik : (⟨i.val - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hik]; linarith
          · intro hlt; omega
        · refine Finset.card_le_card fun v hv => ?_
          rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
          refine ⟨hv, fun x hx => ?_⟩
          have hav : a ≤ v := Finset.min'_le Si v hv
          rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
          have hjpk : p j ≤ p ⟨k - 1, by omega⟩ :=
            hp.monotone (show j ≤ ⟨k - 1, by omega⟩ by simp only [Fin.le_def]; omega)
          have h1 : |v - (p ⟨k - 1, by omega⟩ + a) / 2| = v - (p ⟨k - 1, by omega⟩ + a) / 2 :=
            abs_of_nonneg (by linarith)
          have h2 : |v - p j| = v - p j := abs_of_nonneg (by linarith)
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨p ⟨k - 1, by omega⟩ + 1, ?_, ?_⟩
        · constructor
          · intro hpos
            have hik : (⟨i.val - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hik]; linarith
          · intro hlt; omega
        · simp [hne]
    · -- Inner gap `(p (i - 1), p i)` where `0 < i < k`
      have hcond : ¬ (i.val = 0 ∨ i.val = k) := by tauto
      rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      have hi_pos : 0 < i.val := by omega
      have hi_lt : i.val < k := by omega
      let pL := p ⟨i.val - 1, by omega⟩
      let pR := p ⟨i.val, hi_lt⟩
      have hpLR : pL < pR := hp (show (⟨i.val - 1, by omega⟩ : Fin k) < ⟨i.val, hi_lt⟩ by
        simp only [Fin.lt_def]; omega)
      by_cases hcard2 : 2 ≤ Si.card
      · have hne : Si.Nonempty := Finset.card_pos.mp (by omega)
        let d := Si.max' hne
        have hd_mem : d ∈ Si := Finset.max'_mem Si hne
        let Si' := Si.erase d
        have hSi'_card : Si'.card = Si.card - 1 := Finset.card_erase_of_mem hd_mem
        have hSi'_ne : Si'.Nonempty := Finset.card_pos.mp (by omega)
        let a := Si'.min' hSi'_ne
        let b := Si'.max' hSi'_ne
        have ha_Si' : a ∈ Si' := Finset.min'_mem Si' hSi'_ne
        have hb_Si' : b ∈ Si' := Finset.max'_mem Si' hSi'_ne
        have ha_Si : a ∈ S.filter (inGap p i) := Finset.mem_of_mem_erase ha_Si'
        have hb_Si : b ∈ S.filter (inGap p i) := Finset.mem_of_mem_erase hb_Si'
        have hd_Si : d ∈ S.filter (inGap p i) := hd_mem
        have ha_S : a ∈ S := (Finset.mem_filter.mp ha_Si).1
        have hb_S : b ∈ S := (Finset.mem_filter.mp hb_Si).1
        have hd_S : d ∈ S := (Finset.mem_filter.mp hd_Si).1
        have hpLa : pL < a := (Finset.mem_filter.mp ha_Si).2.1 hi_pos
        have hdpR : d < pR := (Finset.mem_filter.mp hd_Si).2.2 hi_lt
        have hbd : b < d := lt_of_le_of_ne (Finset.le_max' Si b hb_Si)
          (Finset.ne_of_mem_erase hb_Si')
        have hab : a ≤ b := Finset.min'_le Si' b hb_Si'
        have ha_pos : 0 < a := hS.1 a ha_S
        have h2bd : 2 * b ≤ d := hS.2 b hb_S d hd_S hbd
        -- Set `q = (max(pL, 2b - pR) + min(pR, 2a - pL)) / 2`.
        let L := max pL (2 * b - pR)
        let R := min pR (2 * a - pL)
        have hLR : L < R := by
          dsimp [L, R]
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          exact ⟨⟨hpLR, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        let q := (L + R) / 2
        have hpLq : pL < q := by
          have : pL ≤ L := le_max_left _ _
          dsimp [q]; linarith
        have hqpR : q < pR := by
          have : R ≤ pR := min_le_left _ _
          dsimp [q]; linarith
        have h2bq : 2 * b - pR < q := by
          have : 2 * b - pR ≤ L := le_max_right _ _
          dsimp [q]; linarith
        have hq2a : q < 2 * a - pL := by
          have : R ≤ 2 * a - pL := min_le_right _ _
          dsimp [q]; linarith
        refine ⟨q, ⟨fun _ => hpLq, fun _ => hqpR⟩, ?_⟩
        -- Every `v ∈ Si'` is strictly closer to `q` than to every `x ∈ P`.
        rw [← hSi'_card]
        refine Finset.card_le_card fun v hv => ?_
        rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
        refine ⟨Finset.mem_of_mem_erase hv, fun x hx => ?_⟩
        have hav : a ≤ v := Finset.min'_le Si' v hv
        have hvb : v ≤ b := Finset.le_max' Si' v hv
        rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
        by_cases hji : j.val < i.val
        · have hxpL : p j ≤ pL := hp.monotone (show j ≤ ⟨i.val - 1, by omega⟩ by
            simp only [Fin.le_def]; omega)
          have hx_abs : |v - p j| = v - p j := abs_of_nonneg (by linarith)
          rw [hx_abs, abs_lt]
          constructor <;> linarith
        · have hpRx : pR ≤ p j := hp.monotone (show ⟨i.val, hi_lt⟩ ≤ j by
            simp only [Fin.le_def]; omega)
          have hx_abs : |v - p j| = p j - v := by
            rw [abs_of_nonpos (by linarith)]; ring
          rw [hx_abs, abs_lt]
          constructor <;> linarith
      · -- `Si.card ≤ 1`, so `Si.card - 1 = 0`; any midpoint in `(pL, pR)` suffices.
        refine ⟨(pL + pR) / 2, ⟨fun _ => by linarith, fun _ => by linarith⟩, ?_⟩
        omega

/-- Cyclic-shift averaging lemma: for any `f : Fin N → ℕ` and `ℓ ≤ N` with `0 < N`, there is a
subset `T ⊆ Fin N` of size `ℓ` whose sum is at least `(ℓ / N)` of the total sum. -/
lemma exists_finset_card_sum_ge {N ℓ : ℕ} (hℓ_le : ℓ ≤ N) (hN : 0 < N) (f : Fin N → ℕ) :
    ∃ T : Finset (Fin N), T.card = ℓ ∧ ℓ * (∑ i : Fin N, f i) ≤ N * (∑ i ∈ T, f i) := by
  have : NeZero N := ⟨by omega⟩
  let shift (s : Fin N) : Finset (Fin N) :=
    (Finset.univ : Finset (Fin ℓ)).image (fun j => s + ⟨j.val, lt_of_lt_of_le j.isLt hℓ_le⟩)
  have hshift_card : ∀ s : Fin N, (shift s).card = ℓ := by
    intro s
    rw [Finset.card_image_of_injective, Finset.card_fin]
    intro a b hab
    have h1 : (⟨a.val, lt_of_lt_of_le a.isLt hℓ_le⟩ : Fin N) =
        ⟨b.val, lt_of_lt_of_le b.isLt hℓ_le⟩ := add_left_cancel hab
    exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h1)
  have hdouble : ∑ s : Fin N, ∑ i ∈ shift s, f i = ℓ * ∑ i : Fin N, f i := by
    calc ∑ s : Fin N, ∑ i ∈ shift s, f i
        = ∑ s : Fin N, ∑ j : Fin ℓ, f (s + ⟨j.val, lt_of_lt_of_le j.isLt hℓ_le⟩) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_image]
          intro a _ b _ hab
          have h1 : (⟨a.val, lt_of_lt_of_le a.isLt hℓ_le⟩ : Fin N) =
              ⟨b.val, lt_of_lt_of_le b.isLt hℓ_le⟩ := add_left_cancel hab
          exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) h1)
      _ = ∑ j : Fin ℓ, ∑ s : Fin N, f (s + ⟨j.val, lt_of_lt_of_le j.isLt hℓ_le⟩) :=
          Finset.sum_comm
      _ = ∑ _j : Fin ℓ, ∑ i : Fin N, f i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact Fintype.sum_equiv (Equiv.addRight ⟨j.val, lt_of_lt_of_le j.isLt hℓ_le⟩) _ _
            (fun _ => rfl)
      _ = ℓ * ∑ i : Fin N, f i := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  by_contra hnone
  push Not at hnone
  have hstrict : ∑ s : Fin N, (N * ∑ i ∈ shift s, f i) <
      ∑ _s : Fin N, (ℓ * ∑ i : Fin N, f i) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (fun s _ => hnone (shift s) (hshift_card s))
  rw [← Finset.mul_sum, hdouble, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hstrict
  exact lt_irrefl _ hstrict

open scoped Classical in
/-- Main Lower Bound Theorem: for every `ℓ ≥ 2`, the unweighted powers-of-two instance
`expV (8 * ℓ ^ 2 - 10 * ℓ + 1)` defeats EVERY placement `P` of size `1 ≤ k ≤ 2 * ℓ - 2`,
even under the stronger requirement that `Q` be disjoint from `P`. -/
theorem expV_defeats (ℓ k : ℕ) (hℓ : 2 ≤ ℓ) (hk_pos : 1 ≤ k) (hk_le : k ≤ 2 * ℓ - 2) :
    ¬ PlayerPWinsDisjoint k ℓ (expV (8 * ℓ ^ 2 - 10 * ℓ + 1)).val := by
  set m := 8 * ℓ ^ 2 - 10 * ℓ + 1
  set S := expV m
  have hm_card : S.card = m := expV_card m
  have hS_dbl : IsDoubling S := expV_isDoubling m
  have hmz : (m : ℤ) = 8 * (ℓ : ℤ) ^ 2 - 10 * (ℓ : ℤ) + 1 := by
    have h10 : 10 * ℓ ≤ 8 * ℓ ^ 2 := by nlinarith
    have hsq : ((ℓ ^ 2 : ℕ) : ℤ) = (ℓ : ℤ) ^ 2 := by push_cast; rfl
    dsimp [m]
    omega
  rintro ⟨P, hP_ne, hP_card, hP_win⟩
  -- Order `P` strictly increasingly as `p : Fin k → ℝ`.
  let p : Fin k → ℝ := P.orderEmbOfFin hP_card
  have hp_mono : StrictMono p := (P.orderEmbOfFin hP_card).strictMono
  have hp_img : Finset.univ.image p = P := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact P.orderEmbOfFin_mem hP_card j
    · intro hx
      have : x ∈ Set.range (P.orderEmbOfFin hP_card) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact this
  -- Choose one optimal response point `q i` in each of the `k + 1` gaps.
  have hchoose := fun i : Fin (k + 1) => exists_gap_response hk_pos hp_mono hS_dbl i
  choose q hq_gap hq_bound using hchoose
  have hq_inj : Function.Injective q := by
    intro i j hij
    by_contra hne
    exact inGap_disjoint hp_mono hne ⟨hq_gap i, hij ▸ hq_gap j⟩
  have hq_not_P : ∀ i : Fin (k + 1), q i ∉ P := fun i => by
    rw [← hp_img]; exact not_mem_of_inGap hp_mono (hq_gap i)
  -- Voters in gap `i` captured by `q i`.
  let W (i : Fin (k + 1)) : Finset ℝ :=
    (S.filter (inGap p i)).filter (fun v => ∀ x ∈ P, |v - q i| < |v - x|)
  have hW_disj : Pairwise (fun i j : Fin (k + 1) => Disjoint (W i) (W j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact inGap_disjoint hp_mono hij
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hvi).1).2,
       (Finset.mem_filter.mp (Finset.mem_filter.mp hvj).1).2⟩
  -- Lower bound on total captures across all `k + 1` gaps: `m ≤ (2k - 1) + ∑ i, |W i|`.
  have htotal_gaps : m ≤ k + ∑ i : Fin (k + 1), (S.filter (inGap p i)).card := by
    have hsub : S ⊆ P ∪ Finset.univ.biUnion (fun i : Fin (k + 1) => S.filter (inGap p i)) := by
      intro v hv
      rw [Finset.mem_union]
      by_cases hvP : v ∈ P
      · exact Or.inl hvP
      · right
        rw [Finset.mem_biUnion]
        rcases exists_inGap_of_not_mem hp_mono (hp_img.symm ▸ hvP) with ⟨i, hi⟩
        exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hv, hi⟩⟩
    calc m = S.card := hm_card.symm
      _ ≤ (P ∪ Finset.univ.biUnion (fun i : Fin (k + 1) => S.filter (inGap p i))).card :=
          Finset.card_le_card hsub
      _ ≤ P.card + (Finset.univ.biUnion (fun i : Fin (k + 1) => S.filter (inGap p i))).card :=
          Finset.card_union_le _ _
      _ ≤ k + ∑ i : Fin (k + 1), (S.filter (inGap p i)).card := by
          rw [hP_card]; exact Nat.add_le_add_left Finset.card_biUnion_le k
  have hsum_W : m ≤ (2 * k - 1) + ∑ i : Fin (k + 1), (W i).card := by
    have hstep : ∀ i : Fin (k + 1),
        (S.filter (inGap p i)).card ≤
          (W i).card + (if i.val = 0 ∨ i.val = k then 0 else 1) := by
      intro i
      have hb := hq_bound i
      have hWeq : (S.filter (inGap p i)).filter
          (fun v => ∀ x ∈ Finset.univ.image p, |v - q i| < |v - x|) = W i := by
        ext v
        simp only [W, Finset.mem_filter, hp_img]
      rw [hWeq] at hb
      split_ifs at hb ⊢ <;> omega
    have hsum_le := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
    rw [Finset.sum_add_distrib] at hsum_le
    have hinner : ∑ i : Fin (k + 1), (if i.val = 0 ∨ i.val = k then 0 else 1) = k - 1 := by
      have hsplit : ∑ i : Fin (k + 1), (if i.val = 0 ∨ i.val = k then 0 else 1) +
          ∑ i : Fin (k + 1), (if i.val = 0 ∨ i.val = k then 1 else 0) = k + 1 := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ i : Fin (k + 1),
            (if i.val = 0 ∨ i.val = k then 0 else 1) +
            (if i.val = 0 ∨ i.val = k then 1 else 0) = 1 := by
          intro i; split_ifs <;> omega
        rw [Finset.sum_congr rfl (fun i _ => h1 i)]
        simp
      have houter : ∑ i : Fin (k + 1), (if i.val = 0 ∨ i.val = k then 1 else 0) = 2 := by
        have h0k : (⟨0, by omega⟩ : Fin (k + 1)) ≠ ⟨k, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        have hfilt : Finset.univ.filter (fun i : Fin (k + 1) => i.val = 0 ∨ i.val = k) =
            {⟨0, by omega⟩, ⟨k, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
        rw [hfilt, Finset.card_pair h0k]
      omega
    omega
  -- Helper: any `Q` containing `T.image q` captures at least `∑ i ∈ T, (W i).card` voters.
  have hcapture_subset : ∀ (T : Finset (Fin (k + 1))) (Q : Finset ℝ) (hQ : Q.Nonempty),
      T.image q ⊆ Q → ∑ i ∈ T, (W i).card ≤ (votersWonByQ S.val P Q hP_ne hQ).card := by
    intro T Q hQ hsubQ
    have hdisjT : Set.PairwiseDisjoint (T : Set (Fin (k + 1))) W :=
      fun i _ j _ hij => hW_disj hij
    rw [← Finset.card_biUnion hdisjT]
    have hfilt_sub : T.biUnion W ⊆
        S.filter (fun v => pointDist v Q hQ < pointDist v P hP_ne) := by
      intro v hv
      rw [Finset.mem_biUnion] at hv
      rcases hv with ⟨i, hiT, hvWi⟩
      have hvSi := (Finset.mem_filter.mp hvWi).1
      have hvS := (Finset.mem_filter.mp hvSi).1
      have hv_close := (Finset.mem_filter.mp hvWi).2
      rw [Finset.mem_filter]
      refine ⟨hvS, (pointDist_lt_pointDist_iff v P Q hP_ne hQ).mpr ?_⟩
      exact ⟨q i, hsubQ (Finset.mem_image_of_mem q hiT), hv_close⟩
    have hcard_le := Finset.card_le_card hfilt_sub
    have hcard_eq : (S.filter (fun v => pointDist v Q hQ < pointDist v P hP_ne)).card =
        (votersWonByQ S.val P Q hP_ne hQ).card := rfl
    exact hcard_eq ▸ hcard_le
  -- Now construct `Q` of exact size `ℓ`, disjoint from `P`, winning `> m / 2` voters.
  by_cases hcase : ℓ ≤ k + 1
  · rcases exists_finset_card_sum_ge hcase (Nat.succ_pos k) (fun i => (W i).card) with
      ⟨T, hT_card, hT_sum⟩
    let Q : Finset ℝ := T.image q
    have hQ_card : Q.card = ℓ := by
      rw [Finset.card_image_of_injective _ hq_inj, hT_card]
    have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by omega)
    have hQ_disj : Disjoint P Q := by
      rw [Finset.disjoint_right]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hq_not_P i
    have hP_res := hP_win Q hQ_ne hQ_card hQ_disj
    rw [votersWonByP_ge_half_iff] at hP_res
    have hQ_wins : ∑ i ∈ T, (W i).card ≤ (votersWonByQ S.val P Q hP_ne hQ_ne).card :=
      hcapture_subset T Q hQ_ne subset_rfl
    have hcard_S : S.val.card = m := hm_card
    rw [hcard_S] at hP_res
    -- Key polynomial inequality: `2 * ℓ * (m - (2k - 1)) ≥ (2ℓ - 1) * m + 1 > (k + 1) * m`.
    have h2k_le : 2 * k - 1 ≤ 4 * ℓ - 5 := by omega
    have hsum_pos : m - (4 * ℓ - 5) ≤ ∑ i : Fin (k + 1), (W i).card := by omega
    have h1 : ℓ * (m - (4 * ℓ - 5)) ≤ (k + 1) * (votersWonByQ S.val P Q hP_ne hQ_ne).card := by
      calc ℓ * (m - (4 * ℓ - 5))
          ≤ ℓ * ∑ i : Fin (k + 1), (W i).card := Nat.mul_le_mul_left ℓ hsum_pos
        _ ≤ (k + 1) * ∑ i ∈ T, (W i).card := hT_sum
        _ ≤ (k + 1) * (votersWonByQ S.val P Q hP_ne hQ_ne).card :=
            Nat.mul_le_mul_left (k + 1) hQ_wins
    have h2 : (k + 1) * (2 * (votersWonByQ S.val P Q hP_ne hQ_ne).card) ≤ (k + 1) * m :=
      Nat.mul_le_mul_left (k + 1) hP_res
    -- Convert to `ℤ` so `nlinarith` closes the polynomial bound cleanly.
    have hm_ge : 4 * ℓ - 5 ≤ m := by
      have hℓz : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
      have : (4 * (ℓ : ℤ) - 5) ≤ (m : ℤ) := by nlinarith
      omega
    have h4l : 5 ≤ 4 * ℓ := by omega
    have h1z : (ℓ : ℤ) * ((m : ℤ) - (4 * (ℓ : ℤ) - 5)) ≤
        ((k : ℤ) + 1) * ((votersWonByQ S.val P Q hP_ne hQ_ne).card : ℤ) := by
      have h1z' : ((ℓ * (m - (4 * ℓ - 5)) : ℕ) : ℤ) ≤
          (((k + 1) * (votersWonByQ S.val P Q hP_ne hQ_ne).card : ℕ) : ℤ) :=
        Int.ofNat_le.mpr h1
      push_cast [hm_ge, h4l] at h1z'
      exact h1z'
    have h2z : ((k : ℤ) + 1) * (2 * ((votersWonByQ S.val P Q hP_ne hQ_ne).card : ℤ)) ≤
        ((k : ℤ) + 1) * (m : ℤ) := by exact_mod_cast h2
    have hkz : (k : ℤ) + 1 ≤ 2 * (ℓ : ℤ) - 1 := by omega
    have hℓz : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
    nlinarith
  · -- Case `k + 1 < ℓ`: include ALL `k + 1` gap points plus `ℓ - (k + 1)` fresh padding points.
    push Not at hcase
    let Q0 : Finset ℝ := Finset.univ.image q
    have hQ0_card : Q0.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
    have hU_ne : (P ∪ Q0).Nonempty := hP_ne.mono Finset.subset_union_left
    let M : ℝ := (P ∪ Q0).max' hU_ne
    let pad : Finset ℝ := (Finset.range (ℓ - (k + 1))).image (fun j : ℕ => M + (j : ℝ) + 1)
    have hpad_card : pad.card = ℓ - (k + 1) := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro a b hab
      have : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective this
    have hpad_gt : ∀ x ∈ pad, M < x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      linarith
    have hdisj_Q0_pad : Disjoint Q0 pad := by
      rw [Finset.disjoint_left]
      intro x hxQ0 hxpad
      have h1 : x ≤ M := Finset.le_max' (P ∪ Q0) x (Finset.mem_union_right P hxQ0)
      have h2 : M < x := hpad_gt x hxpad
      linarith
    have hdisj_P_pad : Disjoint P pad := by
      rw [Finset.disjoint_left]
      intro x hxP hxpad
      have h1 : x ≤ M := Finset.le_max' (P ∪ Q0) x (Finset.mem_union_left Q0 hxP)
      have h2 : M < x := hpad_gt x hxpad
      linarith
    let Q : Finset ℝ := Q0 ∪ pad
    have hQ_card : Q.card = ℓ := by
      rw [Finset.card_union_of_disjoint hdisj_Q0_pad, hQ0_card, hpad_card]; omega
    have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by omega)
    have hQ_disj : Disjoint P Q := by
      rw [Finset.disjoint_union_right]
      refine ⟨?_, hdisj_P_pad⟩
      rw [Finset.disjoint_right]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hq_not_P i
    have hP_res := hP_win Q hQ_ne hQ_card hQ_disj
    rw [votersWonByP_ge_half_iff] at hP_res
    have hQ_wins : ∑ i : Fin (k + 1), (W i).card ≤ (votersWonByQ S.val P Q hP_ne hQ_ne).card :=
      hcapture_subset Finset.univ Q hQ_ne Finset.subset_union_left
    have hcard_S : S.val.card = m := hm_card
    rw [hcard_S] at hP_res
    have hℓz : (2 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
    have hsum_z : (m : ℤ) ≤ (4 * (ℓ : ℤ) - 5) + ((votersWonByQ S.val P Q hP_ne hQ_ne).card : ℤ) := by
      have h2k_le : 2 * k - 1 ≤ 4 * ℓ - 5 := by omega
      have h4l : 5 ≤ 4 * ℓ := by omega
      have hnat : m ≤ (4 * ℓ - 5) + (votersWonByQ S.val P Q hP_ne hQ_ne).card := by omega
      have hz' : (m : ℤ) ≤ (((4 * ℓ - 5) + (votersWonByQ S.val P Q hP_ne hQ_ne).card : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hnat
      push_cast [h4l] at hz'
      exact hz'
    have hPz : 2 * ((votersWonByQ S.val P Q hP_ne hQ_ne).card : ℤ) ≤ (m : ℤ) := by
      exact_mod_cast hP_res
    nlinarith

/-! ### Main Theorems: Exact Determination of `k*(ℓ)` and Disproof of Conjecture 1 -/

/-- Exact value of the facility advantage on the line for every `ℓ ≥ 1`:
`k*(ℓ) = 2ℓ - 1`. -/
theorem facilityAdvantage_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    facilityAdvantage ℓ = 2 * ℓ - 1 := by
  apply le_antisymm (facilityAdvantage_le ℓ hℓ)
  unfold facilityAdvantage
  by_cases h1 : ℓ = 1
  · subst h1
    apply le_csInf
    · exact ⟨1, le_rfl, universalWin_two_mul_sub_one 1 le_rfl⟩
    · rintro k ⟨hk1, -⟩; exact hk1
  · have hℓ2 : 2 ≤ ℓ := by omega
    apply le_csInf
    · exact ⟨2 * ℓ - 1, by omega, universalWin_two_mul_sub_one ℓ hℓ⟩
    · rintro k ⟨hk1, hk_win⟩
      by_contra hlt
      push Not at hlt
      have hkle : k ≤ 2 * ℓ - 2 := by omega
      exact expV_defeats ℓ k hℓ2 hk1 hkle
        (playerPWins_imp_disjoint (hk_win (expV (8 * ℓ ^ 2 - 10 * ℓ + 1)).val))

/-- The exact same threshold `2ℓ - 1` holds even when voters are required to be
distinct (all multiplicity 1) and `Q` must be disjoint from `P`. -/
theorem facilityAdvantageDistinctDisjoint_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    facilityAdvantageDistinctDisjoint ℓ = 2 * ℓ - 1 := by
  have hmem : 2 * ℓ - 1 ∈ {k : ℕ | 1 ≤ k ∧ ∀ S : Finset ℝ, PlayerPWinsDisjoint k ℓ S.val} :=
    ⟨by omega, fun S => playerPWins_imp_disjoint (universalWin_two_mul_sub_one ℓ hℓ S.val)⟩
  apply le_antisymm (Nat.sInf_le hmem)
  by_cases h1 : ℓ = 1
  · subst h1
    apply le_csInf
    · exact ⟨1, hmem.1, hmem.2⟩
    · rintro k ⟨hk1, -⟩; exact hk1
  · have hℓ2 : 2 ≤ ℓ := by omega
    apply le_csInf
    · exact ⟨2 * ℓ - 1, hmem⟩
    · rintro k ⟨hk1, hk_win⟩
      by_contra hlt
      push Not at hlt
      exact expV_defeats ℓ k hℓ2 hk1 (by omega) (hk_win (expV (8 * ℓ ^ 2 - 10 * ℓ + 1)))

/-- Complete refutation of Conjecture 1 of arXiv:2609.24936v1 (`k*(ℓ) = ℓ + 1` for all `ℓ ≥ 2`):
it fails for every `ℓ ≥ 3`. -/
theorem disproof_maharaj_conjecture1_pointwise (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    facilityAdvantage ℓ ≠ ℓ + 1 := by
  rw [facilityAdvantage_eq ℓ (by omega)]
  omega

/-- Global negation of Conjecture 1 of arXiv:2609.24936v1. -/
theorem disproof_maharaj_conjecture1 :
    ¬ (∀ ℓ : ℕ, 2 ≤ ℓ → facilityAdvantage ℓ = ℓ + 1) := by
  intro h
  exact disproof_maharaj_conjecture1_pointwise 3 le_rfl (h 3 (by omega))

/-- Explicit concrete counterexample for `ℓ = 3, k = 4`: on the 43-point unweighted set
`{2^0, 2^1, ..., 2^42}`, player `P` with 4 facilities loses to player `Q` with 3 facilities
(`Γ_{4,3}(V_43) < 43 / 2`, hence `k*(3) = 5 ≠ 4`). -/
theorem concrete_counterexample_ell3 :
    ¬ PlayerPWins 4 3 (expV 43).val ∧
      (gameValue 4 3 (expV 43).val : ℝ) < ((expV 43).val.card : ℝ) / 2 := by
  have hnot : ¬ PlayerPWins 4 3 (expV 43).val := fun h =>
    expV_defeats 3 4 (by omega) (by omega) (by omega) (playerPWins_imp_disjoint h)
  refine ⟨hnot, ?_⟩
  rw [← not_le]
  intro hge
  exact hnot ((playerPWins_iff_gameValue (by omega) (by omega) (expV 43).val).mpr hge)

/-! ### Kernel-Checked Sanity Checks Against Examples from arXiv:2609.24936v1 -/

/-- Sanity check 1 (Theorem 4.1 & 4.2 of arXiv:2609.24936v1): `k*(1) = 1` and `k*(2) = 3`. -/
private theorem sanity_kStar_small :
    facilityAdvantage 1 = 1 ∧ facilityAdvantage 2 = 3 :=
  ⟨facilityAdvantage_eq 1 le_rfl, facilityAdvantage_eq 2 (by omega)⟩

open scoped Classical in
/-- Sanity check 2 (Proposition 1 of arXiv:2609.24936v1): on the uniform 4-voter instance
`U_4 = {1, 2, 3, 4}`, player `P` wins with `k = 2, ℓ = 2` via `P = {3/2, 7/2}`. -/
private theorem sanity_uniform_U4 :
    PlayerPWins 2 2 ({1, 2, 3, 4} : Multiset ℝ) := by
  set V4 : Multiset ℝ := {1, 2, 3, 4}
  let U4f : Finset ℝ := {1, 2, 3, 4}
  have hU4_val : U4f.val = V4 := by
    change (insert (1 : ℝ) (insert 2 (insert 3 ({4} : Finset ℝ)))).val =
      (1 : ℝ) ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 0
    rw [Finset.insert_val_of_notMem (by norm_num),
        Finset.insert_val_of_notMem (by norm_num),
        Finset.insert_val_of_notMem (by norm_num)]
    rfl
  let P : Finset ℝ := {3 / 2, 7 / 2}
  have hP_ne : P.Nonempty := ⟨3 / 2, by simp [P]⟩
  have hP_card : P.card = 2 := by
    rw [Finset.card_pair]; norm_num
  refine ⟨P, hP_ne, hP_card, fun Q hQ hQ_card => ?_⟩
  rw [votersWonByP_ge_half_iff]
  have hsingle : ∀ q : ℝ,
      (V4.filter (fun v => ∀ x ∈ P, |v - q| < |v - x|)).card ≤ 1 := by
    intro q
    rw [← hU4_val]
    change (U4f.filter (fun v => ∀ x ∈ P, |v - q| < |v - x|)).card ≤ 1
    rw [Finset.card_le_one]
    intro u hu v hv
    rcases Finset.mem_filter.mp hu with ⟨huU, huw⟩
    rcases Finset.mem_filter.mp hv with ⟨hvU, hvw⟩
    by_contra huv
    have hu' : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by
      simpa [U4f] using huU
    have hv' : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by
      simpa [U4f] using hvU
    have hu1 : |u - q| < |u - 3 / 2| ∧ |u - q| < |u - 7 / 2| :=
      ⟨huw (3 / 2) (by simp [P]), huw (7 / 2) (by simp [P])⟩
    have hv1 : |v - q| < |v - 3 / 2| ∧ |v - q| < |v - 7 / 2| :=
      ⟨hvw (3 / 2) (by simp [P]), hvw (7 / 2) (by simp [P])⟩
    have hub : |u - q| < 1 / 2 := by
      rcases hu' with rfl | rfl | rfl | rfl
      · exact lt_of_lt_of_eq hu1.1 (by norm_num)
      · exact lt_of_lt_of_eq hu1.1 (by norm_num)
      · exact lt_of_lt_of_eq hu1.2 (by norm_num)
      · exact lt_of_lt_of_eq hu1.2 (by norm_num)
    have hvb : |v - q| < 1 / 2 := by
      rcases hv' with rfl | rfl | rfl | rfl
      · exact lt_of_lt_of_eq hv1.1 (by norm_num)
      · exact lt_of_lt_of_eq hv1.1 (by norm_num)
      · exact lt_of_lt_of_eq hv1.2 (by norm_num)
      · exact lt_of_lt_of_eq hv1.2 (by norm_num)
    have hdist : 1 ≤ |u - v| := by
      rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl huv | norm_num
    have htri : |u - v| ≤ |u - q| + |v - q| := by
      calc |u - v| = |(u - q) - (v - q)| := by ring_nf
        _ ≤ |u - q| + |v - q| := abs_sub _ _
    linarith
  have hle2 : (votersWonByQ V4 P Q hP_ne hQ).card ≤ 2 := by
    calc (votersWonByQ V4 P Q hP_ne hQ).card
        ≤ ∑ q ∈ Q, (V4.filter (fun v => ∀ x ∈ P, |v - q| < |v - x|)).card :=
          card_votersWonByQ_le_sum V4 P Q hP_ne hQ
      _ ≤ ∑ _q ∈ Q, 1 := Finset.sum_le_sum (fun q _ => hsingle q)
      _ = 2 := by rw [Finset.sum_const, smul_eq_mul, hQ_card, mul_one]
  have hcard4 : V4.card = 4 := by decide
  omega

open scoped Classical in
/-- Sanity check 3 (Theorem 4.2 of arXiv:2609.24936v1): on the paper's 9-voter instance
`F(2) = {0, 0, 1, 2, 3, 3, 4, 5, 5}`, placing `P = {0, 3, 5}` absorbs 6 voters, so
`PlayerPWins 3 2 F(2)` holds (matching `Γ_{3,2}(F(2)) = 6 ≥ 9/2`). -/
private theorem sanity_F2_wins_3_2 :
    PlayerPWins 3 2 ({0, 0, 1, 2, 3, 3, 4, 5, 5} : Multiset ℝ) := by
  set F2 : Multiset ℝ := {0, 0, 1, 2, 3, 3, 4, 5, 5}
  let P : Finset ℝ := {0, 3, 5}
  have hP_ne : P.Nonempty := ⟨0, by simp [P]⟩
  have hP_card : P.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> norm_num
  refine ⟨P, hP_ne, hP_card, fun Q hQ _ => ?_⟩
  have habs : ∀ v ∈ P, pointDist v P hP_ne ≤ pointDist v Q hQ := by
    intro v hv
    rw [pointDist_le_pointDist_iff]
    intro q _
    exact ⟨v, hv, by simp⟩
  have h0 : pointDist 0 P hP_ne ≤ pointDist 0 Q hQ := habs 0 (by simp [P])
  have h3 : pointDist 3 P hP_ne ≤ pointDist 3 Q hQ := habs 3 (by simp [P])
  have h5 : pointDist 5 P hP_ne ≤ pointDist 5 Q hQ := habs 5 (by simp [P])
  let A : Multiset ℝ := {0, 0, 3, 3, 5, 5}
  have hAF2 : A ≤ F2 := by
    rw [Multiset.le_iff_count]
    intro v
    change Multiset.count v ((0 : ℝ) ::ₘ 0 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 0) ≤
      Multiset.count v ((0 : ℝ) ::ₘ 0 ::ₘ 1 ::ₘ 2 ::ₘ 3 ::ₘ 3 ::ₘ 4 ::ₘ 5 ::ₘ 5 ::ₘ 0)
    simp only [Multiset.count_cons, Multiset.count_zero]
    omega
  have hA_sub : A ≤ votersWonByP F2 P Q hP_ne hQ := by
    unfold votersWonByP
    rw [Multiset.le_iff_count]
    intro v
    rw [Multiset.count_filter]
    split_ifs with hv
    · exact Multiset.le_iff_count.mp hAF2 v
    · have hvA : v ∉ A := by
        intro hmem
        have hv' : v = 0 ∨ v = 3 ∨ v = 5 := by
          change v ∈ ((0 : ℝ) ::ₘ 0 ::ₘ 3 ::ₘ 3 ::ₘ 5 ::ₘ 5 ::ₘ 0) at hmem
          simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
          tauto
        rcases hv' with rfl | rfl | rfl
        · exact hv h0
        · exact hv h3
        · exact hv h5
      rw [Multiset.count_eq_zero.mpr hvA]
  have hge6 : 6 ≤ (votersWonByP F2 P Q hP_ne hQ).card := by
    have hA6 : A.card = 6 := by decide
    rw [← hA6]
    exact Multiset.card_le_card hA_sub
  have hcard9 : F2.card = 9 := by decide
  rw [hcard9]
  have hge6r : (6 : ℝ) ≤ ((votersWonByP F2 P Q hP_ne hQ).card : ℝ) := by
    exact_mod_cast hge6
  linarith

end DiscreteVoronoiLine
