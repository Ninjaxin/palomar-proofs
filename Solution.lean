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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantitative Disproof of Conjecture 24 on Cycle Ramsey Numbers with Few Colour Changes

This module disproves Conjecture 24 (Section 6) of Peter Allen, Julia Böttcher, Dennis Clemens,
Fabian Hamann, Jozef Skokan, and Anusch Taraz,
*"On Ramsey-type problems for paths and cycles with few colour changes"*,
[arXiv:2607.03243v1](https://arxiv.org/abs/2607.03243) (July 2026):

> **Conjecture 24.** For all $k, n \in \mathbb{N}$, we have $R_k^k(C_n) = n$.

Here (Definitions 6–7 of `arXiv:2607.03243v1`), for an edge-coloured graph $(G, c)$, a
*colour change* occurs at a vertex $v \in V(G)$ if $v$ is incident to edges of $G$ of different
colours, and $R_q^k(G)$ denotes the smallest $N \in \mathbb{N}$ such that every $q$-edge-colouring
of $K_N$ contains a copy of $G$ with at most $k$ colour changes.

## Main results

1. **Quantitative linear lower bound for all odd $k \ge 3$ and all $n \ge k + 1$**
   (`cycleColorChangeRamsey_odd_lower_bound`):
   Using balanced blow-ups of an explicit $1$-factorization of $K_{k+1}$, we prove
   $$R_k^k(C_n) \ge n + \left\lfloor \frac{n - 1}{k} \right\rfloor > n.$$
   In particular, for $k = 3$ (the central case of `arXiv:2607.03243v1`) and every $n \ge 4$,
   $R_3^3(C_n) \ge n + \lfloor (n - 1) / 3 \rfloor$ (`cycleColorChangeRamsey_three_lower_bound`).

2. **Exact threshold values for all odd $k \ge 3$** (`cycleColorChangeRamsey_odd_exact_base`):
   $$R_k^k(C_{k+1}) = k + 2,$$
   and in particular $R_3^3(C_4) = 5$ (`cycleColorChangeRamsey_three_four`).

3. **Disproof of Conjecture 24 and spanning colour-change lower bound**
   (`disprove_conjecture24`, `spanningCycleColorChanges_odd_ge`):
   Conjecture 24 is false, and $\kappa_k(C_n) \ge k + 1$ for every odd $k \ge 3$ and every
   $n \ge k + 1$.
-/

@[expose] public section

namespace CycleColorChangeRamsey

open Finset

section Definitions

/-- The number of colour-change vertices of a cycle `φ : Fin n → Fin N` under a `q`-edge-colouring
`c : Sym2 (Fin N) → Fin q` of `K_N`. For `n ≥ 3` and injective `φ`, this counts the vertices `φ i`
whose two incident cycle edges `{φ(i - 1), φ(i)}` and `{φ(i), φ(i + 1)}` receive different colours,
matching Definition 6 of `arXiv:2607.03243v1`. -/
def cycleColorChanges {N q n : ℕ} (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N) : ℕ :=
  (Finset.univ.filter fun i : Fin n =>
    c s(φ ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩, φ i) ≠
    c s(φ i, φ ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)).card

/-- Every `q`-edge-colouring of `K_N` contains a copy of `C_n` (an injective cycle embedding
`φ : Fin n → Fin N`) with at most `k` colour changes. -/
def HasCycleWithAtMostColorChanges (N q k n : ℕ) : Prop :=
  ∀ c : Sym2 (Fin N) → Fin q,
    ∃ φ : Fin n → Fin N, Function.Injective φ ∧ cycleColorChanges c φ ≤ k

/-- The colour-change Ramsey number `R_q^k(C_n)` (Definition 7 of `arXiv:2607.03243v1`):
the smallest `N : ℕ` such that every `q`-edge-colouring of `K_N` contains a copy of `C_n`
with at most `k` colour changes. -/
noncomputable def cycleColorChangeRamsey (q k n : ℕ) : ℕ :=
  sInf {N : ℕ | HasCycleWithAtMostColorChanges N q k n}

/-- The spanning colour-change parameter `κ_q(C_n)` (Section 6 of `arXiv:2607.03243v1`):
the smallest `k : ℕ` such that `R_q^k(C_n) = n`. -/
noncomputable def spanningCycleColorChanges (q n : ℕ) : ℕ :=
  sInf {k : ℕ | cycleColorChangeRamsey q k n = n}

end Definitions

section BasicProperties

private def cyclePrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private def cycleNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private lemma cycleNext_prev {n : ℕ} (i : Fin n) : cycleNext (cyclePrev i) = i := by
  ext
  simp only [cycleNext, cyclePrev]
  have hi : i.val < n := i.isLt
  by_cases h0 : i.val = 0
  · have h1 : (0 + n - 1) % n = n - 1 := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h0, h1, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]

private lemma cyclePrev_next {n : ℕ} (i : Fin n) : cyclePrev (cycleNext i) = i := by
  ext
  simp only [cycleNext, cyclePrev]
  have hi : i.val < n := i.isLt
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self]
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega
  · have hlt : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : i.val + 1 + n - 1 = i.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma cycleNext_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycleNext i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [cycleNext] at hval
  have hi := i.isLt
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

open scoped Classical in
/-- Verbatim agreement with Definition 6 of `arXiv:2607.03243v1`: for `n ≥ 3` and an injective
cycle `φ : Fin n → Fin N`, `cycleColorChanges c φ` equals the number of vertices `v` of the cycle
incident to two cycle edges receiving different colours under `c`. -/
theorem cycleColorChanges_eq_incident_diff {N q n : ℕ}
    (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N) (hφ : Function.Injective φ) :
    cycleColorChanges c φ =
      (Finset.univ.filter fun i : Fin n =>
        ∃ e₁ ∈ Finset.univ.image (fun j : Fin n => s(φ j, φ ⟨(j.val + 1) % n,
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩)),
        ∃ e₂ ∈ Finset.univ.image (fun j : Fin n => s(φ j, φ ⟨(j.val + 1) % n,
          Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩)),
          φ i ∈ e₁ ∧ φ i ∈ e₂ ∧ c e₁ ≠ c e₂).card := by
  unfold cycleColorChanges
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hne
    refine ⟨s(φ (cyclePrev i), φ i), ⟨cyclePrev i, ?_⟩,
      s(φ i, φ (cycleNext i)), ⟨i, rfl⟩, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, hne⟩
    show s(φ (cyclePrev i), φ (cycleNext (cyclePrev i))) = s(φ (cyclePrev i), φ i)
    rw [cycleNext_prev]
  · rintro ⟨e₁, ⟨j₁, rfl⟩, e₂, ⟨j₂, rfl⟩, hm₁, hm₂, hne⟩
    have mem_cases : ∀ j : Fin n, φ i ∈ s(φ j, φ (cycleNext j)) →
        j = i ∨ j = cyclePrev i := by
      intro j hj
      rw [Sym2.mem_iff] at hj
      rcases hj with h | h
      · exact Or.inl (hφ h.symm)
      · right
        have h1 : cycleNext j = i := hφ h.symm
        rw [← cyclePrev_next j, h1]
    have h1 := mem_cases j₁ hm₁
    have h2 := mem_cases j₂ hm₂
    have hprev_eq : s(φ (cyclePrev i), φ (cycleNext (cyclePrev i))) = s(φ (cyclePrev i), φ i) := by
      rw [cycleNext_prev]
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hne rfl).elim
    · change c s(φ j₁, φ (cycleNext j₁)) ≠ c s(φ (cyclePrev j₁), φ (cycleNext (cyclePrev j₁))) at hne
      rw [hprev_eq] at hne
      exact fun heq => hne heq.symm
    · change c s(φ (cyclePrev j₂), φ (cycleNext (cyclePrev j₂))) ≠ c s(φ j₂, φ (cycleNext j₂)) at hne
      rw [hprev_eq] at hne
      exact hne
    · exact (hne rfl).elim

private lemma hasCycleWithAtMostColorChanges_mono_N {N₁ N₂ q k n : ℕ} (hN : N₁ ≤ N₂)
    (h : HasCycleWithAtMostColorChanges N₁ q k n) :
    HasCycleWithAtMostColorChanges N₂ q k n := by
  intro c
  let emb : Fin N₁ → Fin N₂ := Fin.castLE hN
  have hemb : Function.Injective emb := Fin.castLE_injective hN
  let c' : Sym2 (Fin N₁) → Fin q := fun e => c (Sym2.map emb e)
  obtain ⟨φ, hφ, hch⟩ := h c'
  refine ⟨emb ∘ φ, hemb.comp hφ, ?_⟩
  have heq : cycleColorChanges c (emb ∘ φ) = cycleColorChanges c' φ := rfl
  rw [heq]
  exact hch

private lemma hasCycleWithAtMostColorChanges_mono_k {N q k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂)
    (h : HasCycleWithAtMostColorChanges N q k₁ n) :
    HasCycleWithAtMostColorChanges N q k₂ n := by
  intro c
  obtain ⟨φ, hφ, hch⟩ := h c
  exact ⟨φ, hφ, le_trans hch hk⟩

/-- Classical multicolor Ramsey theorem for cliques: for any `q ≥ 1` and tuple `m : Fin q → ℕ`,
there exists `R : ℕ` such that every `q`-edge-colouring of `K_R` contains a monochromatic clique
of size `m col` in some colour `col : Fin q`. -/
private lemma multicolor_ramsey_clique {q : ℕ} (hq : 1 ≤ q) :
    ∀ S : ℕ, ∀ m : Fin q → ℕ, (∑ col : Fin q, m col) ≤ S →
      ∃ R : ℕ, ∀ c : Sym2 (Fin R) → Fin q,
        ∃ col : Fin q, ∃ T : Finset (Fin R), T.card = m col ∧
          ∀ u ∈ T, ∀ v ∈ T, u ≠ v → c s(u, v) = col := by
  intro S
  induction S with
  | zero =>
    intro m hm
    refine ⟨0, fun _ => ⟨⟨0, hq⟩, ∅, ?_, by simp⟩⟩
    have h0 : m ⟨0, hq⟩ = 0 := by
      have hle : m ⟨0, hq⟩ ≤ ∑ col : Fin q, m col :=
        Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hq⟩ : Fin q))
      omega
    simp [h0]
  | succ S ih =>
    intro m hm
    by_cases hzero : ∃ col : Fin q, m col = 0
    · obtain ⟨col, hcol⟩ := hzero
      exact ⟨0, fun _ => ⟨col, ∅, by simp [hcol], by simp⟩⟩
    · push Not at hzero
      have hpos : ∀ col : Fin q, 1 ≤ m col := fun col => Nat.pos_of_ne_zero (hzero col)
      have hstep : ∀ col : Fin q, ∃ R_col : ℕ, ∀ c : Sym2 (Fin R_col) → Fin q,
          ∃ col' : Fin q, ∃ T : Finset (Fin R_col),
            T.card = (if col' = col then m col' - 1 else m col') ∧
            ∀ u ∈ T, ∀ v ∈ T, u ≠ v → c s(u, v) = col' := by
        intro col
        let m' : Fin q → ℕ := fun col' => if col' = col then m col' - 1 else m col'
        have hm' : (∑ col' : Fin q, m' col') ≤ S := by
          have hsum : (∑ col' : Fin q, m' col') + 1 = ∑ col' : Fin q, m col' := by
            have h1 := Finset.add_sum_erase Finset.univ m' (Finset.mem_univ col)
            have h2 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ col)
            have heq : ∑ x ∈ Finset.univ.erase col, m' x = ∑ x ∈ Finset.univ.erase col, m x := by
              refine Finset.sum_congr rfl fun x hx => ?_
              simp [m', Finset.ne_of_mem_erase hx]
            have hmc : m' col + 1 = m col := by
              simp only [m', ↓reduceIte]
              have := hpos col
              omega
            omega
          omega
        exact ih m' hm'
      choose R_col hR_col using hstep
      let R := 1 + ∑ col : Fin q, R_col col
      refine ⟨R, fun c => ?_⟩
      let v0 : Fin R := ⟨0, by omega⟩
      let rest : Finset (Fin R) := Finset.univ.erase v0
      have hrest_card : rest.card = ∑ col : Fin q, R_col col := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
        omega
      let part : Fin q → Finset (Fin R) := fun col => rest.filter (fun u => c s(v0, u) = col)
      have hsum_part : ∑ col : Fin q, (part col).card = rest.card := by
        have hbi := Finset.card_eq_sum_card_fiberwise (s := rest) (t := Finset.univ)
          (f := fun u => c s(v0, u)) (fun _ _ => Finset.mem_univ _)
        exact hbi.symm
      have hex_col : ∃ col0 : Fin q, R_col col0 ≤ (part col0).card := by
        by_contra hall
        push Not at hall
        have hlt : ∑ col : Fin q, (part col).card < ∑ col : Fin q, R_col col :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩)
            fun col _ => hall col
        omega
      obtain ⟨col0, hcard0⟩ := hex_col
      obtain ⟨sub, hsub_ss, hsub_card⟩ := Finset.exists_subset_card_eq hcard0
      let emb : Fin (R_col col0) ≃ sub :=
        (Fintype.equivFinOfCardEq (by simp [hsub_card])).symm
      let embV : Fin (R_col col0) → Fin R := fun x => (emb x).val
      have hembV : Function.Injective embV := Subtype.val_injective.comp emb.injective
      let c' : Sym2 (Fin (R_col col0)) → Fin q := fun e => c (Sym2.map embV e)
      obtain ⟨col', T', hT'card, hT'mono⟩ := hR_col col0 c'
      by_cases hcc : col' = col0
      · subst hcc
        refine ⟨col', insert v0 (T'.image embV), ?_, ?_⟩
        · have hv0_not : v0 ∉ T'.image embV := by
            intro hmem
            obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
            have hx_part : embV x ∈ part col' := hsub_ss (emb x).property
            have hx_rest : embV x ∈ rest := (Finset.mem_filter.mp hx_part).1
            exact (Finset.mem_erase.mp hx_rest).1 hx
          rw [Finset.card_insert_of_notMem hv0_not, Finset.card_image_of_injective _ hembV,
            hT'card]
          simp only [↓reduceIte]
          have := hpos col'
          omega
        · intro u hu v hv huv
          rw [Finset.mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact (huv rfl).elim
          · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
            exact (Finset.mem_filter.mp (hsub_ss (emb y).property)).2
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
            rw [Sym2.eq_swap]
            exact (Finset.mem_filter.mp (hsub_ss (emb x).property)).2
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
            exact hT'mono x hx y hy (fun hxy => huv (congrArg embV hxy))
      · refine ⟨col', T'.image embV, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ hembV, hT'card]
          simp [hcc]
        · intro u hu v hv huv
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
          exact hT'mono x hx y hy (fun hxy => huv (congrArg embV hxy))

/-- For all `q ≥ 1`, `k : ℕ`, and `n : ℕ`, there exists `N : ℕ` such that every `q`-edge-colouring
of `K_N` contains a copy of `C_n` with at most `k` colour changes (indeed with `0` colour changes).
This guarantees that the `sInf` defining `cycleColorChangeRamsey q k n` is taken over a nonempty
set. -/
theorem hasCycleWithAtMostColorChanges_exists {q k n : ℕ} (hq : 1 ≤ q) :
    ∃ N : ℕ, HasCycleWithAtMostColorChanges N q k n := by
  obtain ⟨R, hR⟩ := multicolor_ramsey_clique hq (q * n) (fun _ => n) (by simp)
  refine ⟨R, fun c => ?_⟩
  obtain ⟨col, T, hTcard, hTmono⟩ := hR c
  let e : Fin n ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let φ : Fin n → Fin R := fun i => (e i).val
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  refine ⟨φ, hφ, ?_⟩
  have hzero : cycleColorChanges c φ = 0 := by
    unfold cycleColorChanges
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    push Not
    by_cases hn1 : n ≤ 1
    · have hi : i.val = 0 := by have := i.isLt; omega
      have h1 : (⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ : Fin n) = i := by
        ext; omega
      have h2 : (⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ : Fin n) = i := by
        ext; omega
      rw [h1, h2]
    · have hn2 : 2 ≤ n := by omega
      have hprev_ne : cyclePrev i ≠ i := by
        intro h
        have := congrArg cycleNext h
        rw [cycleNext_prev] at this
        exact cycleNext_ne_self hn2 i this.symm
      have hnext_ne : i ≠ cycleNext i := (cycleNext_ne_self hn2 i).symm
      have h1 : c s(φ (cyclePrev i), φ i) = col :=
        hTmono _ (e (cyclePrev i)).property _ (e i).property (fun h => hprev_ne (hφ h))
      have h2 : c s(φ i, φ (cycleNext i)) = col :=
        hTmono _ (e i).property _ (e (cycleNext i)).property (fun h => hnext_ne (hφ h))
      exact h1.trans h2.symm
  omega

private lemma le_cycleColorChangeRamsey_of_coloring {N q k n : ℕ} (hq : 1 ≤ q)
    (c : Sym2 (Fin N) → Fin q)
    (hc : ∀ φ : Fin n → Fin N, Function.Injective φ → k < cycleColorChanges c φ) :
    N + 1 ≤ cycleColorChangeRamsey q k n := by
  unfold cycleColorChangeRamsey
  refine le_csInf (hasCycleWithAtMostColorChanges_exists hq) ?_
  intro M hM
  by_contra hlt
  have hle : M ≤ N := by omega
  have hN : HasCycleWithAtMostColorChanges N q k n := hasCycleWithAtMostColorChanges_mono_N hle hM
  obtain ⟨φ, hφ, hch⟩ := hN c
  exact Nat.not_lt.mpr hch (hc φ hφ)

private lemma cycleColorChangeRamsey_le {N q k n : ℕ}
    (h : HasCycleWithAtMostColorChanges N q k n) :
    cycleColorChangeRamsey q k n ≤ N :=
  Nat.sInf_le h

private lemma n_le_cycleColorChangeRamsey {q k n : ℕ} (hq : 1 ≤ q) :
    n ≤ cycleColorChangeRamsey q k n := by
  unfold cycleColorChangeRamsey
  refine le_csInf (hasCycleWithAtMostColorChanges_exists hq) ?_
  intro N hN
  let c0 : Sym2 (Fin N) → Fin q := fun _ => ⟨0, hq⟩
  obtain ⟨φ, hφ, _⟩ := hN c0
  have hcard := Fintype.card_le_of_injective φ hφ
  simpa using hcard

private lemma cycleColorChanges_le_n {N q n : ℕ} (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N) :
    cycleColorChanges c φ ≤ n := by
  unfold cycleColorChanges
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private lemma cycleColorChangeRamsey_antitone_k {q k₁ k₂ n : ℕ} (hq : 1 ≤ q) (hk : k₁ ≤ k₂) :
    cycleColorChangeRamsey q k₂ n ≤ cycleColorChangeRamsey q k₁ n := by
  unfold cycleColorChangeRamsey
  refine le_csInf (hasCycleWithAtMostColorChanges_exists hq) ?_
  intro M hM
  exact Nat.sInf_le (hasCycleWithAtMostColorChanges_mono_k hk hM)

/-- Sanity check: for `q = 1`, `R_1^1(C_n) = n` for all `n`. -/
theorem cycleColorChangeRamsey_one (n : ℕ) : cycleColorChangeRamsey 1 1 n = n := by
  apply le_antisymm
  · refine cycleColorChangeRamsey_le fun c => ⟨id, Function.injective_id, ?_⟩
    have h0 : cycleColorChanges c id = 0 := by
      unfold cycleColorChanges
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      push Not
      exact Subsingleton.elim _ _
    omega
  · exact n_le_cycleColorChangeRamsey (by omega)

/-- Sanity check: `R_k^k(C_3) = 3` whenever `k ≥ 3` (since `C_3` has only `3` vertices). -/
theorem cycleColorChangeRamsey_ge_three_three {k : ℕ} (hk : 3 ≤ k) :
    cycleColorChangeRamsey k k 3 = 3 := by
  apply le_antisymm
  · refine cycleColorChangeRamsey_le fun c => ⟨id, Function.injective_id, ?_⟩
    exact le_trans (cycleColorChanges_le_n c id) hk
  · exact n_le_cycleColorChangeRamsey (by omega)

/-- Sanity check (Proposition 3 of `arXiv:2607.03243v1` at `n = 3`): `R_2^2(C_3) = 3`. -/
theorem cycleColorChangeRamsey_two_two_three : cycleColorChangeRamsey 2 2 3 = 3 := by
  apply le_antisymm
  · refine cycleColorChangeRamsey_le fun c => ⟨id, Function.injective_id, ?_⟩
    have hcard : cycleColorChanges c id ≤ 2 := by
      unfold cycleColorChanges
      have h012 : c s(0, 1) = c s(1, 2) ∨ c s(1, 2) = c s(2, 0) ∨ c s(2, 0) = c s(0, 1) := by
        have ha := (c s(0, 1)).isLt
        have hb := (c s(1, 2)).isLt
        have hc := (c s(2, 0)).isLt
        by_cases h1 : c s(0, 1) = c s(1, 2)
        · exact Or.inl h1
        · by_cases h2 : c s(1, 2) = c s(2, 0)
          · exact Or.inr (Or.inl h2)
          · right; right
            ext
            have h1' : (c s(0, 1)).val ≠ (c s(1, 2)).val := fun h => h1 (Fin.ext h)
            have h2' : (c s(1, 2)).val ≠ (c s(2, 0)).val := fun h => h2 (Fin.ext h)
            omega
      let S := Finset.univ.filter fun i : Fin 3 =>
          c s(id ⟨(i.val + 3 - 1) % 3, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩, id i) ≠
          c s(id i, id ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)
      have hex : ∃ i : Fin 3, i ∉ S := by
        rcases h012 with h | h | h
        · refine ⟨1, ?_⟩; simp [S, h]
        · refine ⟨2, ?_⟩; simp [S, h]
        · refine ⟨0, ?_⟩; simp [S, h]
      obtain ⟨i, hi⟩ := hex
      have hlt : S.card < (Finset.univ : Finset (Fin 3)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq => hi (by rw [heq]; exact Finset.mem_univ i)⟩)
      simp only [Finset.card_univ, Fintype.card_fin] at hlt
      exact Nat.le_of_lt_succ hlt
    exact hcard
  · exact n_le_cycleColorChangeRamsey (by omega)

end BasicProperties

section CycleArcDecomposition

private def finMod {n : ℕ} (hn : 0 < n) (k : ℕ) : Fin n :=
  ⟨k % n, Nat.mod_lt k hn⟩

private lemma finMod_add_one {n : ℕ} (hn : 0 < n) (k : ℕ) :
    cycleNext (finMod hn k) = finMod hn (k + 1) := by
  ext
  simp [cycleNext, finMod, Nat.add_mod]

private lemma finMod_val {n : ℕ} (hn : 0 < n) (i : Fin n) : finMod hn i.val = i := by
  ext
  simp [finMod, Nat.mod_eq_of_lt i.isLt]

private lemma finMod_val_add_one {n : ℕ} (hn : 0 < n) (i : Fin n) :
    finMod hn (i.val + 1) = cycleNext i := by
  rw [← finMod_add_one, finMod_val]

private lemma finMod_zero {n : ℕ} (hn : 0 < n) : finMod hn 0 = ⟨0, hn⟩ := by
  ext
  simp [finMod]

private def changeSet {N q n : ℕ} (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N) :
    Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    c s(φ (cyclePrev i), φ i) ≠ c s(φ i, φ (cycleNext i))

private lemma card_changeSet {N q n : ℕ} (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N) :
    (changeSet c φ).card = cycleColorChanges c φ := rfl

private lemma edgeColor_const_of_no_change {N q n : ℕ} (hn : 0 < n)
    (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N) (start : ℕ) :
    ∀ L : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ L → finMod hn (start + j) ∉ changeSet c φ) →
      c s(φ (finMod hn (start + L)), φ (finMod hn (start + L + 1))) =
      c s(φ (finMod hn start), φ (finMod hn (start + 1))) := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro hno
    have hL := ih (fun j hj1 hjL => hno j hj1 (by omega))
    have hnot : finMod hn (start + (L + 1)) ∉ changeSet c φ := hno (L + 1) (by omega) (le_refl _)
    simp only [changeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    have hprev : cyclePrev (finMod hn (start + (L + 1))) = finMod hn (start + L) := by
      have : finMod hn (start + (L + 1)) = cycleNext (finMod hn (start + L)) := by
        rw [finMod_add_one]; rfl
      rw [this, cyclePrev_next]
    have hnext : cycleNext (finMod hn (start + (L + 1))) = finMod hn (start + (L + 1) + 1) :=
      finMod_add_one hn (start + (L + 1))
    rw [hprev, hnext] at hnot
    exact hnot.symm.trans hL

/-- If a cycle has `0` colour changes, all of its edges receive the same colour. -/
private lemma cycleColorChanges_zero_const {N q n : ℕ} (hn : 0 < n)
    (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N)
    (h0 : cycleColorChanges c φ = 0) (i : Fin n) :
    c s(φ i, φ (cycleNext i)) = c s(φ ⟨0, hn⟩, φ (cycleNext ⟨0, hn⟩)) := by
  rw [← card_changeSet] at h0
  have hemp : changeSet c φ = ∅ := Finset.card_eq_zero.mp h0
  have h := edgeColor_const_of_no_change hn c φ 0 i.val (by simp [hemp])
  have h01 : finMod hn 1 = cycleNext ⟨0, hn⟩ := by
    have := finMod_val_add_one hn ⟨0, hn⟩
    simpa using this
  simpa [finMod_val, finMod_val_add_one, finMod_zero, h01] using h

/-- No cycle on `n ≥ 1` vertices can have exactly `1` colour change. -/
private lemma cycleColorChanges_ne_one {N q n : ℕ} (hn : 0 < n)
    (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N) :
    cycleColorChanges c φ ≠ 1 := by
  intro h1
  rw [← card_changeSet] at h1
  obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp h1
  have hi0_mem : i0 ∈ changeSet c φ := by rw [hi0_eq]; exact Finset.mem_singleton_self i0
  have hno : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 → finMod hn (i0.val + j) ∉ changeSet c φ := by
    intro j hj1 hj2 hmem
    rw [hi0_eq, Finset.mem_singleton] at hmem
    have hval := congrArg Fin.val hmem
    simp only [finMod] at hval
    have hi0lt := i0.isLt
    by_cases hlt : i0.val + j < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have hmod : (i0.val + j) % n = i0.val + j - n := by
        have hsub : i0.val + j = (i0.val + j - n) + n := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval; omega
  have heq := edgeColor_const_of_no_change hn c φ i0.val (n - 1) hno
  have hlast1 : finMod hn (i0.val + (n - 1)) = cyclePrev i0 := by
    ext
    simp only [finMod, cyclePrev]
    congr 1; omega
  have hlast2 : finMod hn (i0.val + (n - 1) + 1) = i0 := by
    ext
    simp only [finMod]
    have : i0.val + (n - 1) + 1 = i0.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
  have hfirst1 : finMod hn i0.val = i0 := finMod_val hn i0
  have hfirst2 : finMod hn (i0.val + 1) = cycleNext i0 := finMod_val_add_one hn i0
  rw [hlast1, hlast2, hfirst1, hfirst2] at heq
  simp only [changeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi0_mem
  exact hi0_mem heq

/-- Decomposition of a cycle with `r ≥ 2` colour changes into `r` maximal monochromatic arcs. -/
private structure CycleArcDecomp {N q n : ℕ} (hn : 0 < n)
    (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N) (r : ℕ) where
  hr : 2 ≤ r
  pts : Fin r → Fin n
  pts_inj : Function.Injective pts
  len : Fin r → ℕ
  len_pos : ∀ t : Fin r, 1 ≤ len t
  len_sum : ∑ t : Fin r, len t = n
  arcCol : Fin r → Fin q
  arcCol_ne_next : ∀ t : Fin r, arcCol t ≠ arcCol (cycleNext t)
  arc_end : ∀ t : Fin r, finMod hn ((pts t).val + len t) = pts (cycleNext t)
  arc_edge_col : ∀ (t : Fin r) (j : ℕ), j < len t →
    c s(φ (finMod hn ((pts t).val + j)), φ (finMod hn ((pts t).val + j + 1))) = arcCol t
  arc_cover_unique : ∀ v : Fin n, ∃! p : (t : Fin r) × Fin (len t),
    finMod hn ((pts p.1).val + p.2.val) = v

/-- Build the maximal monochromatic arc decomposition whenever `r = cycleColorChanges c φ ≥ 2`. -/
private noncomputable def buildCycleArcDecomp {N q n : ℕ} (hn : 0 < n)
    (c : Sym2 (Fin N) → Fin q) (φ : Fin n → Fin N)
    (hr : 2 ≤ cycleColorChanges c φ) :
    CycleArcDecomp hn c φ (cycleColorChanges c φ) := by
  set r := cycleColorChanges c φ
  let L : List (Fin n) := (changeSet c φ).sort (· ≤ ·)
  have hL_len : L.length = r := Finset.length_sort _
  have hL_sorted : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort (changeSet c φ) (· ≤ ·)).and
      (Finset.sort_nodup (changeSet c φ) (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ x : Fin n, x ∈ L ↔ x ∈ changeSet c φ := fun x => Finset.mem_sort _
  let pts : Fin r → Fin n := fun t => L.get (t.cast hL_len.symm)
  have hpts_mono : ∀ t₁ t₂ : Fin r, t₁ < t₂ → pts t₁ < pts t₂ := by
    intro t₁ t₂ hlt
    exact List.pairwise_iff_get.mp hL_sorted (t₁.cast hL_len.symm) (t₂.cast hL_len.symm) hlt
  have hpts_inj : Function.Injective pts := by
    intro t₁ t₂ heq
    rcases lt_trichotomy t₁ t₂ with h | h | h
    · exact (ne_of_lt (hpts_mono t₁ t₂ h) heq).elim
    · exact h
    · exact (ne_of_gt (hpts_mono t₂ t₁ h) heq).elim
  have hpts_in : ∀ t : Fin r, pts t ∈ changeSet c φ := fun t =>
    (hL_mem _).mp (List.get_mem L _)
  have hmem_pts : ∀ v ∈ changeSet c φ, ∃ t : Fin r, pts t = v := by
    intro v hv
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((hL_mem v).mpr hv)
    exact ⟨idx.cast hL_len, by simpa [pts] using hidx⟩
  let len : Fin r → ℕ := fun t =>
    if h : t.val + 1 < r then (pts ⟨t.val + 1, h⟩).val - (pts t).val
    else n + (pts ⟨0, by omega⟩).val - (pts t).val
  have hlen_pos : ∀ t : Fin r, 1 ≤ len t := by
    intro t
    simp only [len]
    split_ifs with h
    · have hlt : (pts t).val < (pts ⟨t.val + 1, h⟩).val :=
        Fin.lt_def.mp (hpts_mono t ⟨t.val + 1, h⟩ (Fin.lt_def.mpr (by simp)))
      omega
    · have := (pts t).isLt; omega
  have hlen_sum : ∑ t : Fin r, len t = n := by
    have htelesc : ∀ m : ℕ, (hm : m < r) →
        (∑ t ∈ Finset.univ.filter (fun t : Fin r => t.val < m), len t) =
          (pts ⟨m, hm⟩).val - (pts ⟨0, by omega⟩).val := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hemp : Finset.univ.filter (fun t : Fin r => t.val < 0) = ∅ := by
          ext t; simp
        rw [hemp, Finset.sum_empty]; omega
      | succ m ihm =>
        intro hm
        have hlt_m : m < r := by omega
        have hfilt : Finset.univ.filter (fun t : Fin r => t.val < m + 1) =
            insert ⟨m, hlt_m⟩ (Finset.univ.filter (fun t : Fin r => t.val < m)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), ihm hlt_m]
        have hlen_m : len ⟨m, hlt_m⟩ = (pts ⟨m + 1, hm⟩).val - (pts ⟨m, hlt_m⟩).val := by
          simp only [len, hm, ↓reduceDIte]
        rw [hlen_m]
        have hle1 : (pts ⟨0, by omega⟩).val ≤ (pts ⟨m, hlt_m⟩).val := by
          by_cases hm0 : m = 0
          · subst hm0; exact le_refl _
          · exact le_of_lt (Fin.lt_def.mp (hpts_mono ⟨0, by omega⟩ ⟨m, hlt_m⟩
              (Fin.lt_def.mpr (by dsimp; omega))))
        have hle2 : (pts ⟨m, hlt_m⟩).val ≤ (pts ⟨m + 1, hm⟩).val :=
          le_of_lt (Fin.lt_def.mp (hpts_mono ⟨m, hlt_m⟩ ⟨m + 1, hm⟩
            (Fin.lt_def.mpr (by dsimp; omega))))
        omega
    have hlast : r - 1 < r := by omega
    have huniv : (Finset.univ : Finset (Fin r)) =
        insert ⟨r - 1, hlast⟩ (Finset.univ.filter (fun t : Fin r => t.val < r - 1)) := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff]
      exact iff_of_true trivial (by have ht := t.isLt; omega)
    rw [huniv, Finset.sum_insert (by simp), htelesc (r - 1) hlast]
    have hlen_last : len ⟨r - 1, hlast⟩ = n + (pts ⟨0, by omega⟩).val - (pts ⟨r - 1, hlast⟩).val := by
      simp only [len]
      split_ifs with h
      · omega
      · rfl
    rw [hlen_last]
    have hle1 : (pts ⟨0, by omega⟩).val ≤ (pts ⟨r - 1, hlast⟩).val :=
      le_of_lt (Fin.lt_def.mp (hpts_mono ⟨0, by omega⟩ ⟨r - 1, hlast⟩
        (Fin.lt_def.mpr (by dsimp; omega))))
    have hlt2 : (pts ⟨r - 1, hlast⟩).val < n := (pts ⟨r - 1, hlast⟩).isLt
    omega
  have harc_end : ∀ t : Fin r, finMod hn ((pts t).val + len t) = pts (cycleNext t) := by
    intro t
    ext
    simp only [finMod, len]
    split_ifs with h
    · have hlt : (pts t).val < (pts ⟨t.val + 1, h⟩).val :=
        Fin.lt_def.mp (hpts_mono t ⟨t.val + 1, h⟩ (Fin.lt_def.mpr (by dsimp; omega)))
      have hidx : (⟨t.val + 1, h⟩ : Fin r) = cycleNext t := by
        ext; simp [cycleNext, Nat.mod_eq_of_lt h]
      have heq1 : (pts t).val + ((pts ⟨t.val + 1, h⟩).val - (pts t).val) =
          (pts ⟨t.val + 1, h⟩).val := by omega
      rw [heq1, Nat.mod_eq_of_lt (pts ⟨t.val + 1, h⟩).isLt, hidx]
    · have ht : t.val + 1 = r := by have := t.isLt; omega
      have hidx : (⟨0, by omega⟩ : Fin r) = cycleNext t := by
        ext; simp [cycleNext, ht]
      have hlt : (pts t).val < n := (pts t).isLt
      have heq1 : (pts t).val + (n + (pts ⟨0, by omega⟩).val - (pts t).val) =
          (pts ⟨0, by omega⟩).val + n := by omega
      rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt (pts ⟨0, by omega⟩).isLt, hidx]
  have hno_inner : ∀ (t : Fin r) (j : ℕ), 1 ≤ j → j < len t →
      finMod hn ((pts t).val + j) ∉ changeSet c φ := by
    intro t j hj1 hjlt hmem
    obtain ⟨t', ht'⟩ := hmem_pts _ hmem
    have hval := congrArg Fin.val ht'
    simp only [finMod] at hval
    simp only [len] at hjlt
    split_ifs at hjlt with h
    · have hlt_next : (pts t).val + j < n := by have := (pts ⟨t.val + 1, h⟩).isLt; omega
      rw [Nat.mod_eq_of_lt hlt_next] at hval
      have hgt : pts t < pts t' := Fin.lt_def.mpr (by omega)
      have hlt2 : pts t' < pts ⟨t.val + 1, h⟩ := Fin.lt_def.mpr (by omega)
      have ht_lt : t.val < t'.val := by
        rcases lt_trichotomy t t' with h1 | rfl | h1
        · exact Fin.lt_def.mp h1
        · exact (lt_irrefl _ hgt).elim
        · exact (lt_asymm hgt (hpts_mono t' t h1)).elim
      have ht'_lt : t'.val < t.val + 1 := by
        rcases lt_trichotomy t' ⟨t.val + 1, h⟩ with h1 | h1 | h1
        · exact Fin.lt_def.mp h1
        · rw [h1] at hlt2; exact (lt_irrefl _ hlt2).elim
        · exact (lt_asymm hlt2 (hpts_mono _ t' h1)).elim
      omega
    · have ht_last : t.val = r - 1 := by have := t.isLt; omega
      by_cases hwrap : (pts t).val + j < n
      · rw [Nat.mod_eq_of_lt hwrap] at hval
        have hgt : pts t < pts t' := Fin.lt_def.mpr (by omega)
        have ht_lt : t.val < t'.val := by
          rcases lt_trichotomy t t' with h1 | rfl | h1
          · exact Fin.lt_def.mp h1
          · exact (lt_irrefl _ hgt).elim
          · exact (lt_asymm hgt (hpts_mono t' t h1)).elim
        have := t'.isLt
        omega
      · have hmod : ((pts t).val + j) % n = (pts t).val + j - n := by
          have hsub : (pts t).val + j = ((pts t).val + j - n) + n := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval
        have hlt0 : pts t' < pts ⟨0, by omega⟩ := Fin.lt_def.mpr (by omega)
        have hlt_idx : t'.val < 0 := by
          rcases lt_trichotomy t' ⟨0, by omega⟩ with h1 | h1 | h1
          · exact Fin.lt_def.mp h1
          · rw [h1] at hlt0; exact (lt_irrefl _ hlt0).elim
          · exact (lt_asymm hlt0 (hpts_mono _ t' h1)).elim
        omega
  let arcCol : Fin r → Fin q := fun t => c s(φ (pts t), φ (cycleNext (pts t)))
  have harc_edge_col : ∀ (t : Fin r) (j : ℕ), j < len t →
      c s(φ (finMod hn ((pts t).val + j)), φ (finMod hn ((pts t).val + j + 1))) = arcCol t := by
    intro t j hj
    have h := edgeColor_const_of_no_change hn c φ (pts t).val j
      (fun k hk1 hkj => hno_inner t k hk1 (by omega))
    simpa [arcCol, finMod_val, finMod_val_add_one] using h
  have harcCol_ne_next : ∀ t : Fin r, arcCol t ≠ arcCol (cycleNext t) := by
    intro t
    have hlast := harc_edge_col t (len t - 1) (by have := hlen_pos t; omega)
    have h1 : finMod hn ((pts t).val + (len t - 1) + 1) = pts (cycleNext t) := by
      have : (pts t).val + (len t - 1) + 1 = (pts t).val + len t := by have := hlen_pos t; omega
      rw [this, harc_end t]
    have h2 : finMod hn ((pts t).val + (len t - 1)) = cyclePrev (pts (cycleNext t)) := by
      rw [← h1, ← finMod_add_one, cyclePrev_next]
    rw [h1, h2] at hlast
    have hin := hpts_in (cycleNext t)
    simp only [changeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hin
    rw [hlast] at hin
    exact hin
  have hcover_inj : Function.Injective (fun p : (t : Fin r) × Fin (len t) =>
      finMod hn ((pts p.1).val + p.2.val)) := by
    rintro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ heq
    have hval := congrArg Fin.val heq
    simp only [finMod] at hval
    have hcase : ∀ (t : Fin r) (j : Fin (len t)),
        (∃ h : t.val + 1 < r, (pts t).val + j.val < (pts ⟨t.val + 1, h⟩).val ∧
          ((pts t).val + j.val) % n = (pts t).val + j.val) ∨
        (t.val = r - 1 ∧
          (((pts t).val + j.val < n ∧ ((pts t).val + j.val) % n = (pts t).val + j.val) ∨
           (n ≤ (pts t).val + j.val ∧ ((pts t).val + j.val) % n = (pts t).val + j.val - n ∧
            (pts t).val + j.val - n < (pts ⟨0, by omega⟩).val))) := by
      intro t j
      have hj := j.isLt
      simp only [len] at hj
      split_ifs at hj with h
      · left
        have hlt : (pts t).val + j.val < n := by have := (pts ⟨t.val + 1, h⟩).isLt; omega
        exact ⟨h, by omega, Nat.mod_eq_of_lt hlt⟩
      · right
        refine ⟨by have := t.isLt; omega, ?_⟩
        by_cases hlt : (pts t).val + j.val < n
        · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt hlt⟩
        · right
          have hmod : ((pts t).val + j.val) % n = (pts t).val + j.val - n := by
            have hsub : (pts t).val + j.val = ((pts t).val + j.val - n) + n := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact ⟨by omega, hmod, by omega⟩
    have ht_eq : t₁ = t₂ := by
      by_contra hne
      have hrange : ∀ (t : Fin r) (j : Fin (len t)),
          (∃ h : t.val + 1 < r, (pts t).val ≤ ((pts t).val + j.val) % n ∧
            ((pts t).val + j.val) % n < (pts ⟨t.val + 1, h⟩).val) ∨
          (t.val = r - 1 ∧
            ((pts t).val ≤ ((pts t).val + j.val) % n ∨
             ((pts t).val + j.val) % n < (pts ⟨0, by omega⟩).val)) := by
        intro t j
        rcases hcase t j with ⟨h, hlt, hm⟩ | ⟨ht, ⟨_, hm⟩ | ⟨_, hm, hlt0⟩⟩
        · exact Or.inl ⟨h, by omega, by omega⟩
        · exact Or.inr ⟨ht, Or.inl (by omega)⟩
        · exact Or.inr ⟨ht, Or.inr (by omega)⟩
      rcases hrange t₁ j₁ with ⟨h1, ha1, hb1⟩ | ⟨ht1, h1⟩ <;>
        rcases hrange t₂ j₂ with ⟨h2, ha2, hb2⟩ | ⟨ht2, h2⟩
      · rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hlt' : t₁.val < t₂.val := Fin.lt_def.mp hlt
          have hle : (pts ⟨t₁.val + 1, h1⟩).val ≤ (pts t₂).val := by
            by_cases he : t₁.val + 1 = t₂.val
            · have : (⟨t₁.val + 1, h1⟩ : Fin r) = t₂ := Fin.ext he
              rw [this]
            · exact le_of_lt (Fin.lt_def.mp (hpts_mono ⟨t₁.val + 1, h1⟩ t₂
                (Fin.lt_def.mpr (by dsimp; omega))))
          omega
        · have hlt' : t₂.val < t₁.val := Fin.lt_def.mp hlt
          have hle : (pts ⟨t₂.val + 1, h2⟩).val ≤ (pts t₁).val := by
            by_cases he : t₂.val + 1 = t₁.val
            · have : (⟨t₂.val + 1, h2⟩ : Fin r) = t₁ := Fin.ext he
              rw [this]
            · exact le_of_lt (Fin.lt_def.mp (hpts_mono ⟨t₂.val + 1, h2⟩ t₁
                (Fin.lt_def.mpr (by dsimp; omega))))
          omega
      · have hle0 : (pts ⟨0, by omega⟩).val ≤ (pts t₁).val := by
          by_cases h0 : t₁.val = 0
          · have : (⟨0, by omega⟩ : Fin r) = t₁ := Fin.ext h0.symm; rw [this]
          · exact le_of_lt (Fin.lt_def.mp (hpts_mono ⟨0, by omega⟩ t₁
              (Fin.lt_def.mpr (by dsimp; omega))))
        have hle1 : (pts ⟨t₁.val + 1, h1⟩).val ≤ (pts t₂).val := by
          by_cases he : t₁.val + 1 = t₂.val
          · have : (⟨t₁.val + 1, h1⟩ : Fin r) = t₂ := Fin.ext he; rw [this]
          · exact le_of_lt (Fin.lt_def.mp (hpts_mono ⟨t₁.val + 1, h1⟩ t₂
              (Fin.lt_def.mpr (by dsimp; omega))))
        omega
      · have hle0 : (pts ⟨0, by omega⟩).val ≤ (pts t₂).val := by
          by_cases h0 : t₂.val = 0
          · have : (⟨0, by omega⟩ : Fin r) = t₂ := Fin.ext h0.symm; rw [this]
          · exact le_of_lt (Fin.lt_def.mp (hpts_mono ⟨0, by omega⟩ t₂
              (Fin.lt_def.mpr (by dsimp; omega))))
        have hle2 : (pts ⟨t₂.val + 1, h2⟩).val ≤ (pts t₁).val := by
          by_cases he : t₂.val + 1 = t₁.val
          · have : (⟨t₂.val + 1, h2⟩ : Fin r) = t₁ := Fin.ext he; rw [this]
          · exact le_of_lt (Fin.lt_def.mp (hpts_mono ⟨t₂.val + 1, h2⟩ t₁
              (Fin.lt_def.mpr (by dsimp; omega))))
        omega
      · exact hne (Fin.ext (by omega))
    subst ht_eq
    congr 1
    ext
    rcases hcase t₁ j₁ with ⟨_, _, hm1⟩ | ⟨ht1, ⟨_, hm1⟩ | ⟨_, hm1, hlt1⟩⟩ <;>
      rcases hcase t₁ j₂ with ⟨_, _, hm2⟩ | ⟨_, ⟨_, hm2⟩ | ⟨_, hm2, hlt2⟩⟩
    all_goals try omega
    · have hle : (pts ⟨0, by omega⟩).val ≤ (pts t₁).val :=
        le_of_lt (Fin.lt_def.mp (hpts_mono ⟨0, by omega⟩ t₁ (Fin.lt_def.mpr (by dsimp; omega))))
      omega
    · have hle : (pts ⟨0, by omega⟩).val ≤ (pts t₁).val :=
        le_of_lt (Fin.lt_def.mp (hpts_mono ⟨0, by omega⟩ t₁ (Fin.lt_def.mpr (by dsimp; omega))))
      omega
  have hcover_bij : Function.Bijective (fun p : (t : Fin r) × Fin (len t) =>
      finMod hn ((pts p.1).val + p.2.val)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hcover_inj, ?_⟩
    simp [Fintype.card_sigma, hlen_sum]
  exact
    { hr := hr
      pts := pts
      pts_inj := hpts_inj
      len := len
      len_pos := hlen_pos
      len_sum := hlen_sum
      arcCol := arcCol
      arcCol_ne_next := harcCol_ne_next
      arc_end := harc_end
      arc_edge_col := harc_edge_col
      arc_cover_unique := fun v => hcover_bij.existsUnique v }

/-- Number of vertices on arc `t` (including BOTH endpoints `j = 0` and `j = len t`) satisfying `P`. -/
private def arcCount {N q n r : ℕ} {hn : 0 < n} {c : Sym2 (Fin N) → Fin q} {φ : Fin n → Fin N}
    (D : CycleArcDecomp hn c φ r) (P : Fin N → Prop) [DecidablePred P] (t : Fin r) : ℕ :=
  ((Finset.range (D.len t + 1)).filter fun j => P (φ (finMod hn ((D.pts t).val + j)))).card

/-- Double-counting vertices satisfying `P` across all `r` arcs (each transition vertex `pts t`
is counted twice, once as the end of arc `t - 1` and once as the start of arc `t`). -/
private lemma sum_arcCount {N q n r : ℕ} {hn : 0 < n} {c : Sym2 (Fin N) → Fin q} {φ : Fin n → Fin N}
    (D : CycleArcDecomp hn c φ r) (P : Fin N → Prop) [DecidablePred P] :
    ∑ t : Fin r, arcCount D P t =
      (Finset.univ.filter fun v : Fin n => P (φ v)).card +
      (Finset.univ.filter fun t : Fin r => P (φ (D.pts t))).card := by
  have hsplit : ∀ t : Fin r,
      arcCount D P t =
        ((Finset.range (D.len t)).filter fun j => P (φ (finMod hn ((D.pts t).val + j)))).card +
        if P (φ (D.pts (cycleNext t))) then 1 else 0 := by
    intro t
    unfold arcCount
    rw [Finset.range_add_one, Finset.filter_insert]
    rw [D.arc_end t]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · let f : (t : Fin r) × Fin (D.len t) → Fin n := fun p => finMod hn ((D.pts p.1).val + p.2.val)
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ h
      obtain ⟨p, _, hp_uniq⟩ := D.arc_cover_unique (f p₁)
      exact (hp_uniq p₁ rfl).trans (hp_uniq p₂ h.symm).symm
    have hcard_sigma : (Finset.univ.filter fun p : (t : Fin r) × Fin (D.len t) => P (φ (f p))).card =
        (Finset.univ.filter fun v : Fin n => P (φ v)).card := by
      refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h; exact hf_inj h
      · intro v hv
        obtain ⟨p, hp, _⟩ := D.arc_cover_unique v
        refine ⟨p, ?_, hp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        show P (φ (finMod hn ((D.pts p.1).val + p.2.val)))
        rwa [hp]
    rw [← hcard_sigma]
    have hsigma : (Finset.univ.filter fun p : (t : Fin r) × Fin (D.len t) => P (φ (f p))).card =
        ∑ t : Fin r, (Finset.univ.filter fun j : Fin (D.len t) =>
          P (φ (finMod hn ((D.pts t).val + j.val)))).card := by
      rw [← Finset.card_sigma]
      congr 1
      ext ⟨t, j⟩
      simp [f]
    rw [hsigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.card_bij (fun j _ => ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp ‹_›).1⟩) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2
    · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
    · intro j hj
      refine ⟨j.val, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨j.isLt, hj⟩
  · rw [← Finset.card_filter]
    refine Finset.card_bij (fun t _ => cycleNext t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    · intro t₁ _ t₂ _ h
      have := congrArg cyclePrev h
      simpa [cyclePrev_next] using this
    · intro t ht
      refine ⟨cyclePrev t, ?_, cycleNext_prev t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rwa [cycleNext_prev]

/-- Core arc-alternation inequality: if `U` has no edges of colour `D.arcCol t` inside `U` and
neither endpoint of arc `t` lies in `U`, then `arcCount D U t + 1 ≤ arcCount D (¬ U) t`. -/
private lemma arcCount_alternation {N q n r : ℕ} {hn : 0 < n} {c : Sym2 (Fin N) → Fin q}
    {φ : Fin n → Fin N} (hφ : Function.Injective φ) (hn2 : 2 ≤ n)
    (D : CycleArcDecomp hn c φ r) (t : Fin r)
    (U : Fin N → Prop) [DecidablePred U]
    (hstart : ¬ U (φ (D.pts t)))
    (hend : ¬ U (φ (D.pts (cycleNext t))))
    (hind : ∀ u v : Fin N, u ≠ v → U u → U v → c s(u, v) ≠ D.arcCol t) :
    arcCount D U t + 1 ≤ arcCount D (fun x => ¬ U x) t := by
  let S_in := (Finset.range (D.len t + 1)).filter fun j => U (φ (finMod hn ((D.pts t).val + j)))
  let S_out := (Finset.range (D.len t + 1)).filter fun j => ¬ U (φ (finMod hn ((D.pts t).val + j)))
  have h0_out : 0 ∈ S_out := by
    simp only [S_out, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    simpa [finMod_val] using hstart
  have hcard_erase : (S_out.erase 0).card + 1 = S_out.card :=
    Finset.card_erase_add_one h0_out
  have hinj : S_in.card ≤ (S_out.erase 0).card := by
    refine Finset.card_le_card_of_injOn (fun j => j + 1) ?_ (fun _ _ _ _ h => Nat.succ.inj h)
    intro j hj
    simp only [Finset.mem_coe, S_in, Finset.mem_filter, Finset.mem_range] at hj
    have hj_ne_end : j ≠ D.len t := by
      intro heq
      subst heq
      rw [D.arc_end t] at hj
      exact hend hj.2
    have hj_lt : j < D.len t := by omega
    simp only [Finset.mem_coe, S_out, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.succ_ne_zero j, by omega, ?_⟩
    intro hU_next
    have hcol := D.arc_edge_col t j hj_lt
    have hne_idx : finMod hn ((D.pts t).val + j) ≠ finMod hn ((D.pts t).val + j + 1) := by
      rw [← finMod_add_one]
      exact (cycleNext_ne_self hn2 _).symm
    exact hind _ _ (fun h => hne_idx (hφ h)) hj.2 hU_next hcol
  change S_in.card + 1 ≤ S_out.card
  omega

end CycleArcDecomposition

section ConnectedGraphEdges

private inductive EdgeReach {V : Type*} (E : Finset (Sym2 V)) : V → V → Prop
  | refl (x : V) : EdgeReach E x x
  | step {x y z : V} : s(x, y) ∈ E → EdgeReach E y z → EdgeReach E x z

private lemma edgeReach_trans {V : Type*} {E : Finset (Sym2 V)} {x y z : V}
    (h1 : EdgeReach E x y) (h2 : EdgeReach E y z) : EdgeReach E x z := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact EdgeReach.step he (ih h2)

private lemma edgeReach_symm {V : Type*} {E : Finset (Sym2 V)} {x y : V}
    (h : EdgeReach E x y) : EdgeReach E y x := by
  induction h with
  | refl x => exact EdgeReach.refl x
  | step he _ ih =>
    rw [Sym2.eq_swap] at he
    exact edgeReach_trans ih (EdgeReach.step he (EdgeReach.refl _))

/-- Every connected graph on a finite subset `A ⊆ V` with edges in `E` satisfies
`A.card ≤ E.card + 1`. -/
private lemma card_le_edges_add_one_of_connected {V : Type*} [DecidableEq V] :
    ∀ m : ℕ, ∀ (A : Finset V) (E : Finset (Sym2 V)),
      E.card ≤ m →
      (∀ x ∈ A, ∀ y ∈ A, EdgeReach E x y) →
      A.card ≤ E.card + 1 := by
  intro m
  induction m with
  | zero =>
    intro A E hE hconn
    have hemp : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hE)
    rw [hemp] at hconn ⊢
    simp only [Finset.card_empty, zero_add]
    by_contra hgt
    have h2 : 1 < A.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    have hreach := hconn x hx y hy
    cases hreach with
    | refl => exact hxy rfl
    | step he _ => exact (Finset.notMem_empty _ he).elim
  | succ m ih =>
    intro A E hE hconn
    by_cases hemp : E = ∅
    · subst hemp
      exact ih A ∅ (Nat.zero_le _) hconn
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let E' := E.erase e
      have hE'_card : E'.card + 1 = E.card := Finset.card_erase_add_one he
      have hE'_le : E'.card ≤ m := by omega
      rcases e with ⟨u, v⟩
      classical
      by_cases huv : EdgeReach E' u v
      · have hreach_all : ∀ x y : V, EdgeReach E x y → EdgeReach E' x y := by
          intro x y h
          induction h with
          | refl x => exact EdgeReach.refl x
          | @step a b _ he1 _ ih1 =>
            by_cases heq : s(a, b) = s(u, v)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact edgeReach_trans huv ih1
              · exact edgeReach_trans (edgeReach_symm huv) ih1
            · exact EdgeReach.step (Finset.mem_erase.mpr ⟨heq, he1⟩) ih1
        have hle := ih A E' hE'_le (fun x hx y hy => hreach_all x y (hconn x hx y hy))
        omega
      · let A₁ := A.filter (fun x => EdgeReach E' u x)
        let A₂ := A.filter (fun x => ¬ EdgeReach E' u x)
        have hA_card : A.card = A₁.card + A₂.card :=
          (Finset.card_filter_add_card_filter_not (s := A) (p := fun x => EdgeReach E' u x)).symm
        let E₁ := E'.filter (fun e' => ∀ x ∈ e', EdgeReach E' u x)
        let E₂ := E'.filter (fun e' => ∀ x ∈ e', ¬ EdgeReach E' u x)
        have hE_disj : Disjoint E₁ E₂ := by
          rw [Finset.disjoint_left]
          intro e' h1 h2
          rcases e' with ⟨a, b⟩
          have ha1 := (Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left a b)
          have ha2 := (Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left a b)
          exact ha2 ha1
        have hE_sum : E₁.card + E₂.card ≤ E'.card := by
          rw [← Finset.card_union_of_disjoint hE_disj]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
        have hpath1 : ∀ x y : V, EdgeReach E' u x → EdgeReach E' x y → EdgeReach E₁ x y := by
          intro x y hux hxy
          induction hxy with
          | refl z => exact EdgeReach.refl z
          | @step a b _ he1 _ ih1 =>
            have huy : EdgeReach E' u b := edgeReach_trans hux (EdgeReach.step he1 (EdgeReach.refl b))
            have hmem1 : s(a, b) ∈ E₁ := by
              refine Finset.mem_filter.mpr ⟨he1, fun w hw => ?_⟩
              rw [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl
              · exact hux
              · exact huy
            exact EdgeReach.step hmem1 (ih1 huy)
        have hpath2 : ∀ x y : V, ¬ EdgeReach E' u x → EdgeReach E' x y → EdgeReach E₂ x y := by
          intro x y hnux hxy
          induction hxy with
          | refl z => exact EdgeReach.refl z
          | @step a b _ he1 _ ih1 =>
            have hnuy : ¬ EdgeReach E' u b := fun huy =>
              hnux (edgeReach_trans huy (EdgeReach.step (Sym2.eq_swap ▸ he1) (EdgeReach.refl a)))
            have hmem2 : s(a, b) ∈ E₂ := by
              refine Finset.mem_filter.mpr ⟨he1, fun w hw => ?_⟩
              rw [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl
              · exact hnux
              · exact hnuy
            exact EdgeReach.step hmem2 (ih1 hnuy)
        have hconn1 : ∀ x ∈ A₁, ∀ y ∈ A₁, EdgeReach E₁ x y := by
          intro x hx y hy
          have hux := (Finset.mem_filter.mp hx).2
          have huy := (Finset.mem_filter.mp hy).2
          exact hpath1 x y hux (edgeReach_trans (edgeReach_symm hux) huy)
        have hreach_or : ∀ x y : V, EdgeReach E x y →
            EdgeReach E' x y ∨
            (EdgeReach E' x u ∧ EdgeReach E' v y) ∨
            (EdgeReach E' x v ∧ EdgeReach E' u y) := by
          intro x y h
          induction h with
          | refl z => exact Or.inl (EdgeReach.refl z)
          | @step a b _ he1 _ ih1 =>
            by_cases heq : s(a, b) = s(u, v)
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases ih1 with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr (Or.inl ⟨EdgeReach.refl _, h'⟩)
                · exact (huv (edgeReach_symm h1)).elim
                · exact Or.inl h2
              · rcases ih1 with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr (Or.inr ⟨EdgeReach.refl _, h'⟩)
                · exact Or.inl h2
                · exact (huv h1).elim
            · have he1' : s(a, b) ∈ E' := Finset.mem_erase.mpr ⟨heq, he1⟩
              rcases ih1 with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (EdgeReach.step he1' h')
              · exact Or.inr (Or.inl ⟨EdgeReach.step he1' h1, h2⟩)
              · exact Or.inr (Or.inr ⟨EdgeReach.step he1' h1, h2⟩)
        have hconn2 : ∀ x ∈ A₂, ∀ y ∈ A₂, EdgeReach E₂ x y := by
          intro x hx y hy
          have hxA := (Finset.mem_filter.mp hx).1
          have hyA := (Finset.mem_filter.mp hy).1
          have hnux := (Finset.mem_filter.mp hx).2
          have hnuy := (Finset.mem_filter.mp hy).2
          rcases hreach_or x y (hconn x hxA y hyA) with hxy' | ⟨hxu, _⟩ | ⟨_, huy⟩
          · exact hpath2 x y hnux hxy'
          · exact (hnux (edgeReach_symm hxu)).elim
          · exact (hnuy huy).elim
        have hle1 := ih A₁ E₁ (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hE'_le) hconn1
        have hle2 := ih A₂ E₂ (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hE'_le) hconn2
        omega

end ConnectedGraphEdges

section OddOneFactorization

/-- Explicit `1`-factorization partner involution on `Fin (k + 1)` for colour `c : Fin k`
(valid for odd `k ≥ 1`). -/
private def oddPartner {k : ℕ} (c : Fin k) (u : Fin (k + 1)) : Fin (k + 1) :=
  if u.val = k then ⟨c.val, by have := c.isLt; omega⟩
  else if u.val = c.val then ⟨k, by omega⟩
  else ⟨(2 * c.val + k - u.val) % k, by
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
    have := Nat.mod_lt (2 * c.val + k - u.val) hk
    omega⟩

private lemma oddPartner_ne {k : ℕ} (hk : Odd k) (c : Fin k) (u : Fin (k + 1)) :
    oddPartner c u ≠ u := by
  obtain ⟨m, rfl⟩ := hk
  intro heq
  have hval := congrArg Fin.val heq
  simp only [oddPartner] at hval
  have hc := c.isLt
  have hu := u.isLt
  split_ifs at hval with h1 h2
  · dsimp only at hval; omega
  · dsimp only at hval; omega
  · dsimp only at hval
    have hlt_u : u.val < 2 * m + 1 := by omega
    by_cases ha : 2 * c.val + (2 * m + 1) - u.val < 2 * m + 1
    · rw [Nat.mod_eq_of_lt ha] at hval; omega
    · by_cases hb : 2 * c.val + (2 * m + 1) - u.val < 2 * (2 * m + 1)
      · have hmod : (2 * c.val + (2 * m + 1) - u.val) % (2 * m + 1) =
            2 * c.val - u.val := by
          have hsub : 2 * c.val + (2 * m + 1) - u.val = (2 * c.val - u.val) + (2 * m + 1) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval; omega
      · have hmod : (2 * c.val + (2 * m + 1) - u.val) % (2 * m + 1) =
            2 * c.val - u.val - (2 * m + 1) := by
          have hsub : 2 * c.val + (2 * m + 1) - u.val =
              (2 * c.val - u.val - (2 * m + 1)) + 2 * (2 * m + 1) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hval; omega

private lemma oddPartner_invol {k : ℕ} (c : Fin k) (u : Fin (k + 1)) :
    oddPartner c (oddPartner c u) = u := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hc := c.isLt
  have hu := u.isLt
  by_cases h1 : u.val = k
  · have hstep : oddPartner c u = ⟨c.val, by omega⟩ := by
      simp only [oddPartner, h1, ↓reduceIte]
    rw [hstep]
    ext
    simp only [oddPartner, Nat.ne_of_lt hc, ↓reduceIte]
    exact h1.symm
  · by_cases h2 : u.val = c.val
    · have hstep : oddPartner c u = ⟨k, by omega⟩ := by
        ext; simp [oddPartner, h2, Nat.ne_of_lt hc]
      rw [hstep]
      ext
      simp only [oddPartner, ↓reduceIte]
      exact h2.symm
    · have hlt_u : u.val < k := by omega
      set v := (2 * c.val + k - u.val) % k
      have hv_lt : v < k := Nat.mod_lt _ hk
      have hstep : oddPartner c u = ⟨v, by omega⟩ := by
        simp only [oddPartner, h1, h2, ↓reduceIte, v]
      rw [hstep]
      have hv_ne_k : v ≠ k := Nat.ne_of_lt hv_lt
      have hv_val : (2 * c.val + k - u.val < k ∧ v = 2 * c.val + k - u.val) ∨
          (k ≤ 2 * c.val + k - u.val ∧ 2 * c.val + k - u.val < 2 * k ∧ v = 2 * c.val - u.val) ∨
          (2 * k ≤ 2 * c.val + k - u.val ∧ v = 2 * c.val - u.val - k) := by
        by_cases ha : 2 * c.val + k - u.val < k
        · exact Or.inl ⟨ha, Nat.mod_eq_of_lt ha⟩
        · by_cases hb : 2 * c.val + k - u.val < 2 * k
          · refine Or.inr (Or.inl ⟨by omega, hb, ?_⟩)
            have hsub : 2 * c.val + k - u.val = (2 * c.val - u.val) + k := by omega
            show (2 * c.val + k - u.val) % k = _
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
            have hsub : 2 * c.val + k - u.val = (2 * c.val - u.val - k) + 2 * k := by omega
            show (2 * c.val + k - u.val) % k = _
            conv_lhs => rw [hsub]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hv_ne_c : v ≠ c.val := by
        rcases hv_val with ⟨_, hv⟩ | ⟨_, _, hv⟩ | ⟨_, hv⟩ <;> omega
      ext
      simp only [oddPartner, hv_ne_k, hv_ne_c, ↓reduceIte]
      rcases hv_val with ⟨_, hv⟩ | ⟨_, _, hv⟩ | ⟨_, hv⟩
      · rw [hv]
        have : 2 * c.val + k - (2 * c.val + k - u.val) = u.val := by omega
        rw [this, Nat.mod_eq_of_lt hlt_u]
      · rw [hv]
        have : 2 * c.val + k - (2 * c.val - u.val) = u.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_u]
      · rw [hv]
        have : 2 * c.val + k - (2 * c.val - u.val - k) = u.val + 2 * k := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_u]

/-- Symmetric `1`-factorization edge-colouring of `K_{k+1}` with `k` colours (for odd `k ≥ 1`),
assigning colour `0` to the diagonal `u = v`. -/
private def oddBlockColor {k : ℕ} (hk : 0 < k) (u v : Fin (k + 1)) : Fin k :=
  if u = v then ⟨0, hk⟩
  else if u.val = k then ⟨v.val % k, Nat.mod_lt _ hk⟩
  else if v.val = k then ⟨u.val % k, Nat.mod_lt _ hk⟩
  else ⟨((u.val + v.val) * ((k + 1) / 2)) % k, Nat.mod_lt _ hk⟩

private lemma oddBlockColor_symm {k : ℕ} (hk : 0 < k) (u v : Fin (k + 1)) :
    oddBlockColor hk u v = oddBlockColor hk v u := by
  ext
  simp only [oddBlockColor]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    by_cases hu : u.val = k
    · have hv : v.val ≠ k := fun h => huv (Fin.ext (hu.trans h.symm))
      simp [hu, hv]
    · by_cases hv : v.val = k
      · simp [hu, hv]
      · simp only [hu, hv, ↓reduceIte, Nat.add_comm u.val v.val]

private lemma oddBlockColor_eq_iff {k : ℕ} (hodd : Odd k) (u v : Fin (k + 1)) (huv : u ≠ v)
    (c : Fin k) :
    oddBlockColor (by obtain ⟨m, rfl⟩ := hodd; omega) u v = c ↔ v = oddPartner c u := by
  obtain ⟨m, rfl⟩ := hodd
  have hk : 0 < 2 * m + 1 := by omega
  have hc := c.isLt
  have hu := u.isLt
  have hv := v.isLt
  have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  simp only [oddBlockColor, huv, ↓reduceIte, oddPartner, hdiv]
  by_cases hu_k : u.val = 2 * m + 1
  · have hv_lt : v.val < 2 * m + 1 := by
      have : v.val ≠ 2 * m + 1 := fun h => huv (Fin.ext (hu_k.trans h.symm))
      omega
    simp only [hu_k, ↓reduceIte, Nat.mod_eq_of_lt hv_lt, Fin.ext_iff]
  · by_cases hv_k : v.val = 2 * m + 1
    · have hu_lt : u.val < 2 * m + 1 := by omega
      simp only [hu_k, hv_k, ↓reduceIte, Nat.mod_eq_of_lt hu_lt]
      constructor
      · intro h
        have huc : u.val = c.val := congrArg Fin.val h
        simp only [huc, ↓reduceIte]
        exact Fin.ext hv_k
      · intro h
        by_cases huc : u.val = c.val
        · exact Fin.ext huc
        · simp only [huc, ↓reduceIte] at h
          have hlt := Nat.mod_lt (2 * c.val + (2 * m + 1) - u.val) hk
          have hv_val := congrArg Fin.val h
          dsimp only at hv_val
          omega
    · have hu_lt : u.val < 2 * m + 1 := by omega
      have hv_lt : v.val < 2 * m + 1 := by omega
      simp only [hu_k, hv_k, ↓reduceIte]
      have hmul_iff : ((u.val + v.val) * (m + 1)) % (2 * m + 1) = c.val ↔
          (u.val + v.val) % (2 * m + 1) = (2 * c.val) % (2 * m + 1) := by
        constructor
        · intro h
          have h1 : (2 * ((u.val + v.val) * (m + 1))) % (2 * m + 1) = (2 * c.val) % (2 * m + 1) := by
            calc (2 * ((u.val + v.val) * (m + 1))) % (2 * m + 1)
                = (2 % (2 * m + 1) * (((u.val + v.val) * (m + 1)) % (2 * m + 1))) % (2 * m + 1) :=
                  Nat.mul_mod _ _ _
              _ = (2 % (2 * m + 1) * (c.val % (2 * m + 1))) % (2 * m + 1) := by
                  rw [h, Nat.mod_eq_of_lt hc]
              _ = (2 * c.val) % (2 * m + 1) := (Nat.mul_mod _ _ _).symm
          have h2 : 2 * ((u.val + v.val) * (m + 1)) =
              (u.val + v.val) + (u.val + v.val) * (2 * m + 1) := by ring
          rw [h2, Nat.add_mul_mod_self_right] at h1
          exact h1
        · intro h
          have h1 : ((u.val + v.val) * (m + 1)) % (2 * m + 1) =
              ((2 * c.val) * (m + 1)) % (2 * m + 1) := by
            rw [Nat.mul_mod, h, ← Nat.mul_mod]
          have h2 : (2 * c.val) * (m + 1) = c.val + c.val * (2 * m + 1) := by ring
          rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc] at h1
          exact h1
      constructor
      · intro h
        have hm := hmul_iff.mp (congrArg Fin.val h)
        have huc : u.val ≠ c.val := by
          intro huc
          rw [huc] at hm
          by_cases hlt1 : c.val + v.val < 2 * m + 1 <;> by_cases hlt2 : 2 * c.val < 2 * m + 1
          · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hm
            exact huv (Fin.ext (by omega))
          · have h2 : (2 * c.val) % (2 * m + 1) = 2 * c.val - (2 * m + 1) := by
              have hsub : 2 * c.val = (2 * c.val - (2 * m + 1)) + (2 * m + 1) := by omega
              conv_lhs => rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [Nat.mod_eq_of_lt hlt1, h2] at hm; omega
          · have h1 : (c.val + v.val) % (2 * m + 1) = c.val + v.val - (2 * m + 1) := by
              have hsub : c.val + v.val = (c.val + v.val - (2 * m + 1)) + (2 * m + 1) := by omega
              conv_lhs => rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, Nat.mod_eq_of_lt hlt2] at hm; omega
          · have h1 : (c.val + v.val) % (2 * m + 1) = c.val + v.val - (2 * m + 1) := by
              have hsub : c.val + v.val = (c.val + v.val - (2 * m + 1)) + (2 * m + 1) := by omega
              conv_lhs => rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : (2 * c.val) % (2 * m + 1) = 2 * c.val - (2 * m + 1) := by
              have hsub : 2 * c.val = (2 * c.val - (2 * m + 1)) + (2 * m + 1) := by omega
              conv_lhs => rw [hsub]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, h2] at hm
            exact huv (Fin.ext (by omega))
        simp only [huc, ↓reduceIte]
        ext
        dsimp
        -- We know (u + v) % k = (2*c) % k, so v = (2*c + k - u) % k!
        have hsum_mod : (v.val + u.val) % (2 * m + 1) = (2 * c.val) % (2 * m + 1) := by
          rwa [Nat.add_comm]
        have htarget : ((2 * c.val + (2 * m + 1) - u.val) + u.val) % (2 * m + 1) =
            (2 * c.val) % (2 * m + 1) := by
          have : 2 * c.val + (2 * m + 1) - u.val + u.val = 2 * c.val + (2 * m + 1) := by omega
          rw [this, Nat.add_mod_right]
        set w := (2 * c.val + (2 * m + 1) - u.val) % (2 * m + 1)
        have hw_lt : w < 2 * m + 1 := Nat.mod_lt _ hk
        have hw_mod : (w + u.val) % (2 * m + 1) = (v.val + u.val) % (2 * m + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, htarget, hsum_mod]
        by_cases h1 : w + u.val < 2 * m + 1 <;> by_cases h2 : v.val + u.val < 2 * m + 1
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hw_mod; omega
        · have hm2 : (v.val + u.val) % (2 * m + 1) = v.val + u.val - (2 * m + 1) := by
            have hsub : v.val + u.val = (v.val + u.val - (2 * m + 1)) + (2 * m + 1) := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt h1, hm2] at hw_mod; omega
        · have hm1 : (w + u.val) % (2 * m + 1) = w + u.val - (2 * m + 1) := by
            have hsub : w + u.val = (w + u.val - (2 * m + 1)) + (2 * m + 1) := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, Nat.mod_eq_of_lt h2] at hw_mod; omega
        · have hm1 : (w + u.val) % (2 * m + 1) = w + u.val - (2 * m + 1) := by
            have hsub : w + u.val = (w + u.val - (2 * m + 1)) + (2 * m + 1) := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm2 : (v.val + u.val) % (2 * m + 1) = v.val + u.val - (2 * m + 1) := by
            have hsub : v.val + u.val = (v.val + u.val - (2 * m + 1)) + (2 * m + 1) := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2] at hw_mod; omega
      · intro h
        by_cases huc : u.val = c.val
        · simp only [huc, ↓reduceIte] at h
          have hv_val := congrArg Fin.val h
          dsimp only at hv_val
          omega
        · simp only [huc, ↓reduceIte] at h
          have hv_eq : v.val = (2 * c.val + (2 * m + 1) - u.val) % (2 * m + 1) :=
            congrArg Fin.val h
          ext
          dsimp
          rw [hmul_iff, hv_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u.val + (2 * c.val + (2 * m + 1) - u.val) = 2 * c.val + (2 * m + 1) := by omega
          rw [this, Nat.add_mod_right]

/-- If `r ≤ k` edges `e_t = {u_t, v_t}` (`u_t ≠ v_t`) on `Fin (k + 1)` form a closed chain
(with `p_t ∈ e_{t-1} ∩ e_t`) covering all `k + 1` vertices, then `r = k`, the edges are pairwise
distinct, and all transition vertices `p_t` coincide at a single hub vertex `h`. -/
private lemma odd_block_chain_hub {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k)
    (e : Fin r → Sym2 (Fin (k + 1))) (p : Fin r → Fin (k + 1))
    (hp_curr : ∀ t : Fin r, p t ∈ e t)
    (hp_next : ∀ t : Fin r, p (cycleNext t) ∈ e t)
    (hcover : ∀ b : Fin (k + 1), ∃ t : Fin r, b ∈ e t) :
    r = k ∧ Function.Injective e ∧ ∀ t : Fin r, p t = p ⟨0, by omega⟩ := by
  let E : Finset (Sym2 (Fin (k + 1))) := Finset.univ.image e
  have hE_card : E.card ≤ r := by
    calc E.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
  -- Every vertex in e t is E-reachable from p t
  have hmem_reach : ∀ (S : Finset (Sym2 (Fin (k + 1)))) (x y : Fin (k + 1)) (ed : Sym2 (Fin (k + 1))),
      ed ∈ S → x ∈ ed → y ∈ ed → EdgeReach S x y := by
    intro S x y ed hed hx hy
    rcases ed with ⟨a, b⟩
    rw [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact EdgeReach.refl _
    · exact EdgeReach.step hed (EdgeReach.refl _)
    · exact EdgeReach.step (Sym2.eq_swap ▸ hed) (EdgeReach.refl _)
    · exact EdgeReach.refl _
  -- Along the chain e 0, e 1, ..., p t is reachable from p 0
  have hp_reach : ∀ t : Fin r, EdgeReach E (p ⟨0, by omega⟩) (p t) := by
    intro t
    have hstep : ∀ m : ℕ, (hm : m < r) → EdgeReach E (p ⟨0, by omega⟩) (p ⟨m, hm⟩) := by
      intro m
      induction m with
      | zero => intro _; exact EdgeReach.refl _
      | succ m ihm =>
        intro hm
        have hm' : m < r := by omega
        have hnxt : cycleNext (⟨m, hm'⟩ : Fin r) = ⟨m + 1, hm⟩ := by
          ext; simp [cycleNext, Nat.mod_eq_of_lt hm]
        have he_mem : e ⟨m, hm'⟩ ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ _)
        have h1 := hmem_reach E (p ⟨m, hm'⟩) (p ⟨m + 1, hm⟩) (e ⟨m, hm'⟩)
          he_mem (hp_curr ⟨m, hm'⟩) (hnxt ▸ hp_next ⟨m, hm'⟩)
        exact edgeReach_trans (ihm hm') h1
    exact hstep t.val t.isLt
  have hconn_E : ∀ x ∈ (Finset.univ : Finset (Fin (k + 1))),
      ∀ y ∈ (Finset.univ : Finset (Fin (k + 1))), EdgeReach E x y := by
    intro x _ y _
    obtain ⟨tx, htx⟩ := hcover x
    obtain ⟨ty, hty⟩ := hcover y
    have hrx : EdgeReach E (p ⟨0, by omega⟩) x :=
      edgeReach_trans (hp_reach tx)
        (hmem_reach E (p tx) x (e tx) (Finset.mem_image_of_mem e (Finset.mem_univ _))
          (hp_curr tx) htx)
    have hry : EdgeReach E (p ⟨0, by omega⟩) y :=
      edgeReach_trans (hp_reach ty)
        (hmem_reach E (p ty) y (e ty) (Finset.mem_image_of_mem e (Finset.mem_univ _))
          (hp_curr ty) hty)
    exact edgeReach_trans (edgeReach_symm hrx) hry
  have hge := card_le_edges_add_one_of_connected E.card Finset.univ E (le_refl _) hconn_E
  simp only [Finset.card_univ, Fintype.card_fin] at hge
  have hr_eq : r = k := by omega
  have hE_eq : E.card = r := by omega
  have he_inj : Function.Injective e := by
    have hcard_eq : (Finset.univ.image e).card = (Finset.univ : Finset (Fin r)).card := by
      simp [E, hE_eq]
    intro a b hab
    exact Finset.injOn_of_card_image_eq hcard_eq (Finset.mem_univ a) (Finset.mem_univ b) hab
  -- Now prove p t = p (cycleNext t) for all t : Fin r
  have hp_step : ∀ t : Fin r, p t = p (cycleNext t) := by
    intro t
    by_contra hne
    -- Deleting e t leaves E' of card r - 1 = k - 1, still connecting ALL of Fin (k + 1)!
    let E' := E.erase (e t)
    have hE'_card : E'.card = k - 1 := by
      have hmem : e t ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ t)
      have hcard_er : E'.card + 1 = E.card := Finset.card_erase_add_one hmem
      omega
    have hnot_t : ∀ j : Fin r, j ≠ t → e j ∈ E' := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => hj (he_inj h), Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
    -- Walking forward from cycleNext t around r - 1 steps never uses edge e t!
    have hwalk : ∀ d : ℕ, d < r →
        EdgeReach E' (p (cycleNext t)) (p (finMod (by omega) ((cycleNext t).val + d))) := by
      intro d
      induction d with
      | zero =>
        intro _
        rw [add_zero, finMod_val]
        exact EdgeReach.refl _
      | succ d ihd =>
        intro hd
        have hprev := ihd (by omega)
        set idx := finMod (by omega : 0 < r) ((cycleNext t).val + d)
        have hidx_ne_t : idx ≠ t := by
          intro heq
          have hval := congrArg Fin.val heq
          simp only [idx, finMod, cycleNext] at hval
          have htlt := t.isLt
          by_cases hlast : t.val + 1 = r
          · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
            omega
          · rw [Nat.mod_eq_of_lt (show t.val + 1 < r by omega)] at hval
            by_cases hwrap : t.val + 1 + d < r
            · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
            · have hmod : (t.val + 1 + d) % r = t.val + 1 + d - r := by
                have hsub : t.val + 1 + d = (t.val + 1 + d - r) + r := by omega
                conv_lhs => rw [hsub]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at hval; omega
        have hstep1 := hmem_reach E' (p idx) (p (cycleNext idx)) (e idx)
          (hnot_t idx hidx_ne_t) (hp_curr idx) (hp_next idx)
        have hidx_next : cycleNext idx = finMod (by omega) ((cycleNext t).val + (d + 1)) := by
          simp only [idx, finMod_add_one]
          congr 1
        rw [hidx_next] at hstep1
        exact edgeReach_trans hprev hstep1
    have hp_all_E' : ∀ j : Fin r, EdgeReach E' (p (cycleNext t)) (p j) := by
      intro j
      let d := (j.val + r - (cycleNext t).val) % r
      have hd : d < r := Nat.mod_lt _ (by omega)
      have htarget : finMod (by omega) ((cycleNext t).val + d) = j := by
        ext
        simp only [finMod, d]
        have h1 : ((cycleNext t).val + (j.val + r - (cycleNext t).val) % r) % r =
            ((cycleNext t).val + (j.val + r - (cycleNext t).val)) % r := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : (cycleNext t).val + (j.val + r - (cycleNext t).val) = j.val + r := by
          have := (cycleNext t).isLt; omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [← htarget]
      exact hwalk d hd
    have hconn_E' : ∀ x ∈ (Finset.univ : Finset (Fin (k + 1))),
        ∀ y ∈ (Finset.univ : Finset (Fin (k + 1))), EdgeReach E' x y := by
      have hall_from : ∀ x : Fin (k + 1), EdgeReach E' (p (cycleNext t)) x := by
        intro x
        obtain ⟨j, hj⟩ := hcover x
        by_cases hjt : j = t
        · rw [hjt] at hj
          -- e t = s(p t, p (cycleNext t)) since p t ≠ p (cycleNext t) and both ∈ e t!
          have hx_or : x = p t ∨ x = p (cycleNext t) := by
            rcases h_et : e t with ⟨a, b⟩
            rw [h_et, Sym2.mem_iff] at hj
            have h1 := hp_curr t; rw [h_et, Sym2.mem_iff] at h1
            have h2 := hp_next t; rw [h_et, Sym2.mem_iff] at h2
            rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
            · exact (hne h2.symm).elim
            · subst h2; exact hj
            · subst h2; exact hj.symm
            · exact (hne h2.symm).elim
          rcases hx_or with rfl | rfl
          · exact hp_all_E' t
          · exact EdgeReach.refl _
        · exact edgeReach_trans (hp_all_E' j)
            (hmem_reach E' (p j) x (e j) (hnot_t j hjt) (hp_curr j) hj)
      intro x _ y _
      exact edgeReach_trans (edgeReach_symm (hall_from x)) (hall_from y)
    have hge' := card_le_edges_add_one_of_connected E'.card Finset.univ E' (le_refl _) hconn_E'
    simp only [Finset.card_univ, Fintype.card_fin] at hge'
    omega
  refine ⟨hr_eq, he_inj, ?_⟩
  intro t
  have hconst : ∀ m : ℕ, (hm : m < r) → p ⟨m, hm⟩ = p ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro hm
      have hm' : m < r := by omega
      have hnxt : cycleNext (⟨m, hm'⟩ : Fin r) = ⟨m + 1, hm⟩ := by
        ext; simp [cycleNext, Nat.mod_eq_of_lt hm]
      rw [← hnxt, ← hp_step ⟨m, hm'⟩, ihm hm']
  exact hconst t.val t.isLt

/-- **Main Theorem 1 (Quantitative Disproof for All Odd `k ≥ 3`):**
For every odd integer `k ≥ 3` and every integer `n ≥ k + 1`,
$$R_k^k(C_n) \ge n + \left\lfloor \frac{n - 1}{k} \right\rfloor = \left\lfloor \frac{(k + 1) n - 1}{k} \right\rfloor > n.$$
In particular, Conjecture 24 of `arXiv:2607.03243v1` fails by a linear factor `(k + 1) / k`
for every odd `k ≥ 3`. -/
theorem cycleColorChangeRamsey_odd_lower_bound {k n : ℕ}
    (hk3 : 3 ≤ k) (hk : Odd k) (hn : k + 1 ≤ n) :
    n + (n - 1) / k ≤ cycleColorChangeRamsey k k n := by
  have hk_pos : 0 < k := by omega
  have hn_pos : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  set q := (n - 1) / k
  set rem := (n - 1) % k
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hk_pos
  have hrem_lt : rem < k := Nat.mod_lt _ hk_pos
  have hn_eq : n = k * q + rem + 1 := by
    have hdm : k * q + rem = n - 1 := Nat.div_add_mod (n - 1) k
    omega
  set N := (k + 1) * q + rem
  have hN_add : N + 1 = n + q := by
    have hmul : (k + 1) * q = k * q + q := by rw [Nat.add_mul, one_mul]
    dsimp only [N]
    omega
  rw [← hN_add]
  -- Assign vertex v : Fin N to block v % (k + 1) : Fin (k + 1)
  let blk : Fin N → Fin (k + 1) := fun v => ⟨v.val % (k + 1), Nat.mod_lt _ (by omega)⟩
  let col : Sym2 (Fin N) → Fin k :=
    Sym2.lift ⟨fun u v => oddBlockColor hk_pos (blk u) (blk v),
      fun u v => oddBlockColor_symm hk_pos (blk u) (blk v)⟩
  have hcol_mk : ∀ u v : Fin N, col s(u, v) = oddBlockColor hk_pos (blk u) (blk v) := fun _ _ => rfl
  -- Block sizes: block b has size q + 1 if b < rem, else q
  have hblk_card : ∀ b : Fin (k + 1),
      (Finset.univ.filter fun v : Fin N => blk v = b).card =
        if b.val < rem then q + 1 else q := by
    intro b
    have hb_lt := b.isLt
    split_ifs with hlt
    · -- Bijection with Fin (q + 1) via i ↦ i * (k + 1) + b
      have heq : (Finset.univ.filter fun v : Fin N => blk v = b).card =
          (Finset.univ : Finset (Fin (q + 1))).card := by
        refine Finset.card_bij (fun v hv => ⟨v.val / (k + 1), ?_⟩) ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hvlt : v.val < (k + 1) * q + rem := v.isLt
          have hmod : v.val % (k + 1) = b.val := congrArg Fin.val hv
          have hdm := Nat.div_add_mod v.val (k + 1)
          by_contra hge
          have hge' : q + 1 ≤ v.val / (k + 1) := by omega
          have hmul : (k + 1) * (q + 1) ≤ (k + 1) * (v.val / (k + 1)) :=
            Nat.mul_le_mul_left (k + 1) hge'
          rw [Nat.mul_add, mul_one] at hmul
          omega
        · intro v _; exact Finset.mem_univ _
        · intro v₁ hv₁ v₂ hv₂ hdiv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          have hm1 : v₁.val % (k + 1) = b.val := congrArg Fin.val hv₁
          have hm2 : v₂.val % (k + 1) = b.val := congrArg Fin.val hv₂
          have hd : v₁.val / (k + 1) = v₂.val / (k + 1) := congrArg Fin.val hdiv
          ext
          have := Nat.div_add_mod v₁.val (k + 1)
          have := Nat.div_add_mod v₂.val (k + 1)
          rw [hm1] at *; rw [hm2] at *; rw [hd] at *
          omega
        · intro j _
          have hj_lt : j.val * (k + 1) + b.val < N := by
            have hjle : j.val ≤ q := by have := j.isLt; omega
            have hmul : j.val * (k + 1) ≤ q * (k + 1) := Nat.mul_le_mul_right (k + 1) hjle
            rw [Nat.mul_comm q (k + 1)] at hmul
            dsimp only [N]; omega
          refine ⟨⟨j.val * (k + 1) + b.val, hj_lt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk]
            ext; dsimp
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
          · ext; dsimp
            rw [Nat.mul_comm j.val (k + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb_lt,
              add_zero]
      simpa using heq
    · have heq : (Finset.univ.filter fun v : Fin N => blk v = b).card =
          (Finset.univ : Finset (Fin q)).card := by
        refine Finset.card_bij (fun v hv => ⟨v.val / (k + 1), ?_⟩) ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hvlt : v.val < (k + 1) * q + rem := v.isLt
          have hmod : v.val % (k + 1) = b.val := congrArg Fin.val hv
          have hdm := Nat.div_add_mod v.val (k + 1)
          by_contra hge
          have hge' : q ≤ v.val / (k + 1) := by omega
          have hmul : (k + 1) * q ≤ (k + 1) * (v.val / (k + 1)) :=
            Nat.mul_le_mul_left (k + 1) hge'
          omega
        · intro v _; exact Finset.mem_univ _
        · intro v₁ hv₁ v₂ hv₂ hdiv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          have hm1 : v₁.val % (k + 1) = b.val := congrArg Fin.val hv₁
          have hm2 : v₂.val % (k + 1) = b.val := congrArg Fin.val hv₂
          have hd : v₁.val / (k + 1) = v₂.val / (k + 1) := congrArg Fin.val hdiv
          ext
          have := Nat.div_add_mod v₁.val (k + 1)
          have := Nat.div_add_mod v₂.val (k + 1)
          rw [hm1] at *; rw [hm2] at *; rw [hd] at *
          omega
        · intro j _
          have hj_lt : j.val * (k + 1) + b.val < N := by
            have hjle : j.val + 1 ≤ q := j.isLt
            have hmul : (j.val + 1) * (k + 1) ≤ q * (k + 1) :=
              Nat.mul_le_mul_right (k + 1) hjle
            rw [Nat.add_mul, one_mul, Nat.mul_comm q (k + 1)] at hmul
            dsimp only [N]; omega
          refine ⟨⟨j.val * (k + 1) + b.val, hj_lt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk]
            ext; dsimp
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
          · ext; dsimp
            rw [Nat.mul_comm j.val (k + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb_lt,
              add_zero]
      simpa using heq
  refine le_cycleColorChangeRamsey_of_coloring (by omega) col ?_
  intro φ hφ
  by_contra hle_k
  have hch_le : cycleColorChanges col φ ≤ k := by omega
  -- Helper: number of vertices of φ in block b is bounded by |V_b|
  let tCard : Fin (k + 1) → ℕ := fun b => (Finset.univ.filter fun i : Fin n => blk (φ i) = b).card
  have htCard_le : ∀ b : Fin (k + 1), tCard b ≤ if b.val < rem then q + 1 else q := by
    intro b
    rw [← hblk_card b]
    refine Finset.card_le_card_of_injOn φ ?_ (fun _ _ _ _ h => hφ h)
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  have htCard_sum : ∑ b : Fin (k + 1), tCard b = n := by
    have hbi := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin (k + 1)))) (f := fun i => blk (φ i))
      (fun _ _ => Finset.mem_univ _)
    simpa [tCard] using hbi.symm
  -- If φ misses any block b*, then n ≤ N - q = n - 1, contradiction!
  by_cases hmiss : ∃ b0 : Fin (k + 1), tCard b0 = 0
  · obtain ⟨b0, hb0⟩ := hmiss
    have hsum_erase := Finset.add_sum_erase Finset.univ tCard (Finset.mem_univ b0)
    have hblk_sum : ∑ b : Fin (k + 1), (Finset.univ.filter fun v : Fin N => blk v = b).card = N := by
      have hbi := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
        (t := (Finset.univ : Finset (Fin (k + 1)))) (f := blk) (fun _ _ => Finset.mem_univ _)
      simpa using hbi.symm
    have hblk_erase := Finset.add_sum_erase Finset.univ
      (fun b => (Finset.univ.filter fun v : Fin N => blk v = b).card) (Finset.mem_univ b0)
    have hle_other : ∑ b ∈ Finset.univ.erase b0, tCard b ≤
        ∑ b ∈ Finset.univ.erase b0, (Finset.univ.filter fun v : Fin N => blk v = b).card := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [hblk_card b]; exact htCard_le b
    have hb0_size : q ≤ (Finset.univ.filter fun v : Fin N => blk v = b0).card := by
      rw [hblk_card b0]; split_ifs <;> omega
    omega
  · push Not at hmiss
    have hhit : ∀ b : Fin (k + 1), ∃ i : Fin n, blk (φ i) = b := by
      intro b
      have hpos : 0 < tCard b := Nat.pos_of_ne_zero (hmiss b)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    -- Key colouring invariant: every edge of colour c stays in a single pair {b, oddPartner c b}!
    have hedge_pair : ∀ (u v : Fin N) (c : Fin k), col s(u, v) = c →
        blk v = blk u ∨ blk v = oddPartner c (blk u) := by
      intro u v c hcol
      rw [hcol_mk] at hcol
      by_cases hbe : blk u = blk v
      · exact Or.inl hbe.symm
      · right
        exact (oddBlockColor_eq_iff hk (blk u) (blk v) hbe c).mp hcol
    -- Case 0 colour changes: all vertices lie in a single pair {b0, oddPartner c0 b0}, missing ≥ 2 blocks!
    by_cases h0 : cycleColorChanges col φ = 0
    · set c0 := col s(φ ⟨0, hn_pos⟩, φ (cycleNext ⟨0, hn_pos⟩))
      set b0 := blk (φ ⟨0, hn_pos⟩)
      have hall_pair : ∀ j : ℕ, blk (φ (finMod hn_pos j)) = b0 ∨
          blk (φ (finMod hn_pos j)) = oddPartner c0 b0 := by
        intro j
        induction j with
        | zero => left; simp [b0, finMod_zero]
        | succ j ih =>
          have hec : col s(φ (finMod hn_pos j), φ (finMod hn_pos (j + 1))) = c0 := by
            rw [← finMod_add_one]
            exact cycleColorChanges_zero_const hn_pos col φ h0 (finMod hn_pos j)
          have hp := hedge_pair _ _ c0 hec
          rcases ih with h | h <;> rcases hp with h' | h'
          · exact Or.inl (h'.trans h)
          · exact Or.inr (by rw [h', h])
          · exact Or.inr (h'.trans h)
          · exact Or.inl (by rw [h', h, oddPartner_invol])
      -- Since k + 1 ≥ 4 > 2, pick a block b* outside {b0, oddPartner c0 b0}
      have hex_out : ∃ b : Fin (k + 1), b ≠ b0 ∧ b ≠ oddPartner c0 b0 := by
        have hlt : ({b0, oddPartner c0 b0} : Finset (Fin (k + 1))).card <
            (Finset.univ : Finset (Fin (k + 1))).card := by
          have h1 : ({b0, oddPartner c0 b0} : Finset (Fin (k + 1))).card ≤ 2 := Finset.card_le_two
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
        exact ⟨b, hb.1, hb.2⟩
      obtain ⟨b, hb1, hb2⟩ := hex_out
      obtain ⟨i, hi⟩ := hhit b
      have hi' := hall_pair i.val
      rw [finMod_val, hi] at hi'
      rcases hi' with h | h
      · exact hb1 h
      · exact hb2 h
    · -- Since cycleColorChanges ≠ 0 and ≠ 1, we have r ≥ 2!
      have hne1 := cycleColorChanges_ne_one hn_pos col φ
      have hr2 : 2 ≤ cycleColorChanges col φ := by omega
      let D := buildCycleArcDecomp hn_pos col φ hr2
      set r := cycleColorChanges col φ
      -- For every arc t, every vertex on arc t lies in the pair e_t = s(p t, oddPartner (arcCol t) (p t))
      let p : Fin r → Fin (k + 1) := fun t => blk (φ (D.pts t))
      let e : Fin r → Sym2 (Fin (k + 1)) := fun t => s(p t, oddPartner (D.arcCol t) (p t))
      have harc_in : ∀ (t : Fin r) (j : ℕ), j ≤ D.len t →
          blk (φ (finMod hn_pos ((D.pts t).val + j))) ∈ e t := by
        intro t j
        induction j with
        | zero =>
          intro _
          rw [add_zero, finMod_val]
          exact Sym2.mem_mk_left _ _
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hcol := D.arc_edge_col t j (by omega)
          have hp := hedge_pair _ _ (D.arcCol t) hcol
          simp only [e, Sym2.mem_iff] at hprev ⊢
          have hshift : (D.pts t).val + (j + 1) = (D.pts t).val + j + 1 := by omega
          rw [hshift]
          rcases hprev with h | h <;> rcases hp with h' | h'
          · exact Or.inl (h'.trans h)
          · exact Or.inr (by rw [h', h])
          · exact Or.inr (h'.trans h)
          · exact Or.inl (by rw [h', h, oddPartner_invol])
      have hp_curr : ∀ t : Fin r, p t ∈ e t := fun t => Sym2.mem_mk_left _ _
      have hp_next : ∀ t : Fin r, p (cycleNext t) ∈ e t := by
        intro t
        have h := harc_in t (D.len t) (le_refl _)
        rwa [D.arc_end t] at h
      have hcover : ∀ b : Fin (k + 1), ∃ t : Fin r, b ∈ e t := by
        intro b
        obtain ⟨i, hi⟩ := hhit b
        obtain ⟨⟨t, j⟩, hj, _⟩ := D.arc_cover_unique i
        refine ⟨t, ?_⟩
        rw [← hi, ← hj]
        exact harc_in t j.val (le_of_lt j.isLt)
      obtain ⟨hr_eq, he_inj, hp_const⟩ := odd_block_chain_hub hr2 hch_le e p hp_curr hp_next hcover
      -- Set h = p 0 (the unique hub block containing ALL r = k transition vertices!)
      set h : Fin (k + 1) := p ⟨0, by omega⟩
      have he_eq_h : ∀ t : Fin r, e t = s(h, oddPartner (D.arcCol t) h) := by
        intro t; simp only [e, hp_const t]
      -- The r = k arc colours D.arcCol : Fin r → Fin k are injective, hence bijective!
      have harcCol_inj : Function.Injective D.arcCol := by
        intro t₁ t₂ hcol_eq
        apply he_inj
        rw [he_eq_h t₁, he_eq_h t₂, hcol_eq]
      have harcCol_bij : Function.Bijective D.arcCol := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨harcCol_inj, by simp [hr_eq]⟩
      -- Pick the unique arc t0 with colour 0!
      obtain ⟨t0, ht0⟩ := harcCol_bij.surjective ⟨0, hk_pos⟩
      -- For every arc t, let partnerBlock t = oddPartner (D.arcCol t) h (distinct from h, pairwise distinct!)
      let pb : Fin r → Fin (k + 1) := fun t => oddPartner (D.arcCol t) h
      have hpb_ne_h : ∀ t : Fin r, pb t ≠ h := fun t => oddPartner_ne hk (D.arcCol t) h
      have hpb_inj : Function.Injective pb := by
        intro t₁ t₂ hpb_eq
        apply he_inj
        rw [he_eq_h t₁, he_eq_h t₂]
        exact congrArg (fun x => s(h, x)) hpb_eq
      -- Double-counting vertices in block h: ∑ t, arcCount D (blk = h) t = tCard h + r
      have hsum_h : ∑ t : Fin r, arcCount D (fun v => blk v = h) t = tCard h + r := by
        have hsc := sum_arcCount D (fun v => blk v = h)
        have hfilt : (Finset.univ.filter fun t : Fin r => blk (φ (D.pts t)) = h) = Finset.univ := by
          ext t; simp [hp_const t, p, h]
        rw [hfilt, Finset.card_univ, Fintype.card_fin] at hsc
        exact hsc
      -- On arc t0, BOTH endpoints (j = 0 and j = len t0) lie in block h, so arcCount D (blk = h) t0 ≥ 2!
      have ht0_ge2 : 2 ≤ arcCount D (fun v => blk v = h) t0 := by
        unfold arcCount
        have h0_mem : 0 ∈ (Finset.range (D.len t0 + 1)).filter
            (fun j => blk (φ (finMod hn_pos ((D.pts t0).val + j))) = h) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.zero_lt_succ _, by rw [add_zero, finMod_val]; exact hp_const t0⟩
        have hl_mem : D.len t0 ∈ (Finset.range (D.len t0 + 1)).filter
            (fun j => blk (φ (finMod hn_pos ((D.pts t0).val + j))) = h) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_self _, by rw [D.arc_end t0]; exact hp_const (cycleNext t0)⟩
        have hne_0l : 0 ≠ D.len t0 := by have := D.len_pos t0; omega
        have hsub : ({0, D.len t0} : Finset ℕ) ⊆ (Finset.range (D.len t0 + 1)).filter
            (fun j => blk (φ (finMod hn_pos ((D.pts t0).val + j))) = h) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h0_mem
          · exact hl_mem
        calc 2 = ({0, D.len t0} : Finset ℕ).card := (Finset.card_pair hne_0l).symm
          _ ≤ _ := Finset.card_le_card hsub
      -- For every arc t ≠ t0, colour D.arcCol t ≠ 0, so block pb t has NO internal edges of colour D.arcCol t!
      -- Moreover, every vertex of φ in block pb t lies ONLY on arc t (and never at a transition vertex).
      have htCard_pb_le : ∀ t : Fin r, t ≠ t0 →
          tCard (pb t) + 1 ≤ arcCount D (fun v => blk v = h) t := by
        intro t ht_ne
        have hcol_ne0 : D.arcCol t ≠ ⟨0, hk_pos⟩ := fun hc0 =>
          ht_ne (harcCol_inj (hc0.trans ht0.symm))
        -- Every vertex of φ in block pb t belongs to arc t (and no other arc t' ≠ t touches pb t!)
        have hother_zero : ∀ t' : Fin r, t' ≠ t → arcCount D (fun v => blk v = pb t) t' = 0 := by
          intro t' ht'
          unfold arcCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j hj hmem
          have hj_le : j ≤ D.len t' := by
            simp only [Finset.mem_range] at hj; omega
          have hin := harc_in t' j hj_le
          rw [hmem, he_eq_h t', Sym2.mem_iff] at hin
          rcases hin with h1 | h1
          · exact hpb_ne_h t h1
          · exact ht' (hpb_inj h1.symm)
        have htCard_eq_arc : tCard (pb t) = arcCount D (fun v => blk v = pb t) t := by
          have hs := sum_arcCount D (fun v => blk v = pb t)
          have hno_pts : (Finset.univ.filter fun t' : Fin r => blk (φ (D.pts t')) = pb t) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro t' _ hpt
            have : h = pb t := (hp_const t').symm.trans hpt
            exact hpb_ne_h t this.symm
          rw [hno_pts, Finset.card_empty, add_zero] at hs
          dsimp only [tCard]
          rw [← hs]
          exact Finset.sum_eq_single t (fun t' _ ht' => hother_zero t' ht')
            (fun h => (h (Finset.mem_univ t)).elim)
        -- Apply core arc-alternation lemma to U := (blk · = pb t) on arc t!
        have halt := arcCount_alternation hφ hn2 D t (fun v => blk v = pb t)
          (fun h1 => hpb_ne_h t (h1.symm.trans (hp_const t)))
          (fun h1 => hpb_ne_h t (h1.symm.trans (hp_const (cycleNext t))))
          (by
            intro u v _ hu hv hcol_eq
            rw [hcol_mk, hu, hv] at hcol_eq
            simp only [oddBlockColor, ↓reduceIte] at hcol_eq
            exact hcol_ne0 hcol_eq.symm)
        -- On arc t, every vertex has blk ∈ {h, pb t}, so (blk ≠ pb t) ↔ (blk = h)!
        have hnot_eq_h : arcCount D (fun v => ¬ blk v = pb t) t =
            arcCount D (fun v => blk v = h) t := by
          unfold arcCount
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hj, hne⟩
            refine ⟨hj, ?_⟩
            have hin := harc_in t j (by omega)
            rw [he_eq_h t, Sym2.mem_iff] at hin
            rcases hin with h1 | h1
            · exact h1
            · exact (hne h1).elim
          · rintro ⟨hj, hh⟩
            exact ⟨hj, fun h1 => hpb_ne_h t (h1.symm.trans hh)⟩
        rw [htCard_eq_arc, ← hnot_eq_h]
        exact halt
      -- Sum htCard_pb_le over all t ∈ univ.erase t0
      have hsum_non0 : ∑ t ∈ Finset.univ.erase t0, tCard (pb t) + (r - 1) ≤
          ∑ t ∈ Finset.univ.erase t0, arcCount D (fun v => blk v = h) t := by
        have hle := Finset.sum_le_sum (s := Finset.univ.erase t0)
          fun t ht => htCard_pb_le t (Finset.ne_of_mem_erase ht)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t0),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
        exact hle
      have hsum_erase_h := Finset.add_sum_erase Finset.univ
        (fun t => arcCount D (fun v => blk v = h) t) (Finset.mem_univ t0)
      -- Bijection between Fin (k + 1) and {h} ∪ image pb univ!
      have hsum_pb_all : ∑ t : Fin r, tCard (pb t) = ∑ b ∈ Finset.univ.erase h, tCard b := by
        have himg : Finset.univ.image pb = Finset.univ.erase h := by
          apply Finset.eq_of_subset_of_card_le
          · intro b hb
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
            exact Finset.mem_erase.mpr ⟨hpb_ne_h t, Finset.mem_univ _⟩
          · rw [Finset.card_image_of_injective _ hpb_inj,
              Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ, Finset.card_univ,
              Fintype.card_fin, Fintype.card_fin]
            omega
        rw [← himg, Finset.sum_image (fun a _ b _ hab => hpb_inj hab)]
      have htotal_split : n = tCard h + tCard (pb t0) +
          ∑ t ∈ Finset.univ.erase t0, tCard (pb t) := by
        have h1 := Finset.add_sum_erase Finset.univ tCard (Finset.mem_univ h)
        have h2 := Finset.add_sum_erase Finset.univ (fun t => tCard (pb t)) (Finset.mem_univ t0)
        omega
      -- Combine: n ≤ 2 * tCard h + tCard (pb t0) - 1
      have hbound_n : n + 1 ≤ 2 * tCard h + tCard (pb t0) := by omega
      -- Now compare 2 * tCard h + tCard (pb t0) with n = k * q + rem + 1 using block sizes!
      have h3q : 3 * q ≤ k * q := Nat.mul_le_mul_right q hk3
      have hth := htCard_le h
      have htp := htCard_le (pb t0)
      by_cases hr0 : rem = 0
      · have h1 : tCard h ≤ q := by simp [hr0] at hth; exact hth
        have h2 : tCard (pb t0) ≤ q := by simp [hr0] at htp; exact htp
        omega
      · by_cases hr1 : rem = 1
        · have hnotboth : ¬ (h.val < 1 ∧ (pb t0).val < 1) := by
            rintro ⟨hh1, hp1⟩
            exact hpb_ne_h t0 (Fin.ext (by omega))
          by_cases hh1 : h.val < 1
          · have hp_ge : ¬ (pb t0).val < 1 := fun hp1 => hnotboth ⟨hh1, hp1⟩
            simp only [hr1, hh1, hp_ge, ↓reduceIte] at hth htp
            omega
          · simp only [hr1, hh1, ↓reduceIte] at hth htp
            split_ifs at htp <;> omega
        · have hrem2 : 2 ≤ rem := by omega
          have h1 : tCard h ≤ q + 1 := by split_ifs at hth <;> omega
          have h2 : tCard (pb t0) ≤ q + 1 := by split_ifs at htp <;> omega
          omega

/-- **Corollary (Quantitative Disproof for `k = 3`, the central case of `arXiv:2607.03243v1`):**
For every `n ≥ 4`, `R_3^3(C_n) ≥ n + ⌊(n - 1) / 3⌋`. -/
theorem cycleColorChangeRamsey_three_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    n + (n - 1) / 3 ≤ cycleColorChangeRamsey 3 3 n :=
  cycleColorChangeRamsey_odd_lower_bound (by omega) ⟨1, rfl⟩ hn

/-- **Main Theorem 2 (Exact Threshold Value for All Odd `k ≥ 3`):**
For every odd integer `k ≥ 3`,
$$R_k^k(C_{k + 1}) = k + 2.$$ -/
theorem cycleColorChangeRamsey_odd_exact_base {k : ℕ} (hk3 : 3 ≤ k) (hk : Odd k) :
    cycleColorChangeRamsey k k (k + 1) = k + 2 := by
  apply le_antisymm
  · -- Upper bound: in any k-edge-colouring of K_{k+2}, vertex 0 has k+1 neighbours in k colours,
    -- so by pigeonhole two edges (0, a) and (0, b) share a colour; any C_{k+1} through a - 0 - b
    -- has no colour change at 0, hence at most k colour changes!
    refine cycleColorChangeRamsey_le fun c => ?_
    let v0 : Fin (k + 2) := ⟨0, by omega⟩
    let rest : Finset (Fin (k + 2)) := Finset.univ.erase v0
    have hcard_lt : (Finset.univ : Finset (Fin k)).card < rest.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v0)]
      simp
    obtain ⟨a, ha, b, hb, hab, hcol_ab⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
        (f := fun u : Fin (k + 2) => c s(v0, u)) (fun _ _ => Finset.mem_univ _)
    have ha0 : a ≠ v0 := (Finset.mem_erase.mp ha).1
    have hb0 : b ≠ v0 := (Finset.mem_erase.mp hb).1
    -- Pick k - 2 remaining vertices from univ \ {v0, a, b} (which has size k - 1 ≥ k - 2)
    let remSet : Finset (Fin (k + 2)) := ((Finset.univ.erase v0).erase a).erase b
    have hrem_card : remSet.card = k - 1 := by
      have hb_in : b ∈ (Finset.univ.erase v0).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩⟩
      have ha_in : a ∈ Finset.univ.erase v0 :=
        Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem ha_in,
        Finset.card_erase_of_mem (Finset.mem_univ v0)]
      simp
    obtain ⟨sub, hsub_ss, hsub_card⟩ :=
      Finset.exists_subset_card_eq (show k - 2 ≤ remSet.card by omega)
    let eSub : Fin (k - 2) ≃ sub := (Fintype.equivFinOfCardEq (by simp [hsub_card])).symm
    -- Build cycle φ : Fin (k + 1) → Fin (k + 2) with φ(0) = v0, φ(1) = a, φ(k) = b,
    -- and φ(2..k-1) enumerating `sub`!
    let φ : Fin (k + 1) → Fin (k + 2) := fun i =>
      if i.val = 0 then v0
      else if i.val = 1 then a
      else if h : i.val < k then (eSub ⟨i.val - 2, by omega⟩).val
      else b
    have hsub_ne : ∀ j : Fin (k - 2), (eSub j).val ≠ v0 ∧ (eSub j).val ≠ a ∧ (eSub j).val ≠ b := by
      intro j
      have hmem : (eSub j).val ∈ remSet := hsub_ss (eSub j).property
      have h1 := (Finset.mem_erase.mp hmem)
      have h2 := (Finset.mem_erase.mp h1.2)
      have h3 := (Finset.mem_erase.mp h2.2)
      exact ⟨h3.1, h2.1, h1.1⟩
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have hi := i.isLt
      have hj := j.isLt
      simp only [φ] at hij
      split_ifs at hij with hi0 hj0 hi1 hj1 hik hjk
      all_goals try (ext; omega)
      all_goals try exact ((hsub_ne _).1 hij.symm).elim
      all_goals try exact ((hsub_ne _).2.1 hij.symm).elim
      all_goals try exact ((hsub_ne _).2.2 hij.symm).elim
      all_goals try exact ((hsub_ne _).1 hij).elim
      all_goals try exact ((hsub_ne _).2.1 hij).elim
      all_goals try exact ((hsub_ne _).2.2 hij).elim
      have hjeq := eSub.injective (Subtype.ext hij)
      have hveq := congrArg Fin.val hjeq
      ext; dsimp at hveq; omega
    refine ⟨φ, hφ_inj, ?_⟩
    -- Vertex 0 is NOT a colour-change vertex (edges {b, v0} and {v0, a} have the same colour)!
    have h0_not : (⟨0, by omega⟩ : Fin (k + 1)) ∉ changeSet c φ := by
      simp only [changeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      have hprev0 : cyclePrev (⟨0, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := by
        ext; simp only [cyclePrev, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hnext0 : cycleNext (⟨0, by omega⟩ : Fin (k + 1)) = ⟨1, by omega⟩ := by
        ext; simp only [cycleNext, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hprev0, hnext0]
      have hφ0 : φ ⟨0, by omega⟩ = v0 := by simp [φ]
      have hφ1 : φ ⟨1, by omega⟩ = a := by simp [φ]
      have hφk : φ ⟨k, by omega⟩ = b := by simp [φ, show k ≠ 0 by omega, show k ≠ 1 by omega]
      rw [hφ0, hφ1, hφk, Sym2.eq_swap]
      exact hcol_ab.symm
    rw [← card_changeSet]
    have hlt : (changeSet c φ).card < (Finset.univ : Finset (Fin (k + 1))).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq => h0_not (by rw [heq]; exact Finset.mem_univ _)⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    omega
  · -- Lower bound from Main Theorem 1: (k + 1) + k / k = k + 2!
    have hlb := cycleColorChangeRamsey_odd_lower_bound hk3 hk (le_refl (k + 1))
    have hdiv : (k + 1 - 1) / k = 1 := by
      rw [Nat.add_sub_cancel]; exact Nat.div_self (by omega)
    omega

/-- Exact value for the smallest disproof instance: `R_3^3(C_4) = 5`. -/
theorem cycleColorChangeRamsey_three_four : cycleColorChangeRamsey 3 3 4 = 5 :=
  cycleColorChangeRamsey_odd_exact_base (by omega) ⟨1, rfl⟩

/-- **Disproof of Conjecture 24 of `arXiv:2607.03243v1`**: it is false that
`R_k^k(C_n) = n` for all `k, n ≥ 3`. -/
theorem disprove_conjecture24 :
    ¬ (∀ k n : ℕ, 3 ≤ k → 3 ≤ n → cycleColorChangeRamsey k k n = n) := by
  intro h
  have h34 := h 3 4 (by omega) (by omega)
  have hex := cycleColorChangeRamsey_three_four
  omega

/-- **Spanning colour-change consequence**: for every odd `k ≥ 3` and every `n ≥ k + 1`,
`κ_k(C_n) ≥ k + 1`. -/
theorem spanningCycleColorChanges_odd_ge {k n : ℕ} (hk3 : 3 ≤ k) (hk : Odd k) (hn : k + 1 ≤ n) :
    k + 1 ≤ spanningCycleColorChanges k n := by
  unfold spanningCycleColorChanges
  have hne : {j : ℕ | cycleColorChangeRamsey k j n = n}.Nonempty := by
    refine ⟨n, le_antisymm ?_ (n_le_cycleColorChangeRamsey (by omega))⟩
    refine cycleColorChangeRamsey_le fun c => ⟨id, Function.injective_id, cycleColorChanges_le_n c id⟩
  refine le_csInf hne fun j hj => ?_
  by_contra hlt
  have hmono : cycleColorChangeRamsey k k n ≤ cycleColorChangeRamsey k j n :=
    cycleColorChangeRamsey_antitone_k (by omega) (by omega)
  rw [hj] at hmono
  have hlb := cycleColorChangeRamsey_odd_lower_bound hk3 hk hn
  have hpos : 1 ≤ (n - 1) / k := Nat.div_pos (by omega) (by omega)
  omega

end OddOneFactorization

end CycleColorChangeRamsey
