/-
Copyright 2026 The Formal Conjectures Authors.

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
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# Alternating sum of fourth powers of binomial coefficients (OEIS A228304)

Complete Lean 4 proofs of Zhi-Wei Sun's two Hankel determinant conjectures on
[OEIS A228304](https://oeis.org/A228304), matching the definitions and theorem statements in
`Challenge.lean` (copied verbatim from `google-deepmind/formal-conjectures`,
`FormalConjectures/OEIS/228304.lean` at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`).

## Proof overview

For an odd prime $p$, both Hankel matrices $A_{i,j} = a(i+j)$ and $C_{i,j} = c(i+j)$
($0 \le i, j < p$) become upper-left anti-triangular modulo $p$:

1. **Anti-triangular Hankel determinant:** If $f(n) \equiv 0 \pmod p$ for all $p \le n < 2p$,
   then in the Leibniz expansion of $\det(f(i+j)) \pmod p$ only the reversal permutation
   $\sigma(i) = p - 1 - i$ survives, giving
   $\det M \equiv (-1)^{(p-1)/2} f(p-1)^p \equiv (-1)^{(p-1)/2} f(p-1) \pmod p$.
2. **Vanishing for $p \le n < 2p$:** Writing $n = p + r$ ($0 \le r < p$), Lucas's theorem kills
   the middle terms $r < k < p$, while the outer terms $k$ and $p + k$ ($0 \le k \le r$) cancel
   pairwise using $(-1)^{p+k} = -(-1)^k$ and $\binom{2(p+m)}{p+m} \equiv 2\binom{2m}{m} \pmod p$.
3. **Anti-diagonal values at $n = p - 1$:** Since $\binom{p-1}{k} \equiv (-1)^k \pmod p$, we get
   $a(p-1) \equiv \sum_{k=0}^{p-1} (-1)^k = 1 \pmod p$ and (since $\binom{2m}{m} \equiv 0 \pmod p$
   for $(p-1)/2 < m < p$) only $k = (p-1)/2$ survives in $c(p-1)$, yielding
   $c(p-1) \equiv (-1)^{(p-1)/2} \pmod p$.
-/

@[expose] public section

namespace OeisA228304

open Matrix

/-- Alternating sum of fourth powers of binomial coefficients:
$$a(n) = \sum_{k=0}^n \binom{n}{k}^4 (-1)^k.$$ -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 4

/-- Auxiliary sequence:
$$c(n) = \sum_{k=0}^n (-1)^k \binom{n}{k}^2 \binom{2k}{k} \binom{2(n-k)}{n-k}.$$ -/
def c (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((2 * k).choose k : ℤ) *
      ((2 * (n - k)).choose (n - k) : ℤ)

private lemma sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1 : ℤˣ) ^ (n / 2) := by
  let sw (k : ℕ) : Equiv.Perm (Fin n) :=
    if h : k < n then Equiv.swap ⟨k, h⟩ ⟨n - 1 - k, by omega⟩ else 1
  have hprod : ∀ m ≤ n / 2, ∀ x : Fin n,
      (((List.range m).map sw).prod) x =
        if x.val < m ∨ n - m ≤ x.val then Fin.rev x else x := by
    intro m hm
    induction m with
    | zero =>
      intro x
      simp
    | succ m ih =>
      intro x
      rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, Equiv.Perm.mul_apply]
      have hmn : m < n := by omega
      have hsw : sw m = Equiv.swap ⟨m, hmn⟩ ⟨n - 1 - m, by omega⟩ := dite_eq_left hmn
      rw [hsw, ih (by omega)]
      by_cases hx1 : x = ⟨m, hmn⟩
      · subst hx1
        rw [Equiv.swap_apply_left]
        have hcond1 : ¬ (n - 1 - m < m ∨ n - m ≤ n - 1 - m) := by omega
        have hcond2 : m < m + 1 ∨ n - (m + 1) ≤ m := by omega
        simp only [hcond1, ↓reduceIte, hcond2]
        ext; simp [Fin.val_rev]; omega
      · by_cases hx2 : x = ⟨n - 1 - m, by omega⟩
        · subst hx2
          rw [Equiv.swap_apply_right]
          have hcond1 : ¬ (m < m ∨ n - m ≤ m) := by omega
          have hcond2 : n - 1 - m < m + 1 ∨ n - (m + 1) ≤ n - 1 - m := by omega
          simp only [hcond1, ↓reduceIte, hcond2]
          ext; simp [Fin.val_rev]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          have hxv1 : x.val ≠ m := fun h => hx1 (Fin.ext h)
          have hxv2 : x.val ≠ n - 1 - m := fun h => hx2 (Fin.ext h)
          have hiff : (x.val < m ∨ n - m ≤ x.val) ↔ (x.val < m + 1 ∨ n - (m + 1) ≤ x.val) := by
            omega
          exact if_congr hiff rfl rfl
  have hrev_eq : ((List.range (n / 2)).map sw).prod = (Fin.revPerm : Equiv.Perm (Fin n)) := by
    ext x
    rw [hprod (n / 2) le_rfl x, Fin.revPerm_apply]
    split_ifs with h
    · rfl
    · simp only [Fin.val_rev]
      omega
  rw [← hrev_eq, Equiv.Perm.sign_prod_list_swap]
  · simp
  · intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    have hkn : k < n := by omega
    refine ⟨⟨k, hkn⟩, ⟨n - 1 - k, by omega⟩, ?_, dite_eq_left hkn⟩
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega

private lemma det_antiTriangular_hankel {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (f : ℕ → ℤ) (hzero : ∀ n, p ≤ n → n < 2 * p → (f n : ZMod p) = 0) :
    let M : Matrix (Fin p) (Fin p) ℤ := fun i j => f (i.val + j.val)
    ((M.det : ℤ) : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) * (f (p - 1) : ZMod p) := by
  intro M
  let M' : Matrix (Fin p) (Fin p) (ZMod p) := M.map (Int.castRingHom (ZMod p))
  have hdet_map : ((M.det : ℤ) : ZMod p) = M'.det := by
    simpa [M'] using (Int.castRingHom (ZMod p)).map_det M
  rw [hdet_map, Matrix.det_apply]
  have hsingle : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin p))),
      σ ≠ Fin.revPerm → Equiv.Perm.sign σ • ∏ i : Fin p, M' (σ i) i = 0 := by
    intro σ _ hne
    suffices hprod0 : ∏ i : Fin p, M' (σ i) i = 0 by simp [hprod0]
    by_contra hprod_ne
    have hlt : ∀ i : Fin p, (σ i).val + i.val < p := by
      intro i
      by_contra hge
      push Not at hge
      have hi0 : M' (σ i) i = 0 := hzero _ hge (by omega)
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) hi0)
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin p)), (σ i).val ≤ (Fin.rev i).val := by
      intro i _
      have := hlt i
      rw [Fin.val_rev]
      omega
    have hsum_eq : ∑ i : Fin p, (σ i).val = ∑ i : Fin p, (Fin.rev i).val := by
      rw [Equiv.sum_comp σ (fun x : Fin p => x.val),
        ← Equiv.sum_comp Fin.revPerm (fun x : Fin p => x.val)]
      rfl
    have heq_all := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
    apply hne
    ext i
    exact heq_all i (Finset.mem_univ i)
  rw [Finset.sum_eq_single Fin.revPerm hsingle (fun h => absurd (Finset.mem_univ _) h)]
  have hprod_diag : ∏ i : Fin p, M' (Fin.revPerm i) i = (f (p - 1) : ZMod p) ^ p := by
    have hterm : ∀ i : Fin p, M' (Fin.revPerm i) i = (f (p - 1) : ZMod p) := by
      intro i
      show (f ((Fin.rev i).val + i.val) : ZMod p) = (f (p - 1) : ZMod p)
      rw [Fin.val_rev]
      congr 2
      omega
    rw [Finset.prod_congr rfl (fun i _ => hterm i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hprod_diag, ZMod.pow_card, Units.smul_def, zsmul_eq_mul, sign_revPerm]
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  rw [hdiv]
  simp

private lemma choose_pred_prime_zmod (p : ℕ) [Fact p.Prime] :
    ∀ k ≤ p - 1, ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hrel : (p - 1).choose (k + 1) * (k + 1) = (p - 1).choose k * (p - 1 - k) := by
      have h := Nat.choose_succ_right_eq (p - 1) k
      linarith
    have hcast : ((p - 1).choose (k + 1) : ZMod p) * ((k + 1 : ℕ) : ZMod p) =
        ((p - 1).choose k : ZMod p) * ((p - 1 - k : ℕ) : ZMod p) := by
      simpa only [Nat.cast_mul] using congrArg ((↑) : ℕ → ZMod p) hrel
    have hsub : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
      have h1 : (p - 1 - k) + (k + 1) = p := by omega
      have h2 : ((p - 1 - k : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = (p : ZMod p) := by
        simpa only [Nat.cast_add] using congrArg ((↑) : ℕ → ZMod p) h1
      rw [ZMod.natCast_self] at h2
      exact eq_neg_of_add_eq_zero_left h2
    rw [ih (by omega), hsub] at hcast
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hmul : ((p - 1).choose (k + 1) : ZMod p) * ((k + 1 : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (k + 1) * ((k + 1 : ℕ) : ZMod p) := by
      rw [hcast, pow_succ]
      ring
    exact mul_right_cancel₀ hk1_ne hmul

private lemma choose_zmod_zero_of_lt {p n k : ℕ} [Fact p.Prime]
    (hn1 : p ≤ n) (hn2 : n < 2 * p) (hk1 : n - p < k) (hk2 : k < p) :
    (n.choose k : ZMod p) = 0 := by
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  have hcast : (n.choose k : ZMod p) =
      (((n % p).choose (k % p) * (n / p).choose (k / p) : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc
  have hnp : n % p = n - p := by
    have : n = p + (n - p) := by omega
    conv_lhs => rw [this]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hkp : k % p = k := Nat.mod_eq_of_lt hk2
  rw [hcast, hnp, hkp, Nat.choose_eq_zero_of_lt hk1]
  simp

private lemma choose_prime_add_left_zmod {p r k : ℕ} [Fact p.Prime] (hr : r < p) (hk : k ≤ r) :
    ((p + r).choose k : ZMod p) = (r.choose k : ZMod p) := by
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p + r) (k := k)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc
  have h1 : (p + r) % p = r := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  have h2 : k % p = k := Nat.mod_eq_of_lt (by omega)
  have h3 : k / p = 0 := Nat.div_eq_of_lt (by omega)
  rw [hcast, h1, h2, h3, Nat.choose_zero_right, mul_one]

private lemma choose_prime_add_both_zmod {p r k : ℕ} [Fact p.Prime] (hr : r < p) (hk : k ≤ r) :
    ((p + r).choose (p + k) : ZMod p) = (r.choose k : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p + r) (k := p + k)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc
  have h1 : (p + r) % p = r := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hr]
  have h2 : (p + k) % p = k := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : (p + r) / p = 1 := by
    rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt hr]
  have h4 : (p + k) / p = 1 := by
    rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt (by omega)]
  rw [hcast, h1, h2, h3, h4, Nat.choose_self, mul_one]

private lemma central_binom_zmod_zero {p m : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (hm1 : (p - 1) / 2 < m) (hm2 : m < p) :
    ((2 * m).choose m : ZMod p) = 0 := by
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  exact choose_zmod_zero_of_lt (by omega) (by omega) (by omega) hm2

private lemma central_binom_prime_add_zmod {p m : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (hm : m < p) :
    ((2 * (p + m)).choose (p + m) : ZMod p) = 2 * ((2 * m).choose m : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 2 * (p + m)) (k := p + m)
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc
  have hk_mod : (p + m) % p = m := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hm]
  have hk_div : (p + m) / p = 1 := by rw [Nat.add_div_left _ hp.pos, Nat.div_eq_of_lt hm]
  by_cases h2m : 2 * m < p
  · have hn_mod : 2 * (p + m) % p = 2 * m := by
      rw [show 2 * (p + m) = p * 2 + 2 * m by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt h2m]
    have hn_div : 2 * (p + m) / p = 2 := by
      rw [show 2 * (p + m) = p * 2 + 2 * m by omega, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt h2m, add_zero]
    rw [hcast, hn_mod, hk_mod, hn_div, hk_div]
    norm_num [Nat.choose_one_right]
    ring
  · push Not at h2m
    have hmid : (p - 1) / 2 < m := by omega
    rw [central_binom_zmod_zero hodd hmid hm, mul_zero]
    have hn_mod : 2 * (p + m) % p = 2 * m - p := by
      rw [show 2 * (p + m) = p * 3 + (2 * m - p) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega)]
    rw [hcast, hn_mod, hk_mod, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma sum_neg_one_pow_odd {R : Type*} [Ring R] (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), (-1 : R) ^ k = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : (-1 : R) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    have h2 : (-1 : R) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      simp [pow_mul]
    rw [h1, h2]
    simp

private lemma a_pred_prime_zmod {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) :
    (a (p - 1) : ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  unfold a
  rw [Nat.sub_add_cancel hp.pos]
  push_cast
  have hterm : ∀ k ∈ Finset.range p,
      (-1 : ZMod p) ^ k * ((p - 1).choose k : ZMod p) ^ 4 = (-1 : ZMod p) ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [choose_pred_prime_zmod p k (by omega), ← pow_mul]
    have h4 : (-1 : ZMod p) ^ (k * 4) = 1 := by
      rw [show k * 4 = 2 * (2 * k) by ring, pow_mul]
      norm_num
    rw [h4, mul_one]
  rw [Finset.sum_congr rfl hterm]
  have hrange : Finset.range p = Finset.range (2 * (p / 2) + 1) := by
    congr 1
    omega
  rw [hrange]
  exact sum_neg_one_pow_odd (p / 2)

private lemma a_zmod_zero_of_ge {p n : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (hn1 : p ≤ n) (hn2 : n < 2 * p) :
    (a n : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  set r := n - p
  have hn_eq : n = p + r := by omega
  have hr : r < p := by omega
  unfold a
  rw [hn_eq, show p + r + 1 = p + (r + 1) by omega]
  push_cast
  rw [Finset.sum_range_add]
  have hrange : Finset.range p = Finset.range ((r + 1) + (p - (r + 1))) := by
    congr 1
    omega
  rw [hrange, Finset.sum_range_add]
  have hmid : ∑ x ∈ Finset.range (p - (r + 1)),
      (-1 : ZMod p) ^ (r + 1 + x) * ((p + r).choose (r + 1 + x) : ZMod p) ^ 4 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_range] at hx
    have h0 := choose_zmod_zero_of_lt (p := p) (n := p + r) (k := r + 1 + x)
      (by omega) (by omega) (by omega) (by omega)
    simp [h0]
  rw [hmid, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [choose_prime_add_left_zmod hr (by omega), choose_prime_add_both_zmod hr (by omega), pow_add]
  have hneg : (-1 : ZMod p) ^ p = -1 :=
    Odd.neg_one_pow ⟨p / 2, by omega⟩
  rw [hneg]
  ring

private lemma c_pred_prime_zmod {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) :
    (c (p - 1) : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  set m := (p - 1) / 2
  have hm_eq : p - 1 = 2 * m := by omega
  unfold c
  rw [Nat.sub_add_cancel hp.pos]
  push_cast
  rw [Finset.sum_eq_single m]
  · have hsub : p - 1 - m = m := by omega
    rw [hsub, ← hm_eq]
    have hch := choose_pred_prime_zmod p m (by omega)
    rw [hch, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    have hexp : m + m * 2 + m + m = m + 2 * (2 * m) := by ring
    rw [hexp, pow_add, pow_mul]
    norm_num
  · intro k hk hne
    rw [Finset.mem_range] at hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := central_binom_zmod_zero (p := p) (m := p - 1 - k) hodd (by omega) (by omega)
      simp [h0]
    · have h0 := central_binom_zmod_zero (p := p) (m := k) hodd (by omega) hk
      simp [h0]
  · intro hm_not
    exfalso
    exact hm_not (Finset.mem_range.mpr (by omega))

private lemma c_zmod_zero_of_ge {p n : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (hn1 : p ≤ n) (hn2 : n < 2 * p) :
    (c n : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hodd
    · exact h
  set r := n - p
  have hn_eq : n = p + r := by omega
  have hr : r < p := by omega
  unfold c
  rw [hn_eq, show p + r + 1 = p + (r + 1) by omega]
  push_cast
  rw [Finset.sum_range_add]
  have hrange : Finset.range p = Finset.range ((r + 1) + (p - (r + 1))) := by
    congr 1
    omega
  rw [hrange, Finset.sum_range_add]
  have hmid : ∑ x ∈ Finset.range (p - (r + 1)),
      (-1 : ZMod p) ^ (r + 1 + x) * ((p + r).choose (r + 1 + x) : ZMod p) ^ 2 *
        ((2 * (r + 1 + x)).choose (r + 1 + x) : ZMod p) *
        ((2 * (p + r - (r + 1 + x))).choose (p + r - (r + 1 + x)) : ZMod p) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_range] at hx
    have h0 := choose_zmod_zero_of_lt (p := p) (n := p + r) (k := r + 1 + x)
      (by omega) (by omega) (by omega) (by omega)
    simp [h0]
  rw [hmid, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hsub1 : p + r - j = p + (r - j) := by omega
  have hsub2 : p + r - (p + j) = r - j := by omega
  rw [hsub1, hsub2,
    choose_prime_add_left_zmod hr (by omega),
    choose_prime_add_both_zmod hr (by omega),
    central_binom_prime_add_zmod hodd (by omega : r - j < p),
    central_binom_prime_add_zmod hodd (by omega : j < p),
    pow_add]
  have hneg : (-1 : ZMod p) ^ p = -1 :=
    Odd.neg_one_pow ⟨p / 2, by omega⟩
  rw [hneg]
  ring

/--
Conjecture: Let $p$ be any odd prime, and let $A(p)$ be the $p \times p$ determinant with
$(i,j)$-entry equal to $a(i+j)$ for all $i, j = 0, \dots, p-1$. Then
$A(p) \equiv (-1)^{(p-1)/2} \pmod p$.
-/
theorem conjecture_1 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let A : Matrix (Fin p) (Fin p) ℤ := fun i j => a (i.val + j.val)
    A.det ≡ (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  intro A
  rw [← ZMod.intCast_eq_intCast_iff]
  have hdet := det_antiTriangular_hankel (p := p) hodd a
    (fun n hn1 hn2 => a_zmod_zero_of_ge hodd hn1 hn2)
  rw [hdet, a_pred_prime_zmod hodd, mul_one]
  push_cast
  rfl

/--
Conjecture: Let $p$ be any odd prime, and let $C(p)$ be the $p \times p$ determinant with
$(i,j)$-entry equal to $c(i+j)$ for all $i, j = 0, \dots, p-1$. Then $C(p) \equiv 1 \pmod p$.
-/
theorem conjecture_2 (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let C : Matrix (Fin p) (Fin p) ℤ := fun i j => c (i.val + j.val)
    C.det ≡ 1 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  intro C
  rw [← ZMod.intCast_eq_intCast_iff]
  have hdet := det_antiTriangular_hankel (p := p) hodd c
    (fun n hn1 hn2 => c_zmod_zero_of_ge hodd hn1 hn2)
  rw [hdet, c_pred_prime_zmod hodd]
  have hsq : (-1 : ZMod p) ^ ((p - 1) / 2) * (-1 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  simpa using hsq

end OeisA228304
