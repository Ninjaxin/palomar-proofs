/-
Copyright 2026 Yuji Tsuzuki and The Formal Conjectures Authors.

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

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Tactic

/-!
# Asymptotic Existence of Weighing Matrices $W(4m, w)$ (Eades 1976; Geramita–Seberry Thm. 7.17)

Complete Lean 4 proof of `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`.
-/

@[expose] public section

namespace WeighingMatrix

/-- `W` is a **weighing matrix** $W(n, w)$ of order $n$ and weight $w$ if its entries lie in
$\{-1, 0, 1\}$ and $W W^{\mathsf{T}} = w I_n$. -/
def IsWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • 1

private theorem isWeighingMatrix_zero (n : ℕ) : IsWeighingMatrix (n := n) 0 0 :=
  ⟨fun _ _ => .inr (.inl rfl), by simp⟩

private theorem isWeighingMatrix_one (n : ℕ) : IsWeighingMatrix (n := n) 1 1 := by
  refine ⟨fun i j => ?_, by simp⟩
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

section AsymptoticProof

open scoped Matrix Kronecker

private def IsWeighingMatrixOn {α : Type*} [Fintype α] [DecidableEq α]
    (w : ℕ) (W : Matrix α α ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • 1

private lemma isWeighingMatrixOn_submatrix_equiv {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {w : ℕ} {W : Matrix α α ℤ} (hW : IsWeighingMatrixOn w W) (e : β ≃ α) :
    IsWeighingMatrixOn w (W.submatrix e e) := by
  refine ⟨fun i j => hW.1 (e i) (e j), ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hW.2]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    e.injective.eq_iff]

private lemma isWeighingMatrix_finCongr {m n w : ℕ} (h : m = n)
    (hW : ∃ W, IsWeighingMatrix (n := m) w W) :
    ∃ W, IsWeighingMatrix (n := n) w W := by
  subst h; exact hW

private lemma isWeighingMatrix_add {n₁ n₂ w : ℕ}
    {W₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {W₂ : Matrix (Fin n₂) (Fin n₂) ℤ}
    (h₁ : IsWeighingMatrix w W₁) (h₂ : IsWeighingMatrix w W₂) :
    ∃ W, IsWeighingMatrix (n := n₁ + n₂) w W := by
  let M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ := Matrix.fromBlocks W₁ 0 0 W₂
  have hM : IsWeighingMatrixOn w M := by
    refine ⟨?_, ?_⟩
    · intro i j
      cases i <;> cases j
      · exact h₁.1 _ _
      · exact .inr (.inl rfl)
      · exact .inr (.inl rfl)
      · exact h₂.1 _ _
    · dsimp only [M]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp [h₁.2, h₂.2, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  exact ⟨M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    isWeighingMatrixOn_submatrix_equiv hM finSumFinEquiv.symm⟩

private lemma isWeighingMatrix_mul_left {n w : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : IsWeighingMatrix w W) (a : ℕ) :
    ∃ W', IsWeighingMatrix (n := a * n) w W' := by
  induction a with
  | zero =>
    rw [zero_mul]
    refine ⟨0, fun i _ => Fin.elim0 i, ?_⟩
    ext i; exact Fin.elim0 i
  | succ k ih =>
    rcases ih with ⟨Wk, hWk⟩
    rw [Nat.succ_mul]
    exact isWeighingMatrix_add hWk hW

/-- A family of `s` symmetric `n × n` matrices over `{-1, 0, 1}` with pairwise disjoint supports
that square to the identity and pairwise anti-commute. -/
private structure CliffordFamily (s n : ℕ) where
  B : Fin s → Matrix (Fin n) (Fin n) ℤ
  hent : ∀ k i j, B k i j = -1 ∨ B k i j = 0 ∨ B k i j = 1
  hdisj : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ i j, B k₁ i j = 0 ∨ B k₂ i j = 0
  hsymm : ∀ k, (B k)ᵀ = B k
  hsq : ∀ k, B k * B k = 1
  hanti : ∀ k₁ k₂, k₁ ≠ k₂ → B k₁ * B k₂ + B k₂ * B k₁ = 0

private def cliffordFamily_base : CliffordFamily 1 1 where
  B _ := 1
  hent _ i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  hdisj k₁ k₂ hne := (hne (Subsingleton.elim k₁ k₂)).elim
  hsymm _ := Matrix.transpose_one
  hsq _ := Matrix.mul_one 1
  hanti k₁ k₂ hne := (hne (Subsingleton.elim k₁ k₂)).elim

private def cliffordFamily_step {s n : ℕ} (F : CliffordFamily s n) :
    CliffordFamily (s + 1) (2 * n) := by
  let e : Fin (2 * n) ≃ Fin n ⊕ Fin n := (finCongr (two_mul n)).trans finSumFinEquiv.symm
  let raw : Fin (s + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ := fun k =>
    if h : k.val < s then
      Matrix.fromBlocks (F.B ⟨k.val, h⟩) 0 0 (-F.B ⟨k.val, h⟩)
    else
      Matrix.fromBlocks 0 1 1 0
  refine
    { B := fun k => (raw k).submatrix e e
      hent := ?_
      hdisj := ?_
      hsymm := ?_
      hsq := ?_
      hanti := ?_ }
  · intro k i j
    change raw k (e i) (e j) = -1 ∨ raw k (e i) (e j) = 0 ∨ raw k (e i) (e j) = 1
    dsimp only [raw]
    split_ifs with h
    · rcases e i with a | a <;> rcases e j with b | b
      · exact F.hent ⟨k.val, h⟩ a b
      · exact .inr (.inl rfl)
      · exact .inr (.inl rfl)
      · rcases F.hent ⟨k.val, h⟩ a b with h1 | h1 | h1 <;> simp [h1]
    · rcases e i with a | a <;> rcases e j with b | b
      · exact .inr (.inl rfl)
      · by_cases hab : a = b <;> simp [hab]
      · by_cases hab : a = b <;> simp [hab]
      · exact .inr (.inl rfl)
  · intro k₁ k₂ hne i j
    change raw k₁ (e i) (e j) = 0 ∨ raw k₂ (e i) (e j) = 0
    dsimp only [raw]
    split_ifs with h₁ h₂
    · have hne' : (⟨k₁.val, h₁⟩ : Fin s) ≠ ⟨k₂.val, h₂⟩ := fun heq =>
        hne (Fin.ext (by injection heq))
      rcases e i with a | a <;> rcases e j with b | b
      · exact F.hdisj _ _ hne' a b
      · exact .inl rfl
      · exact .inl rfl
      · rcases F.hdisj _ _ hne' a b with h0 | h0 <;> simp [h0]
    · rcases e i with a | a <;> rcases e j with b | b <;> simp
    · rcases e i with a | a <;> rcases e j with b | b <;> simp
    · exfalso; apply hne; apply Fin.ext; omega
  · intro k
    rw [Matrix.transpose_submatrix]
    congr 1
    dsimp only [raw]
    split_ifs with h
    · rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_neg, F.hsymm]
    · rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one]
  · intro k
    rw [Matrix.submatrix_mul_equiv]
    have hraw : raw k * raw k = 1 := by
      dsimp only [raw]
      split_ifs with h
      · rw [Matrix.fromBlocks_multiply]
        simp [F.hsq, Matrix.fromBlocks_one]
      · rw [Matrix.fromBlocks_multiply]
        simp [Matrix.fromBlocks_one]
    rw [hraw, Matrix.submatrix_one_equiv]
  · intro k₁ k₂ hne
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    have hraw : raw k₁ * raw k₂ + raw k₂ * raw k₁ = 0 := by
      dsimp only [raw]
      split_ifs with h₁ h₂
      · have hne' : (⟨k₁.val, h₁⟩ : Fin s) ≠ ⟨k₂.val, h₂⟩ := fun heq =>
          hne (Fin.ext (by injection heq))
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
        simp [F.hanti _ _ hne', Matrix.fromBlocks_zero]
      · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
        simp [Matrix.fromBlocks_zero]
      · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
        simp [Matrix.fromBlocks_zero]
      · exfalso; apply hne; apply Fin.ext; omega
    ext i j
    exact congrArg (fun M => M (e i) (e j)) hraw

private lemma cliffordFamily_pow (s : ℕ) : Nonempty (CliffordFamily (s + 1) (2 ^ s)) := by
  induction s with
  | zero => exact ⟨cliffordFamily_base⟩
  | succ k ih =>
    rcases ih with ⟨F⟩
    let G := cliffordFamily_step F
    let e : Fin (2 ^ (k + 1)) ≃ Fin (2 * 2 ^ k) := finCongr (pow_succ' 2 k)
    refine ⟨{
      B := fun r => (G.B r).submatrix e e
      hent := fun r i j => G.hent r (e i) (e j)
      hdisj := fun r₁ r₂ hne i j => G.hdisj r₁ r₂ hne (e i) (e j)
      hsymm := fun r => by rw [Matrix.transpose_submatrix, G.hsymm]
      hsq := fun r => by rw [Matrix.submatrix_mul_equiv, G.hsq, Matrix.submatrix_one_equiv]
      hanti := fun r₁ r₂ hne => by
        rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
        ext i j
        exact congrArg (fun M => M (e i) (e j)) (G.hanti r₁ r₂ hne)
    }⟩

private lemma exists_weighingMatrix_four_mul_two_pow (w : ℕ) :
    ∃ W, IsWeighingMatrix (n := 4 * 2 ^ w) w W := by
  obtain ⟨F⟩ := cliffordFamily_pow (w + 2)
  have hpow : 2 ^ (w + 2) = 4 * 2 ^ w := by ring
  refine isWeighingMatrix_finCongr hpow ?_
  let B : Fin w → Matrix (Fin (2 ^ (w + 2))) (Fin (2 ^ (w + 2))) ℤ :=
    fun k => F.B ⟨k.val, by omega⟩
  let W : Matrix (Fin (2 ^ (w + 2))) (Fin (2 ^ (w + 2))) ℤ := ∑ k : Fin w, B k
  refine ⟨W, ?_, ?_⟩
  · intro i j
    by_cases hex : ∃ k₀ : Fin w, B k₀ i j ≠ 0
    · rcases hex with ⟨k₀, hk₀⟩
      have hsum : W i j = B k₀ i j := by
        dsimp only [W]
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_single k₀ ?_ (by simp)
        intro k _ hk
        have hk' : (⟨k.val, by omega⟩ : Fin (w + 3)) ≠ ⟨k₀.val, by omega⟩ :=
          fun h => hk (Fin.ext (by injection h))
        exact (F.hdisj _ _ hk' i j).resolve_right hk₀
      rw [hsum]
      exact F.hent _ i j
    · push Not at hex
      right; left
      dsimp only [W]
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun k _ => hex k
  · have hW_symm : Wᵀ = W := by
      dsimp only [W]
      rw [Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun k _ => F.hsymm _
    rw [hW_symm]
    have h2 : W * W + W * W = (2 * (w : ℤ)) • (1 : Matrix (Fin (2 ^ (w + 2))) _ ℤ) := by
      have hmul : W * W = ∑ k : Fin w, ∑ l : Fin w, B k * B l := by
        dsimp only [W]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
      have hswap : ∑ k : Fin w, ∑ l : Fin w, B k * B l =
          ∑ k : Fin w, ∑ l : Fin w, B l * B k := Finset.sum_comm
      calc W * W + W * W
          = (∑ k : Fin w, ∑ l : Fin w, B k * B l) +
            (∑ k : Fin w, ∑ l : Fin w, B l * B k) := by rw [hmul, ← hswap]
        _ = ∑ k : Fin w, ∑ l : Fin w, (B k * B l + B l * B k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => (Finset.sum_add_distrib).symm
        _ = ∑ k : Fin w, (B k * B k + B k * B k) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_eq_single k ?_ (by simp)
            intro l _ hlk
            have hlk' : (⟨k.val, by omega⟩ : Fin (w + 3)) ≠ ⟨l.val, by omega⟩ :=
              fun h => hlk (Fin.ext (by injection h)).symm
            exact F.hanti _ _ hlk'
        _ = ∑ _k : Fin w, ((2 : ℤ) • (1 : Matrix (Fin (2 ^ (w + 2))) _ ℤ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [F.hsq, two_smul]
        _ = (2 * (w : ℤ)) • (1 : Matrix (Fin (2 ^ (w + 2))) _ ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← smul_assoc]
            ext i j
            simp [mul_comm]
    ext i j
    have hij := congrArg (fun M => M i j) h2
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linarith

/-- An odd-order weighing matrix $A$ of weight $w$ together with an involution $\sigma$
conjugating $A$ to $A^{\mathsf{T}}$. -/
private structure OddSymWeighing (w : ℕ) where
  n : ℕ
  hn_odd : Odd n
  A : Matrix (Fin n) (Fin n) ℤ
  σ : Equiv.Perm (Fin n)
  hσ_inv : ∀ i, σ (σ i) = i
  hA_weigh : IsWeighingMatrix w A
  hA_sym : ∀ i j, A (σ i) (σ j) = A j i

private def oddSymWeighing_zero : OddSymWeighing 0 where
  n := 1
  hn_odd := ⟨0, rfl⟩
  A := 0
  σ := Equiv.refl _
  hσ_inv _ := rfl
  hA_weigh := isWeighingMatrix_zero 1
  hA_sym _ _ := rfl

private def oddSymWeighing_one : OddSymWeighing 1 where
  n := 1
  hn_odd := ⟨0, rfl⟩
  A := 1
  σ := Equiv.refl _
  hσ_inv _ := rfl
  hA_weigh := isWeighingMatrix_one 1
  hA_sym i j := by by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

private def oddSymWeighing_of_circulant {n w : ℕ} [NeZero n] (hn_odd : Odd n) (c : ZMod n → ℤ)
    (hent : ∀ u, c u = -1 ∨ c u = 0 ∨ c u = 1)
    (hdiag : ∑ u : ZMod n, c u * c u = (w : ℤ))
    (hoff : ∀ d : ZMod n, d ≠ 0 → ∑ u : ZMod n, c u * c (u + d) = 0) :
    OddSymWeighing w := by
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let Az : Matrix (ZMod n) (ZMod n) ℤ := fun i j => c (j - i)
  have hAz : IsWeighingMatrixOn w Az := by
    refine ⟨fun i j => hent (j - i), ?_⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    change ∑ k : ZMod n, c (k - i) * c (k - j) = (w : ℤ) * if i = j then 1 else 0
    have hshift : ∑ k : ZMod n, c (k - i) * c (k - j) =
        ∑ u : ZMod n, c u * c (u + (i - j)) := by
      refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k => ?_
      simp only [Equiv.subRight_apply]
      congr 2
      ring
    rw [hshift]
    by_cases hij : i = j
    · subst hij
      simp [hdiag]
    · have hne : i - j ≠ 0 := sub_ne_zero.mpr hij
      simp [hij, hoff (i - j) hne]
  let σz : Equiv.Perm (ZMod n) := Equiv.neg (ZMod n)
  let σ : Equiv.Perm (Fin n) := (e.trans σz).trans e.symm
  refine
    { n := n
      hn_odd := hn_odd
      A := Az.submatrix e e
      σ := σ
      hσ_inv := fun i => by simp [σ, σz]
      hA_weigh := isWeighingMatrixOn_submatrix_equiv hAz e
      hA_sym := fun i j => ?_ }
  change c (e (σ j) - e (σ i)) = c (e i - e j)
  have h1 : e (σ j) = -e j := by simp [σ, σz]
  have h2 : e (σ i) = -e i := by simp [σ, σz]
  rw [h1, h2]
  congr 1
  ring

private def oddSymWeighing_four : OddSymWeighing 4 :=
  oddSymWeighing_of_circulant (n := 7) ⟨3, rfl⟩
    (fun u => match u.val with | 0 => -1 | 1 => 1 | 2 => 1 | 4 => 1 | _ => 0)
    (by decide) (by decide) (by decide)

private lemma oddSymWeighing_prime_sq (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) :
    Nonempty (OddSymWeighing (p ^ 2)) := by
  open scoped Classical in
  have hp : p.Prime := Fact.out
  set m : ℕ := p ^ 2 + p + 1
  have hm_odd : Odd m := by
    refine ⟨p * (p + 1) / 2, ?_⟩
    have heven : Even (p * (p + 1)) := Nat.even_mul_succ_self p
    rcases heven with ⟨t, ht⟩
    have h1 : m = p * (p + 1) + 1 := by dsimp only [m]; ring
    omega
  have : NeZero m := ⟨by dsimp only [m]; positivity⟩
  set K := GaloisField p 3
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 3 (by decide)
  have hcardKu : Fintype.card Kˣ = (p - 1) * m := by
    rw [Fintype.card_units, hcardK]
    have hle3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    have h1 : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
      zify [hp.one_le, hle3]
      ring
    exact h1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = (p - 1) * m :=
    ((orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card).trans hcardKu
  have hroot_zmod : ∀ x : K, x ^ p = x → ∃ a : ZMod p, algebraMap (ZMod p) K a = x := by
    intro x hxp
    by_contra hnot
    let S : Finset K := Finset.univ.image (algebraMap (ZMod p) K)
    have hx_not : x ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
      exact hnot
    let P : Polynomial K := Polynomial.X ^ p - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f => Polynomial.coeff f p) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ↓reduceIte, Polynomial.coeff_zero] at hc
      have hne1 : p ≠ 1 := hp.ne_one
      simp [hne1.symm] at hc
    have hP_deg : P.natDegree ≤ p := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · simp; exact hp.one_le
    have hsub : (insert x S).val ⊆ P.roots := by
      intro y hy
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      have hy' : y ∈ insert x S := hy
      rw [Finset.mem_insert] at hy'
      rcases hy' with rfl | hyS
      · exact hxp
      · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hyS
        rcases hyS with ⟨a, rfl⟩
        rw [← map_pow, ZMod.pow_card]
    have hcard_ins : (insert x S).card = p + 1 := by
      rw [Finset.card_insert_of_notMem hx_not,
        Finset.card_image_of_injective _ (RingHom.injective _),
        Finset.card_univ, ZMod.card]
    have hle := Polynomial.card_le_degree_of_subset_roots hsub
    omega
  have hgm_pow : ((g ^ m : Kˣ) : K) ^ p = ((g ^ m : Kˣ) : K) := by
    have h1 : (g ^ m) ^ (p - 1) = 1 := by
      rw [← pow_mul, mul_comm, ← hord, pow_orderOf_eq_one]
    have h1K : ((g ^ m : Kˣ) : K) ^ (p - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have hp1 : 1 ≤ p := hp.one_le
    calc ((g ^ m : Kˣ) : K) ^ p
        = ((g ^ m : Kˣ) : K) ^ (p - 1 + 1) := by congr 1; omega
      _ = ((g ^ m : Kˣ) : K) ^ (p - 1) * ((g ^ m : Kˣ) : K) := pow_succ _ _
      _ = ((g ^ m : Kˣ) : K) := by rw [h1K, one_mul]
  obtain ⟨ω, hω⟩ := hroot_zmod ((g ^ m : Kˣ) : K) hgm_pow
  have hω_ne : ω ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hω
    exact Units.ne_zero (g ^ m) hω.symm
  let tr : K →ₗ[ZMod p] ZMod p := Algebra.trace (ZMod p) K
  let χ : MulChar (ZMod p) ℤ := quadraticChar (ZMod p)
  have hchar_ne : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp_odd
  have hper : ∀ k : ℕ, χ (tr ((g ^ (2 * (k % m)) : Kˣ) : K)) =
      χ (tr ((g ^ (2 * k) : Kˣ) : K)) := by
    intro k
    have hk : k = k % m + m * (k / m) := (Nat.mod_add_div k m).symm
    have hpow_eq : ((g ^ (2 * k) : Kˣ) : K) =
        algebraMap (ZMod p) K ((ω ^ 2) ^ (k / m)) * ((g ^ (2 * (k % m)) : Kˣ) : K) := by
      have h1 : g ^ (2 * k) = g ^ (2 * (k % m)) * ((g ^ m) ^ 2) ^ (k / m) := by
        conv_lhs => rw [hk]
        rw [mul_add, pow_add, ← pow_mul, ← pow_mul]
        congr 2; ring
      have hω' : algebraMap (ZMod p) K ω = (g : K) ^ m := by
        simpa [Units.val_pow_eq_pow_val] using hω
      rw [h1]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      rw [← hω', map_pow, map_pow, mul_comm]
    rw [hpow_eq, ← Algebra.smul_def, tr.map_smul, smul_eq_mul, map_mul, map_pow,
      quadraticChar_sq_one' hω_ne, one_pow, one_mul]
  let c : ZMod m → ℤ := fun u => χ (tr ((g ^ (2 * u.val) : Kˣ) : K))
  have hc_add : ∀ u d : ZMod m,
      c (u + d) = χ (tr (((g ^ (2 * u.val) : Kˣ) : K) * ((g ^ (2 * d.val) : Kˣ) : K))) := by
    intro u d
    change χ (tr ((g ^ (2 * (u + d).val) : Kˣ) : K)) = _
    rw [ZMod.val_add, hper (u.val + d.val), mul_add, pow_add, Units.val_mul]
  have hcop2m : Nat.Coprime m 2 := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    rcases hm_odd with ⟨t, ht⟩
    omega
  have hg2_not_zmod : ∀ d : ZMod m, d ≠ 0 →
      ∀ a : ZMod p, algebraMap (ZMod p) K a ≠ ((g ^ (2 * d.val) : Kˣ) : K) := by
    intro d hd a ha
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ha
      exact Units.ne_zero _ ha.symm
    have hpow1 : (g ^ (2 * d.val)) ^ (p - 1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one, ← ha, ← map_pow,
        ZMod.pow_card_sub_one_eq_one ha0, map_one]
    rw [← pow_mul] at hpow1
    have hdvd : (p - 1) * m ∣ 2 * d.val * (p - 1) := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one hpow1
    have hdvd' : m ∣ 2 * d.val := by
      have h1 : (p - 1) * m ∣ (p - 1) * (2 * d.val) := by
        simpa [mul_comm] using hdvd
      have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
      exact (Nat.mul_dvd_mul_iff_left hp_pos).mp h1
    have hdvd_d : m ∣ d.val := hcop2m.dvd_of_dvd_mul_left hdvd'
    have hlt : d.val < m := d.val_lt
    have hd0 : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_d hlt
    exact hd ((ZMod.val_eq_zero d).mp hd0)
  let φ : (ZMod p)ˣ × ZMod m → Kˣ := fun ⟨a, u⟩ =>
    Units.map (algebraMap (ZMod p) K).toMonoidHom a * g ^ (2 * u.val)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ h
    dsimp only [φ] at h
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      have hgu : (g ^ (2 * u₁.val)) * (g ^ (2 * u₂.val))⁻¹ =
          Units.map (algebraMap (ZMod p) K).toMonoidHom (a₁⁻¹ * a₂) := by
        have h1 : Units.map (algebraMap (ZMod p) K).toMonoidHom a₁ * g ^ (2 * u₁.val) =
            Units.map (algebraMap (ZMod p) K).toMonoidHom a₂ * g ^ (2 * u₂.val) := h
        calc g ^ (2 * u₁.val) * (g ^ (2 * u₂.val))⁻¹
            = (Units.map (algebraMap (ZMod p) K).toMonoidHom a₁)⁻¹ *
              (Units.map (algebraMap (ZMod p) K).toMonoidHom a₁ * g ^ (2 * u₁.val)) *
              (g ^ (2 * u₂.val))⁻¹ := by group
          _ = (Units.map (algebraMap (ZMod p) K).toMonoidHom a₁)⁻¹ *
              (Units.map (algebraMap (ZMod p) K).toMonoidHom a₂ * g ^ (2 * u₂.val)) *
              (g ^ (2 * u₂.val))⁻¹ := by rw [h1]
          _ = Units.map (algebraMap (ZMod p) K).toMonoidHom (a₁⁻¹ * a₂) := by
              rw [map_mul, map_inv]; group
      have hpow1 : (g ^ (2 * u₁.val) * (g ^ (2 * u₂.val))⁻¹) ^ (p - 1) = 1 := by
        rw [hgu]
        apply Units.ext
        simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.coe_map]
        change (algebraMap (ZMod p) K ((a₁⁻¹ * a₂ : (ZMod p)ˣ) : ZMod p)) ^ (p - 1) = 1
        rw [← map_pow, ZMod.pow_card_sub_one_eq_one (Units.ne_zero _), map_one]
      have hdiv : ∀ x y : ℕ, x ≤ y → (g ^ (2 * y) * (g ^ (2 * x))⁻¹) ^ (p - 1) = 1 →
          m ∣ y - x := by
        intro x y hxy h1
        have hsub : g ^ (2 * y) * (g ^ (2 * x))⁻¹ = g ^ (2 * (y - x)) := by
          have : 2 * y = 2 * (y - x) + 2 * x := by omega
          rw [this, pow_add]; group
        rw [hsub, ← pow_mul] at h1
        have hdvd : (p - 1) * m ∣ 2 * (y - x) * (p - 1) := by
          rw [← hord]
          exact orderOf_dvd_of_pow_eq_one h1
        have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
        have hdvd' : m ∣ 2 * (y - x) :=
          (Nat.mul_dvd_mul_iff_left hp_pos).mp (by simpa [mul_comm] using hdvd)
        exact hcop2m.dvd_of_dvd_mul_left hdvd'
      have hval_eq : u₁.val = u₂.val := by
        rcases le_total u₂.val u₁.val with hle | hle
        · have hd := hdiv u₂.val u₁.val hle hpow1
          have h0 : u₁.val - u₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (by have := u₁.val_lt; omega)
          omega
        · have hpow1' : (g ^ (2 * u₂.val) * (g ^ (2 * u₁.val))⁻¹) ^ (p - 1) = 1 := by
            have hinv : g ^ (2 * u₂.val) * (g ^ (2 * u₁.val))⁻¹ =
                (g ^ (2 * u₁.val) * (g ^ (2 * u₂.val))⁻¹)⁻¹ := by group
            rw [hinv, inv_pow, hpow1, inv_one]
          have hd := hdiv u₁.val u₂.val hle hpow1'
          have h0 : u₂.val - u₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (by have := u₂.val_lt; omega)
          omega
      exact hne ((ZMod.val_injective m) hval_eq)
    subst hu_eq
    have ha_eq : Units.map (algebraMap (ZMod p) K).toMonoidHom a₁ =
        Units.map (algebraMap (ZMod p) K).toMonoidHom a₂ := mul_right_cancel h
    have ha_val : algebraMap (ZMod p) K (a₁ : ZMod p) = algebraMap (ZMod p) K (a₂ : ZMod p) :=
      congrArg Units.val ha_eq
    have ha : a₁ = a₂ := Units.ext (RingHom.injective _ ha_val)
    exact Prod.ext ha rfl
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hφ_inj, ?_⟩
    rw [Fintype.card_prod, ZMod.card_units, ZMod.card, hcardKu]
  have htr_nd : ∀ a : K, a ≠ 0 → ∃ b : K, tr (a * b) ≠ 0 := by
    intro a ha
    by_contra h
    push Not at h
    exact ha ((traceForm_nondegenerate (ZMod p) K).1 a h)
  have hautocorr : ∀ d : ZMod m,
      ((p - 1 : ℕ) : ℤ) * ∑ u : ZMod m, c u * c (u + d) =
        ∑ x : K, χ (tr x) * χ (tr (((g ^ (2 * d.val) : Kˣ) : K) * x)) := by
    intro d
    have h1 : ((p - 1 : ℕ) : ℤ) * ∑ u : ZMod m, c u * c (u + d) =
        ∑ a : (ZMod p)ˣ, ∑ u : ZMod m, c u * c (u + d) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units, nsmul_eq_mul]
    rw [h1, ← Fintype.sum_prod_type']
    have h2 : ∑ au : (ZMod p)ˣ × ZMod m, c au.2 * c (au.2 + d) =
        ∑ au : (ZMod p)ˣ × ZMod m,
          χ (tr ((φ au : Kˣ) : K)) * χ (tr (((g ^ (2 * d.val) : Kˣ) : K) * ((φ au : Kˣ) : K))) := by
      refine Finset.sum_congr rfl fun ⟨a, u⟩ _ => ?_
      have hsq : χ (a : ZMod p) * χ (a : ZMod p) = 1 := by
        rw [← sq]; exact quadraticChar_sq_one (Units.ne_zero a)
      have hφ1 : χ (tr ((φ (a, u) : Kˣ) : K)) = χ (a : ZMod p) * c u := by
        change χ (tr (algebraMap (ZMod p) K (a : ZMod p) * ((g ^ (2 * u.val) : Kˣ) : K))) =
          χ (a : ZMod p) * χ (tr ((g ^ (2 * u.val) : Kˣ) : K))
        rw [← Algebra.smul_def, tr.map_smul, smul_eq_mul, map_mul]
      have hφ2 : χ (tr (((g ^ (2 * d.val) : Kˣ) : K) * ((φ (a, u) : Kˣ) : K))) =
          χ (a : ZMod p) * c (u + d) := by
        rw [hc_add u d]
        change χ (tr (((g ^ (2 * d.val) : Kˣ) : K) *
            (algebraMap (ZMod p) K (a : ZMod p) * ((g ^ (2 * u.val) : Kˣ) : K)))) = _
        have hcomm : ((g ^ (2 * d.val) : Kˣ) : K) *
            (algebraMap (ZMod p) K (a : ZMod p) * ((g ^ (2 * u.val) : Kˣ) : K)) =
            algebraMap (ZMod p) K (a : ZMod p) *
            (((g ^ (2 * u.val) : Kˣ) : K) * ((g ^ (2 * d.val) : Kˣ) : K)) := by ring
        rw [hcomm, ← Algebra.smul_def, tr.map_smul, smul_eq_mul, map_mul]
      rw [hφ1, hφ2]
      calc c u * c (u + d)
          = (χ (a : ZMod p) * χ (a : ZMod p)) * (c u * c (u + d)) := by rw [hsq, one_mul]
        _ = (χ (a : ZMod p) * c u) * (χ (a : ZMod p) * c (u + d)) := by ring
    rw [h2]
    have h3 : ∑ au : (ZMod p)ˣ × ZMod m,
          χ (tr ((φ au : Kˣ) : K)) * χ (tr (((g ^ (2 * d.val) : Kˣ) : K) * ((φ au : Kˣ) : K))) =
        ∑ x : Kˣ, χ (tr (x : K)) * χ (tr (((g ^ (2 * d.val) : Kˣ) : K) * (x : K))) :=
      Fintype.sum_equiv (Equiv.ofBijective φ hφ_bij) _ _ (fun _ => rfl)
    rw [h3]
    let eKu : Kˣ ≃ {x : K // x ≠ 0} := unitsEquivNeZero
    have h4 : ∑ x : Kˣ, χ (tr (x : K)) * χ (tr (((g ^ (2 * d.val) : Kˣ) : K) * (x : K))) =
        ∑ x : {x : K // x ≠ 0},
          χ (tr x.val) * χ (tr (((g ^ (2 * d.val) : Kˣ) : K) * x.val)) :=
      Fintype.sum_equiv eKu _ _ (fun _ => rfl)
    rw [h4]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x : K => x ≠ 0)
      (fun x : K => χ (tr x) * χ (tr (((g ^ (2 * d.val) : Kˣ) : K) * x)))]
    have hzero_sum : ∑ x : {x : K // ¬ x ≠ 0},
        χ (tr x.val) * χ (tr (((g ^ (2 * d.val) : Kˣ) : K) * x.val)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hx0 : x.val = 0 := not_not.mp x.property
      simp [hx0, χ]
    rw [hzero_sum, add_zero]
  have hp1_ne : ((p - 1 : ℕ) : ℤ) ≠ 0 := by
    have : 0 < p - 1 := by have := hp.two_le; omega
    exact_mod_cast this.ne'
  refine ⟨oddSymWeighing_of_circulant hm_odd c ?_ ?_ ?_⟩
  · intro u
    dsimp only [c]
    by_cases h0 : tr ((g ^ (2 * u.val) : Kˣ) : K) = 0
    · right; left; rw [h0]; exact quadraticChar_zero
    · rcases quadraticChar_dichotomy h0 with h1 | h1
      · right; right; exact h1
      · left; exact h1
  · have hsum0 := hautocorr 0
    simp only [ZMod.val_zero, mul_zero, pow_zero, Units.val_one, one_mul, add_zero] at hsum0
    have htr_surj : Function.Surjective tr := by
      obtain ⟨b, hb⟩ := htr_nd 1 one_ne_zero
      rw [one_mul] at hb
      intro s
      refine ⟨(s * (tr b)⁻¹) • b, ?_⟩
      rw [tr.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one]
    have hfiber : ∀ s : ZMod p,
        (Finset.univ.filter fun x : K => tr x = s).card =
          Fintype.card (LinearMap.ker tr) := by
      intro s
      obtain ⟨x₀, hx₀⟩ := htr_surj s
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x - x₀, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [LinearMap.mem_ker, hx, hx₀]⟩
          invFun := fun ⟨k, hk⟩ => ⟨k + x₀, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [LinearMap.mem_ker] at hk
            simp [hk, hx₀]⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (sub_add_cancel x x₀)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (add_sub_cancel_right k x₀) }
    have hker_card : Fintype.card (LinearMap.ker tr) = p ^ 2 := by
      have htot : Fintype.card K =
          ∑ s : ZMod p, (Finset.univ.filter fun x : K => tr x = s).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := tr)
          (fun _ _ => Finset.mem_univ _)]
      simp_rw [hfiber, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at htot
      rw [hcardK] at htot
      have h1 : p * p ^ 2 = p * Fintype.card (LinearMap.ker tr) := by
        calc p * p ^ 2 = p ^ 3 := by ring
          _ = p * Fintype.card (LinearMap.ker tr) := htot
      exact (Nat.eq_of_mul_eq_mul_left hp.pos h1).symm
    have hker_sum : ∑ x : K, χ (tr x) * χ (tr x) = ((p - 1 : ℕ) : ℤ) * ((p ^ 2 : ℕ) : ℤ) := by
      have hpart : ∑ x : K, χ (tr x) * χ (tr x) =
          ∑ s : ZMod p, ∑ x ∈ Finset.univ.filter (fun x : K => tr x = s),
            χ (tr x) * χ (tr x) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [hpart]
      have heval : ∀ s : ZMod p,
          ∑ x ∈ Finset.univ.filter (fun x : K => tr x = s), χ (tr x) * χ (tr x) =
            ((p ^ 2 : ℕ) : ℤ) * (if s = 0 then 0 else 1) := by
        intro s
        have hconst : ∑ x ∈ Finset.univ.filter (fun x : K => tr x = s), χ (tr x) * χ (tr x) =
            ∑ _x ∈ Finset.univ.filter (fun x : K => tr x = s), (χ s * χ s) :=
          Finset.sum_congr rfl fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rw [hx]
        rw [hconst, Finset.sum_const, hfiber s, hker_card, nsmul_eq_mul]
        by_cases hs : s = 0
        · simp [hs, χ]
        · have hsq : χ s * χ s = 1 := by rw [← sq]; exact quadraticChar_sq_one hs
          simp [hs, hsq]
      simp_rw [heval, ← Finset.mul_sum]
      have hcount : ∑ s : ZMod p, (if s = 0 then (0 : ℤ) else 1) = ((p - 1 : ℕ) : ℤ) := by
        rw [← Finset.sum_filter_ne_zero]
        have hflt : (Finset.univ.filter fun s : ZMod p => (if s = 0 then (0 : ℤ) else 1) ≠ 0) =
            Finset.univ.erase 0 := by
          ext s
          by_cases hs : s = 0 <;> simp [hs]
        rw [hflt]
        have hones : ∑ s ∈ Finset.univ.erase (0 : ZMod p), (if s = 0 then (0 : ℤ) else 1) =
            ∑ _s ∈ Finset.univ.erase (0 : ZMod p), (1 : ℤ) :=
          Finset.sum_congr rfl fun s hs => by
            have : s ≠ 0 := (Finset.mem_erase.mp hs).1
            simp [this]
        rw [hones, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card]
        simp
      rw [hcount, mul_comm]
    rw [hker_sum] at hsum0
    exact mul_left_cancel₀ hp1_ne hsum0
  · intro d hd
    have hsumd := hautocorr d
    set α : K := ((g ^ (2 * d.val) : Kˣ) : K)
    let L : K →ₗ[ZMod p] ZMod p × ZMod p :=
      { toFun := fun x => (tr x, tr (α * x))
        map_add' := fun x y => by ext <;> simp [mul_add]
        map_smul' := fun r x => by
          ext
          · simp
          · change tr (α * (r • x)) = r * tr (α * x)
            rw [Algebra.smul_def, ← mul_assoc, mul_comm α, mul_assoc, ← Algebra.smul_def,
              tr.map_smul, smul_eq_mul] }
    have hL_no_ann : ∀ u v : ZMod p, (∀ x : K, u * tr x + v * tr (α * x) = 0) →
        u = 0 ∧ v = 0 := by
      intro u v huv
      have hall0 : ∀ x : K, tr ((algebraMap (ZMod p) K u + algebraMap (ZMod p) K v * α) * x) = 0 := by
        intro x
        have hlin : (algebraMap (ZMod p) K u + algebraMap (ZMod p) K v * α) * x =
            u • x + v • (α * x) := by
          simp only [Algebra.smul_def]; ring
        rw [hlin, map_add, tr.map_smul, tr.map_smul, smul_eq_mul, smul_eq_mul]
        exact huv x
      have hcomb0 : algebraMap (ZMod p) K u + algebraMap (ZMod p) K v * α = 0 := by
        by_contra hne
        obtain ⟨b, hb⟩ := htr_nd _ hne
        exact hb (hall0 b)
      have hv0 : v = 0 := by
        by_contra hv
        have hα : algebraMap (ZMod p) K (-u * v⁻¹) = α := by
          have hvK : algebraMap (ZMod p) K v ≠ 0 :=
            fun h => hv (RingHom.injective _ (h.trans (map_zero _).symm))
          have h1 : algebraMap (ZMod p) K v * α = -algebraMap (ZMod p) K u :=
            eq_neg_of_add_eq_zero_right hcomb0
          rw [map_mul, map_neg, map_inv₀]
          apply mul_left_cancel₀ hvK
          calc algebraMap (ZMod p) K v * (-algebraMap (ZMod p) K u * (algebraMap (ZMod p) K v)⁻¹)
              = -algebraMap (ZMod p) K u * (algebraMap (ZMod p) K v * (algebraMap (ZMod p) K v)⁻¹) := by ring
            _ = -algebraMap (ZMod p) K u := by rw [mul_inv_cancel₀ hvK, mul_one]
            _ = algebraMap (ZMod p) K v * α := h1.symm
        exact hg2_not_zmod d hd (-u * v⁻¹) hα
      have hu0 : u = 0 := by
        rw [hv0, map_zero, zero_mul, add_zero] at hcomb0
        exact RingHom.injective _ (hcomb0.trans (map_zero _).symm)
      exact ⟨hu0, hv0⟩
    have hL_surj : Function.Surjective L := by
      have hex1 : ∃ x₀ : K, L x₀ ≠ 0 := by
        by_contra h
        push Not at h
        have := hL_no_ann 1 0 fun x => by
          have hx := congrArg Prod.fst (h x)
          simp [L] at hx
          simp [hx]
        exact one_ne_zero this.1
      rcases hex1 with ⟨x₀, hx₀⟩
      set s₀ := (L x₀).1
      set t₀ := (L x₀).2
      have hex2 : ∃ x₁ : K, t₀ * (L x₁).1 - s₀ * (L x₁).2 ≠ 0 := by
        by_contra h
        push Not at h
        have := hL_no_ann t₀ (-s₀) fun x => by
          have hx := h x
          dsimp only [L] at hx ⊢
          linear_combination hx
        apply hx₀
        ext
        · exact neg_eq_zero.mp this.2
        · exact this.1
      rcases hex2 with ⟨x₁, hx₁⟩
      set s₁ := (L x₁).1
      set t₁ := (L x₁).2
      set D := t₀ * s₁ - s₀ * t₁
      have hD : D ≠ 0 := hx₁
      intro ⟨s, t⟩
      let c₀ : ZMod p := (s₁ * t - t₁ * s) * D⁻¹
      let c₁ : ZMod p := (t₀ * s - s₀ * t) * D⁻¹
      refine ⟨c₀ • x₀ + c₁ • x₁, ?_⟩
      rw [map_add, L.map_smul, L.map_smul]
      ext
      · change c₀ * s₀ + c₁ * s₁ = s
        dsimp only [c₀, c₁]
        have hnum : (s₁ * t - t₁ * s) * s₀ + (t₀ * s - s₀ * t) * s₁ = s * D := by
          dsimp only [D]; ring
        calc (s₁ * t - t₁ * s) * D⁻¹ * s₀ + (t₀ * s - s₀ * t) * D⁻¹ * s₁
            = ((s₁ * t - t₁ * s) * s₀ + (t₀ * s - s₀ * t) * s₁) * D⁻¹ := by ring
          _ = s * D * D⁻¹ := by rw [hnum]
          _ = s := mul_inv_cancel_right₀ hD s
      · change c₀ * t₀ + c₁ * t₁ = t
        dsimp only [c₀, c₁]
        have hnum : (s₁ * t - t₁ * s) * t₀ + (t₀ * s - s₀ * t) * t₁ = t * D := by
          dsimp only [D]; ring
        calc (s₁ * t - t₁ * s) * D⁻¹ * t₀ + (t₀ * s - s₀ * t) * D⁻¹ * t₁
            = ((s₁ * t - t₁ * s) * t₀ + (t₀ * s - s₀ * t) * t₁) * D⁻¹ := by ring
          _ = t * D * D⁻¹ := by rw [hnum]
          _ = t := mul_inv_cancel_right₀ hD t
    have hfiber : ∀ st : ZMod p × ZMod p,
        (Finset.univ.filter fun x : K => L x = st).card =
          Fintype.card (LinearMap.ker L) := by
      intro st
      obtain ⟨x₀, hx₀⟩ := hL_surj st
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x - x₀, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp [LinearMap.mem_ker, hx, hx₀]⟩
          invFun := fun ⟨k, hk⟩ => ⟨k + x₀, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [LinearMap.mem_ker] at hk
            simp [hk, hx₀]⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (sub_add_cancel x x₀)
          right_inv := fun ⟨k, _⟩ => Subtype.ext (add_sub_cancel_right k x₀) }
    have hzero : ∑ x : K, χ (tr x) * χ (tr (α * x)) = 0 := by
      have hpart : ∑ x : K, χ (tr x) * χ (tr (α * x)) =
          ∑ st : ZMod p × ZMod p, ∑ x ∈ Finset.univ.filter (fun x : K => L x = st),
            χ (L x).1 * χ (L x).2 :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
      rw [hpart]
      have hconst : ∀ st : ZMod p × ZMod p,
          ∑ x ∈ Finset.univ.filter (fun x : K => L x = st), χ (L x).1 * χ (L x).2 =
            (Fintype.card (LinearMap.ker L) : ℤ) * (χ st.1 * χ st.2) := by
        intro st
        have h1 : ∑ x ∈ Finset.univ.filter (fun x : K => L x = st), χ (L x).1 * χ (L x).2 =
            ∑ _x ∈ Finset.univ.filter (fun x : K => L x = st), (χ st.1 * χ st.2) :=
          Finset.sum_congr rfl fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rw [hx]
        rw [h1, Finset.sum_const, hfiber st, nsmul_eq_mul]
      simp_rw [hconst]
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, quadraticChar_sum_zero hchar_ne, zero_mul, mul_zero]
    rw [hzero] at hsumd
    exact (mul_eq_zero.mp hsumd).resolve_left hp1_ne

private def oddSymWeighing_mul {w₁ w₂ : ℕ}
    (W₁ : OddSymWeighing w₁) (W₂ : OddSymWeighing w₂) :
    OddSymWeighing (w₁ * w₂) := by
  let e : Fin (W₁.n * W₂.n) ≃ Fin W₁.n × Fin W₂.n := finProdFinEquiv.symm
  let M : Matrix (Fin W₁.n × Fin W₂.n) (Fin W₁.n × Fin W₂.n) ℤ := W₁.A ⊗ₖ W₂.A
  have hM : IsWeighingMatrixOn (w₁ * w₂) M := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      rcases W₁.hA_weigh.1 i₁ j₁ with h1 | h1 | h1 <;>
        rcases W₂.hA_weigh.1 i₂ j₂ with h2 | h2 | h2 <;>
        simp [M, h1, h2]
    · have htr : Mᵀ = W₁.Aᵀ ⊗ₖ W₂.Aᵀ := rfl
      rw [htr, ← Matrix.mul_kronecker_mul, W₁.hA_weigh.2, W₂.hA_weigh.2,
        Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
      push_cast
      rfl
  let σp : Equiv.Perm (Fin W₁.n × Fin W₂.n) := W₁.σ.prodCongr W₂.σ
  let σ : Equiv.Perm (Fin (W₁.n * W₂.n)) := (e.trans σp).trans e.symm
  refine
    { n := W₁.n * W₂.n
      hn_odd := W₁.hn_odd.mul W₂.hn_odd
      A := M.submatrix e e
      σ := σ
      hσ_inv := fun i => by
        have hσp : ∀ p, σp (σp p) = p := fun ⟨a, b⟩ => Prod.ext (W₁.hσ_inv a) (W₂.hσ_inv b)
        simp [σ, hσp]
      hA_weigh := isWeighingMatrixOn_submatrix_equiv hM e
      hA_sym := fun i j => ?_ }
  change M (e (σ i)) (e (σ j)) = M (e j) (e i)
  have h1 : e (σ i) = σp (e i) := by simp [σ]
  have h2 : e (σ j) = σp (e j) := by simp [σ]
  rw [h1, h2]
  change W₁.A (W₁.σ (e i).1) (W₁.σ (e j).1) * W₂.A (W₂.σ (e i).2) (W₂.σ (e j).2) =
    W₁.A (e j).1 (e i).1 * W₂.A (e j).2 (e i).2
  rw [W₁.hA_sym, W₂.hA_sym]

private lemma oddSymWeighing_sq (k : ℕ) : Nonempty (OddSymWeighing (k ^ 2)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact ⟨oddSymWeighing_zero⟩
    | 1 => exact ⟨oddSymWeighing_one⟩
    | k + 2 =>
      set n := k + 2
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      set q := n / p
      have hnq : p * q = n := Nat.mul_div_cancel' hp_dvd
      have hq_lt : q < n := Nat.div_lt_self (by omega) hp.one_lt
      obtain ⟨Wq⟩ := ih q hq_lt
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨Wp⟩ : Nonempty (OddSymWeighing (p ^ 2)) := by
        by_cases hp2 : p = 2
        · rw [hp2]; exact ⟨oddSymWeighing_four⟩
        · exact oddSymWeighing_prime_sq p hp2
      have hsq : p ^ 2 * q ^ 2 = n ^ 2 := by rw [← mul_pow, hnq]
      rw [← hsq]
      exact ⟨oddSymWeighing_mul Wp Wq⟩

private def permMat {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) : Matrix α α ℤ :=
  fun i j => if j = σ i then 1 else 0

private lemma permMat_transpose {α : Type*} [DecidableEq α] (σ : Equiv.Perm α)
    (hinv : ∀ i, σ (σ i) = i) : (permMat σ)ᵀ = permMat σ := by
  ext i j
  simp only [Matrix.transpose_apply, permMat]
  by_cases h : i = σ j
  · subst h; simp [hinv]
  · have h' : j ≠ σ i := fun hjeq => h (by rw [hjeq, hinv])
    simp [h, h']

private lemma mul_permMat {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (σ : Equiv.Perm α) (hinv : ∀ i, σ (σ i) = i) (i j : α) :
    (M * permMat σ) i j = M i (σ j) := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single (σ j) ?_ (by simp)).trans ?_
  · intro k _ hk
    have hne : j ≠ σ k := fun h => hk (by rw [h, hinv])
    simp [permMat, hne]
  · simp [permMat, hinv]

private lemma permMat_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hinv : ∀ i, σ (σ i) = i) :
    permMat σ * permMat σ = 1 := by
  ext i j
  rw [mul_permMat _ σ hinv, permMat, Matrix.one_apply]
  by_cases h : σ j = σ i
  · have hij : i = j := (σ.injective h).symm
    simp [h, hij]
  · have hij : i ≠ j := fun heq => h (by rw [heq])
    simp [h, hij]

private lemma permMat_conj {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℤ) (σ : Equiv.Perm α) (hinv : ∀ i, σ (σ i) = i)
    (hsym : ∀ i j, M (σ i) (σ j) = M j i) :
    permMat σ * M * permMat σ = Mᵀ := by
  ext i j
  rw [mul_permMat _ σ hinv, Matrix.mul_apply]
  refine (Finset.sum_eq_single (σ i) ?_ (by simp)).trans ?_
  · intro k _ hk
    simp [permMat, hk]
  · simp [permMat, hsym]

private def block4 {α : Type*} (M : Fin 4 → Fin 4 → Matrix α α ℤ) :
    Matrix (Fin 4 × α) (Fin 4 × α) ℤ :=
  fun (a, i) (b, j) => M a b i j

private lemma goethalsSeidel {α : Type*} [Fintype α] [DecidableEq α]
    {w₁ w₂ w₃ w₄ : ℕ} (X₁ X₂ X₃ X₄ : Matrix α α ℤ) (σ : Equiv.Perm α)
    (hinv : ∀ i, σ (σ i) = i)
    (hW₁ : IsWeighingMatrixOn w₁ X₁) (hW₂ : IsWeighingMatrixOn w₂ X₂)
    (hW₃ : IsWeighingMatrixOn w₃ X₃) (hW₄ : IsWeighingMatrixOn w₄ X₄)
    (hR₁ : permMat σ * X₁ * permMat σ = X₁ᵀ) (hR₂ : permMat σ * X₂ * permMat σ = X₂ᵀ)
    (hR₃ : permMat σ * X₃ * permMat σ = X₃ᵀ) (hR₄ : permMat σ * X₄ * permMat σ = X₄ᵀ)
    (hc12 : X₁ * X₂ = X₂ * X₁) (hc13 : X₁ * X₃ = X₃ * X₁) (hc14 : X₁ * X₄ = X₄ * X₁)
    (hc23 : X₂ * X₃ = X₃ * X₂) (hc24 : X₂ * X₄ = X₄ * X₂) (hc34 : X₃ * X₄ = X₄ * X₃)
    (hct12 : X₁ * X₂ᵀ = X₂ᵀ * X₁) (hct13 : X₁ * X₃ᵀ = X₃ᵀ * X₁) (hct14 : X₁ * X₄ᵀ = X₄ᵀ * X₁)
    (hct23 : X₂ * X₃ᵀ = X₃ᵀ * X₂) (hct24 : X₂ * X₄ᵀ = X₄ᵀ * X₂) (hct34 : X₃ * X₄ᵀ = X₄ᵀ * X₃) :
    ∃ G : Matrix (Fin 4 × α) (Fin 4 × α) ℤ, IsWeighingMatrixOn (w₁ + w₂ + w₃ + w₄) G := by
  let R := permMat σ
  have hRT : Rᵀ = R := permMat_transpose σ hinv
  have hR2 : R * R = 1 := permMat_mul_self σ hinv
  have hRX_symm : ∀ X : Matrix α α ℤ, R * X * R = Xᵀ → (X * R)ᵀ = X * R := fun X hX => by
    rw [Matrix.transpose_mul, hRT, ← hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR2,
      Matrix.one_mul]
  have hRXT_symm : ∀ X : Matrix α α ℤ, R * X * R = Xᵀ → (Xᵀ * R)ᵀ = Xᵀ * R := fun X hX => by
    rw [Matrix.transpose_mul, hRT, Matrix.transpose_transpose, ← hX, Matrix.mul_assoc, hR2,
      Matrix.mul_one]
  have hRX_comm : ∀ X : Matrix α α ℤ, R * X * R = Xᵀ → R * Xᵀ = X * R := fun X hX => by
    rw [← hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR2, Matrix.one_mul]
  have hR_XT_R : ∀ X : Matrix α α ℤ, R * X * R = Xᵀ → R * Xᵀ * R = X := fun X hX => by
    rw [← hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR2, Matrix.one_mul, Matrix.mul_assoc,
      hR2, Matrix.mul_one]
  have hXTX : ∀ {w : ℕ} {X : Matrix α α ℤ}, X * Xᵀ = (w : ℤ) • 1 → R * X * R = Xᵀ →
      Xᵀ * X = (w : ℤ) • 1 := fun {w X} hX hRX => by
    calc Xᵀ * X = (R * X * R) * (R * Xᵀ * R) := by rw [hRX, hR_XT_R X hRX]
      _ = R * (X * (R * R) * Xᵀ) * R := by simp only [Matrix.mul_assoc]
      _ = R * ((w : ℤ) • 1) * R := by rw [hR2, Matrix.mul_one, hX]
      _ = (w : ℤ) • (R * R) := by rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (w : ℤ) • 1 := by rw [hR2]
  have hT2 : X₂ᵀ * X₂ = (w₂ : ℤ) • 1 := hXTX hW₂.2 hR₂
  have hT3 : X₃ᵀ * X₃ = (w₃ : ℤ) • 1 := hXTX hW₃.2 hR₃
  have hT4 : X₄ᵀ * X₄ = (w₄ : ℤ) • 1 := hXTX hW₄.2 hR₄
  let M : Fin 4 → Fin 4 → Matrix α α ℤ
    | 0, 0 => X₁          | 0, 1 => X₂ * R       | 0, 2 => X₃ * R       | 0, 3 => X₄ * R
    | 1, 0 => -(X₂ * R)   | 1, 1 => X₁           | 1, 2 => -(X₄ᵀ * R)   | 1, 3 => X₃ᵀ * R
    | 2, 0 => -(X₃ * R)   | 2, 1 => X₄ᵀ * R      | 2, 2 => X₁           | 2, 3 => -(X₂ᵀ * R)
    | 3, 0 => -(X₄ * R)   | 3, 1 => -(X₃ᵀ * R)   | 3, 2 => X₂ᵀ * R      | 3, 3 => X₁
  have hent_perm : ∀ {X : Matrix α α ℤ},
      (∀ i j, X i j = -1 ∨ X i j = 0 ∨ X i j = 1) →
      ∀ i j, (X * R) i j = -1 ∨ (X * R) i j = 0 ∨ (X * R) i j = 1 := by
    intro X hX i j
    rw [mul_permMat X σ hinv]
    exact hX i (σ j)
  have hent_neg : ∀ {X : Matrix α α ℤ},
      (∀ i j, X i j = -1 ∨ X i j = 0 ∨ X i j = 1) →
      ∀ i j, (-X) i j = -1 ∨ (-X) i j = 0 ∨ (-X) i j = 1 := by
    intro X hX i j
    rcases hX i j with h | h | h <;> simp [h]
  have hent_tr : ∀ {X : Matrix α α ℤ},
      (∀ i j, X i j = -1 ∨ X i j = 0 ∨ X i j = 1) →
      ∀ i j, Xᵀ i j = -1 ∨ Xᵀ i j = 0 ∨ Xᵀ i j = 1 := fun hX i j => hX j i
  refine ⟨block4 M, ?_, ?_⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b
    · exact hW₁.1 i j
    · exact hent_perm hW₂.1 i j
    · exact hent_perm hW₃.1 i j
    · exact hent_perm hW₄.1 i j
    · exact hent_neg (hent_perm hW₂.1) i j
    · exact hW₁.1 i j
    · exact hent_neg (hent_perm (hent_tr hW₄.1)) i j
    · exact hent_perm (hent_tr hW₃.1) i j
    · exact hent_neg (hent_perm hW₃.1) i j
    · exact hent_perm (hent_tr hW₄.1) i j
    · exact hW₁.1 i j
    · exact hent_neg (hent_perm (hent_tr hW₂.1)) i j
    · exact hent_neg (hent_perm hW₄.1) i j
    · exact hent_neg (hent_perm (hent_tr hW₃.1)) i j
    · exact hent_perm (hent_tr hW₂.1) i j
    · exact hW₁.1 i j
  · have hblk_mul : ∀ a b : Fin 4,
        ∑ c : Fin 4, M a c * (M b c)ᵀ =
          if a = b then ((w₁ + w₂ + w₃ + w₄ : ℕ) : ℤ) • (1 : Matrix α α ℤ) else 0 := by
      have s2 := hRX_symm X₂ hR₂
      have s3 := hRX_symm X₃ hR₃
      have s4 := hRX_symm X₄ hR₄
      have st2 := hRXT_symm X₂ hR₂
      have st3 := hRXT_symm X₃ hR₃
      have st4 := hRXT_symm X₄ hR₄
      have c1 := hRX_comm X₁ hR₁
      have r2 := hR_XT_R X₂ hR₂
      have r3 := hR_XT_R X₃ hR₃
      have r4 := hR_XT_R X₄ hR₄
      have hsqR : ∀ X : Matrix α α ℤ, R * X * R = Xᵀ → (X * R) * (X * R) = X * Xᵀ := fun X hX => by
        calc (X * R) * (X * R) = X * (R * X * R) := by simp only [Matrix.mul_assoc]
          _ = X * Xᵀ := by rw [hX]
      have hsqRT : ∀ X : Matrix α α ℤ, R * X * R = Xᵀ → (Xᵀ * R) * (Xᵀ * R) = Xᵀ * X :=
        fun X hX => by
          calc (Xᵀ * R) * (Xᵀ * R) = Xᵀ * (R * Xᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = Xᵀ * X := by rw [hR_XT_R X hX]
      have hdiag_sum : X₁ * X₁ᵀ + X₂ * X₂ᵀ + X₃ * X₃ᵀ + X₄ * X₄ᵀ =
          ((w₁ + w₂ + w₃ + w₄ : ℕ) : ℤ) • (1 : Matrix α α ℤ) := by
        rw [hW₁.2, hW₂.2, hW₃.2, hW₄.2]
        push_cast
        simp only [add_smul]
      have hdiag_sum2 : X₂ * X₂ᵀ + X₁ * X₁ᵀ + X₄ᵀ * X₄ + X₃ᵀ * X₃ =
          ((w₁ + w₂ + w₃ + w₄ : ℕ) : ℤ) • (1 : Matrix α α ℤ) := by
        rw [hW₁.2, hW₂.2, hT3, hT4]
        push_cast
        simp only [add_smul]
        abel
      have hdiag_sum3 : X₃ * X₃ᵀ + X₄ᵀ * X₄ + X₁ * X₁ᵀ + X₂ᵀ * X₂ =
          ((w₁ + w₂ + w₃ + w₄ : ℕ) : ℤ) • (1 : Matrix α α ℤ) := by
        rw [hW₁.2, hW₃.2, hT2, hT4]
        push_cast
        simp only [add_smul]
        abel
      have hdiag_sum4 : X₄ * X₄ᵀ + X₃ᵀ * X₃ + X₂ᵀ * X₂ + X₁ * X₁ᵀ =
          ((w₁ + w₂ + w₃ + w₄ : ℕ) : ℤ) • (1 : Matrix α α ℤ) := by
        rw [hW₁.2, hW₄.2, hT2, hT3]
        push_cast
        simp only [add_smul]
        abel
      have hct32 : X₃ * X₂ᵀ = X₂ᵀ * X₃ := by
        have := congrArg Matrix.transpose hct23
        simpa [Matrix.transpose_mul] using this
      have hct42 : X₄ * X₂ᵀ = X₂ᵀ * X₄ := by
        have := congrArg Matrix.transpose hct24
        simpa [Matrix.transpose_mul] using this
      have hct43 : X₄ * X₃ᵀ = X₃ᵀ * X₄ := by
        have := congrArg Matrix.transpose hct34
        simpa [Matrix.transpose_mul] using this
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.sum_univ_four, M, Matrix.transpose_neg,
          Matrix.mul_neg, Matrix.neg_mul, neg_neg, s2, s3, s4, st2, st3, st4,
          ↓reduceIte]
      · rw [hsqR X₂ hR₂, hsqR X₃ hR₃, hsqR X₄ hR₄]; exact hdiag_sum
      · have h1 : X₂ * R * X₁ᵀ = X₁ * X₂ * R := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, hc12]
        have h2 : X₃ * R * (X₄ᵀ * R) = X₃ * X₄ := by
          calc X₃ * R * (X₄ᵀ * R) = X₃ * (R * X₄ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₃ * X₄ := by rw [r4]
        have h3 : X₄ * R * (X₃ᵀ * R) = X₄ * X₃ := by
          calc X₄ * R * (X₃ᵀ * R) = X₄ * (R * X₃ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₄ * X₃ := by rw [r3]
        rw [h1, h2, h3, hc34, Matrix.mul_assoc]; abel
      · have h1 : X₃ * R * X₁ᵀ = X₁ * X₃ * R := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, hc13]
        have h2 : X₂ * R * (X₄ᵀ * R) = X₂ * X₄ := by
          calc X₂ * R * (X₄ᵀ * R) = X₂ * (R * X₄ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₂ * X₄ := by rw [r4]
        have h3 : X₄ * R * (X₂ᵀ * R) = X₄ * X₂ := by
          calc X₄ * R * (X₂ᵀ * R) = X₄ * (R * X₂ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₄ * X₂ := by rw [r2]
        rw [h1, h2, h3, hc24, Matrix.mul_assoc]; abel
      · have h1 : X₄ * R * X₁ᵀ = X₁ * X₄ * R := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, hc14]
        have h2 : X₂ * R * (X₃ᵀ * R) = X₂ * X₃ := by
          calc X₂ * R * (X₃ᵀ * R) = X₂ * (R * X₃ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₂ * X₃ := by rw [r3]
        have h3 : X₃ * R * (X₂ᵀ * R) = X₃ * X₂ := by
          calc X₃ * R * (X₂ᵀ * R) = X₃ * (R * X₂ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₃ * X₂ := by rw [r2]
        rw [h1, h2, h3, hc23, Matrix.mul_assoc]; abel
      · have h1 : X₁ * (X₂ * R) = X₂ * R * X₁ᵀ := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, hc12, Matrix.mul_assoc]
        have h2 : X₄ᵀ * R * (X₃ * R) = X₄ᵀ * X₃ᵀ := by
          calc X₄ᵀ * R * (X₃ * R) = X₄ᵀ * (R * X₃ * R) := by simp only [Matrix.mul_assoc]
            _ = X₄ᵀ * X₃ᵀ := by rw [hR₃]
        have h3 : X₃ᵀ * R * (X₄ * R) = X₃ᵀ * X₄ᵀ := by
          calc X₃ᵀ * R * (X₄ * R) = X₃ᵀ * (R * X₄ * R) := by simp only [Matrix.mul_assoc]
            _ = X₃ᵀ * X₄ᵀ := by rw [hR₄]
        have hc34T : X₄ᵀ * X₃ᵀ = X₃ᵀ * X₄ᵀ := by
          rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hc34]
        rw [h1, h2, h3, hc34T]; abel
      · rw [hsqR X₂ hR₂, hsqRT X₄ hR₄, hsqRT X₃ hR₃]; exact hdiag_sum2
      · have h1 : X₂ * R * (X₃ * R) = X₂ * X₃ᵀ := by
          calc X₂ * R * (X₃ * R) = X₂ * (R * X₃ * R) := by simp only [Matrix.mul_assoc]
            _ = X₂ * X₃ᵀ := by rw [hR₃]
        have h2 : X₃ᵀ * R * (X₂ᵀ * R) = X₃ᵀ * X₂ := by
          calc X₃ᵀ * R * (X₂ᵀ * R) = X₃ᵀ * (R * X₂ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₃ᵀ * X₂ := by rw [r2]
        have h3 : X₄ᵀ * R * X₁ᵀ = X₁ * (X₄ᵀ * R) := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, ← hct14, Matrix.mul_assoc]
        rw [h1, h2, h3, hct23]; abel
      · have h1 : X₂ * R * (X₄ * R) = X₂ * X₄ᵀ := by
          calc X₂ * R * (X₄ * R) = X₂ * (R * X₄ * R) := by simp only [Matrix.mul_assoc]
            _ = X₂ * X₄ᵀ := by rw [hR₄]
        have h2 : X₄ᵀ * R * (X₂ᵀ * R) = X₄ᵀ * X₂ := by
          calc X₄ᵀ * R * (X₂ᵀ * R) = X₄ᵀ * (R * X₂ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₄ᵀ * X₂ := by rw [r2]
        have h3 : X₃ᵀ * R * X₁ᵀ = X₁ * (X₃ᵀ * R) := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, ← hct13, Matrix.mul_assoc]
        rw [h1, h2, h3, hct24]; abel
      · have h1 : X₁ * (X₃ * R) = X₃ * R * X₁ᵀ := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, hc13, Matrix.mul_assoc]
        have h2 : X₄ᵀ * R * (X₂ * R) = X₄ᵀ * X₂ᵀ := by
          calc X₄ᵀ * R * (X₂ * R) = X₄ᵀ * (R * X₂ * R) := by simp only [Matrix.mul_assoc]
            _ = X₄ᵀ * X₂ᵀ := by rw [hR₂]
        have h3 : X₂ᵀ * R * (X₄ * R) = X₂ᵀ * X₄ᵀ := by
          calc X₂ᵀ * R * (X₄ * R) = X₂ᵀ * (R * X₄ * R) := by simp only [Matrix.mul_assoc]
            _ = X₂ᵀ * X₄ᵀ := by rw [hR₄]
        have hc24T : X₄ᵀ * X₂ᵀ = X₂ᵀ * X₄ᵀ := by
          rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hc24]
        rw [h1, h2, h3, hc24T]; abel
      · have h1 : X₃ * R * (X₂ * R) = X₃ * X₂ᵀ := by
          calc X₃ * R * (X₂ * R) = X₃ * (R * X₂ * R) := by simp only [Matrix.mul_assoc]
            _ = X₃ * X₂ᵀ := by rw [hR₂]
        have h2 : X₂ᵀ * R * (X₃ᵀ * R) = X₂ᵀ * X₃ := by
          calc X₂ᵀ * R * (X₃ᵀ * R) = X₂ᵀ * (R * X₃ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₂ᵀ * X₃ := by rw [r3]
        have h3 : X₄ᵀ * R * X₁ᵀ = X₁ * (X₄ᵀ * R) := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, ← hct14, Matrix.mul_assoc]
        rw [h1, h2, h3, hct32]; abel
      · rw [hsqR X₃ hR₃, hsqRT X₄ hR₄, hsqRT X₂ hR₂]; exact hdiag_sum3
      · have h1 : X₃ * R * (X₄ * R) = X₃ * X₄ᵀ := by
          calc X₃ * R * (X₄ * R) = X₃ * (R * X₄ * R) := by simp only [Matrix.mul_assoc]
            _ = X₃ * X₄ᵀ := by rw [hR₄]
        have h2 : X₄ᵀ * R * (X₃ᵀ * R) = X₄ᵀ * X₃ := by
          calc X₄ᵀ * R * (X₃ᵀ * R) = X₄ᵀ * (R * X₃ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₄ᵀ * X₃ := by rw [r3]
        have h3 : X₂ᵀ * R * X₁ᵀ = X₁ * (X₂ᵀ * R) := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, ← hct12, Matrix.mul_assoc]
        rw [h1, h2, h3, hct34]; abel
      · have h1 : X₁ * (X₄ * R) = X₄ * R * X₁ᵀ := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, hc14, Matrix.mul_assoc]
        have h2 : X₃ᵀ * R * (X₂ * R) = X₃ᵀ * X₂ᵀ := by
          calc X₃ᵀ * R * (X₂ * R) = X₃ᵀ * (R * X₂ * R) := by simp only [Matrix.mul_assoc]
            _ = X₃ᵀ * X₂ᵀ := by rw [hR₂]
        have h3 : X₂ᵀ * R * (X₃ * R) = X₂ᵀ * X₃ᵀ := by
          calc X₂ᵀ * R * (X₃ * R) = X₂ᵀ * (R * X₃ * R) := by simp only [Matrix.mul_assoc]
            _ = X₂ᵀ * X₃ᵀ := by rw [hR₃]
        have hc23T : X₃ᵀ * X₂ᵀ = X₂ᵀ * X₃ᵀ := by
          rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hc23]
        rw [h1, h2, h3, hc23T]; abel
      · have h1 : X₄ * R * (X₂ * R) = X₄ * X₂ᵀ := by
          calc X₄ * R * (X₂ * R) = X₄ * (R * X₂ * R) := by simp only [Matrix.mul_assoc]
            _ = X₄ * X₂ᵀ := by rw [hR₂]
        have h2 : X₂ᵀ * R * (X₄ᵀ * R) = X₂ᵀ * X₄ := by
          calc X₂ᵀ * R * (X₄ᵀ * R) = X₂ᵀ * (R * X₄ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₂ᵀ * X₄ := by rw [r4]
        have h3 : X₃ᵀ * R * X₁ᵀ = X₁ * (X₃ᵀ * R) := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, ← hct13, Matrix.mul_assoc]
        rw [h1, h2, h3, hct42]; abel
      · have h1 : X₄ * R * (X₃ * R) = X₄ * X₃ᵀ := by
          calc X₄ * R * (X₃ * R) = X₄ * (R * X₃ * R) := by simp only [Matrix.mul_assoc]
            _ = X₄ * X₃ᵀ := by rw [hR₃]
        have h2 : X₃ᵀ * R * (X₄ᵀ * R) = X₃ᵀ * X₄ := by
          calc X₃ᵀ * R * (X₄ᵀ * R) = X₃ᵀ * (R * X₄ᵀ * R) := by simp only [Matrix.mul_assoc]
            _ = X₃ᵀ * X₄ := by rw [r4]
        have h3 : X₂ᵀ * R * X₁ᵀ = X₁ * (X₂ᵀ * R) := by
          rw [Matrix.mul_assoc, c1, ← Matrix.mul_assoc, ← hct12, Matrix.mul_assoc]
        rw [h1, h2, h3, hct43]; abel
      · rw [hsqR X₄ hR₄, hsqRT X₃ hR₃, hsqRT X₂ hR₂]; exact hdiag_sum4
    ext ⟨a, i⟩ ⟨b, j⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hlhs : ∑ c : Fin 4, ∑ k : α, block4 M (a, i) (c, k) * (block4 M)ᵀ (c, k) (b, j) =
        (∑ c : Fin 4, M a c * (M b c)ᵀ) i j := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_apply]
      rfl
    rw [hlhs, hblk_mul a b]
    by_cases hab : a = b
    · subst hab
      simp [Matrix.one_apply]
    · simp [hab]

private def kron4 {n₁ n₂ n₃ n₄ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℤ) (B : Matrix (Fin n₂) (Fin n₂) ℤ)
    (C : Matrix (Fin n₃) (Fin n₃) ℤ) (D : Matrix (Fin n₄) (Fin n₄) ℤ) :
    Matrix ((Fin n₁ × Fin n₂) × (Fin n₃ × Fin n₄))
      ((Fin n₁ × Fin n₂) × (Fin n₃ × Fin n₄)) ℤ :=
  (A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)

private lemma kron4_mul {n₁ n₂ n₃ n₄ : ℕ}
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) ℤ) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) ℤ)
    (C₁ C₂ : Matrix (Fin n₃) (Fin n₃) ℤ) (D₁ D₂ : Matrix (Fin n₄) (Fin n₄) ℤ) :
    kron4 A₁ B₁ C₁ D₁ * kron4 A₂ B₂ C₂ D₂ =
      kron4 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) (D₁ * D₂) := by
  simp only [kron4, ← Matrix.mul_kronecker_mul]

private lemma kron4_transpose {n₁ n₂ n₃ n₄ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₁) ℤ) (B : Matrix (Fin n₂) (Fin n₂) ℤ)
    (C : Matrix (Fin n₃) (Fin n₃) ℤ) (D : Matrix (Fin n₄) (Fin n₄) ℤ) :
    (kron4 A B C D)ᵀ = kron4 Aᵀ Bᵀ Cᵀ Dᵀ := rfl

private lemma kron4_entries {n₁ n₂ n₃ n₄ : ℕ}
    {A : Matrix (Fin n₁) (Fin n₁) ℤ} {B : Matrix (Fin n₂) (Fin n₂) ℤ}
    {C : Matrix (Fin n₃) (Fin n₃) ℤ} {D : Matrix (Fin n₄) (Fin n₄) ℤ}
    (hA : ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1)
    (hB : ∀ i j, B i j = -1 ∨ B i j = 0 ∨ B i j = 1)
    (hC : ∀ i j, C i j = -1 ∨ C i j = 0 ∨ C i j = 1)
    (hD : ∀ i j, D i j = -1 ∨ D i j = 0 ∨ D i j = 1) :
    ∀ i j, kron4 A B C D i j = -1 ∨ kron4 A B C D i j = 0 ∨ kron4 A B C D i j = 1 := by
  have hmul : ∀ a b : ℤ, (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
      a * b = -1 ∨ a * b = 0 ∨ a * b = 1 := by
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
  rintro ⟨⟨i₁, i₂⟩, ⟨i₃, i₄⟩⟩ ⟨⟨j₁, j₂⟩, ⟨j₃, j₄⟩⟩
  exact hmul _ _ (hmul _ _ (hA i₁ j₁) (hB i₂ j₂)) (hmul _ _ (hC i₃ j₃) (hD i₄ j₄))

private lemma exists_odd_weighingMatrix_four_mul (w : ℕ) :
    ∃ N : ℕ, Odd N ∧ ∃ W, IsWeighingMatrix (n := 4 * N) w W := by
  obtain ⟨k₁, k₂, k₃, k₄, hsum⟩ := Nat.sum_four_squares w
  obtain ⟨W₁⟩ := oddSymWeighing_sq k₁
  obtain ⟨W₂⟩ := oddSymWeighing_sq k₂
  obtain ⟨W₃⟩ := oddSymWeighing_sq k₃
  obtain ⟨W₄⟩ := oddSymWeighing_sq k₄
  let N := (W₁.n * W₂.n) * (W₃.n * W₄.n)
  have hN_odd : Odd N := (W₁.hn_odd.mul W₂.hn_odd).mul (W₃.hn_odd.mul W₄.hn_odd)
  let X₁ := kron4 W₁.A (1 : Matrix (Fin W₂.n) _ ℤ) (1 : Matrix (Fin W₃.n) _ ℤ) (1 : Matrix (Fin W₄.n) _ ℤ)
  let X₂ := kron4 (1 : Matrix (Fin W₁.n) _ ℤ) W₂.A (1 : Matrix (Fin W₃.n) _ ℤ) (1 : Matrix (Fin W₄.n) _ ℤ)
  let X₃ := kron4 (1 : Matrix (Fin W₁.n) _ ℤ) (1 : Matrix (Fin W₂.n) _ ℤ) W₃.A (1 : Matrix (Fin W₄.n) _ ℤ)
  let X₄ := kron4 (1 : Matrix (Fin W₁.n) _ ℤ) (1 : Matrix (Fin W₂.n) _ ℤ) (1 : Matrix (Fin W₃.n) _ ℤ) W₄.A
  let σ : Equiv.Perm ((Fin W₁.n × Fin W₂.n) × (Fin W₃.n × Fin W₄.n)) :=
    (W₁.σ.prodCongr W₂.σ).prodCongr (W₃.σ.prodCongr W₄.σ)
  have hinv : ∀ x, σ (σ x) = x := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ =>
    Prod.ext (Prod.ext (W₁.hσ_inv a) (W₂.hσ_inv b)) (Prod.ext (W₃.hσ_inv c) (W₄.hσ_inv d))
  have hR_eq : permMat σ =
      kron4 (permMat W₁.σ) (permMat W₂.σ) (permMat W₃.σ) (permMat W₄.σ) := by
    ext ⟨⟨i₁, i₂⟩, ⟨i₃, i₄⟩⟩ ⟨⟨j₁, j₂⟩, ⟨j₃, j₄⟩⟩
    change (if ((j₁, j₂), (j₃, j₄)) = ((W₁.σ i₁, W₂.σ i₂), (W₃.σ i₃, W₄.σ i₄)) then (1 : ℤ) else 0) =
      ((if j₁ = W₁.σ i₁ then (1 : ℤ) else 0) * (if j₂ = W₂.σ i₂ then 1 else 0)) *
      ((if j₃ = W₃.σ i₃ then (1 : ℤ) else 0) * (if j₄ = W₄.σ i₄ then 1 else 0))
    simp only [Prod.mk.injEq]
    by_cases h1 : j₁ = W₁.σ i₁ <;> by_cases h2 : j₂ = W₂.σ i₂ <;>
      by_cases h3 : j₃ = W₃.σ i₃ <;> by_cases h4 : j₄ = W₄.σ i₄ <;>
      simp [h1, h2, h3, h4]
  have hR1 : permMat W₁.σ * W₁.A * permMat W₁.σ = W₁.Aᵀ := permMat_conj W₁.A W₁.σ W₁.hσ_inv W₁.hA_sym
  have hR2 : permMat W₂.σ * W₂.A * permMat W₂.σ = W₂.Aᵀ := permMat_conj W₂.A W₂.σ W₂.hσ_inv W₂.hA_sym
  have hR3 : permMat W₃.σ * W₃.A * permMat W₃.σ = W₃.Aᵀ := permMat_conj W₃.A W₃.σ W₃.hσ_inv W₃.hA_sym
  have hR4 : permMat W₄.σ * W₄.A * permMat W₄.σ = W₄.Aᵀ := permMat_conj W₄.A W₄.σ W₄.hσ_inv W₄.hA_sym
  have hS1 : permMat W₁.σ * permMat W₁.σ = 1 := permMat_mul_self W₁.σ W₁.hσ_inv
  have hS2 : permMat W₂.σ * permMat W₂.σ = 1 := permMat_mul_self W₂.σ W₂.hσ_inv
  have hS3 : permMat W₃.σ * permMat W₃.σ = 1 := permMat_mul_self W₃.σ W₃.hσ_inv
  have hS4 : permMat W₄.σ * permMat W₄.σ = 1 := permMat_mul_self W₄.σ W₄.hσ_inv
  have hent_one : ∀ {m : ℕ} (i j : Fin m),
      (1 : Matrix (Fin m) (Fin m) ℤ) i j = -1 ∨ (1 : Matrix (Fin m) (Fin m) ℤ) i j = 0 ∨
        (1 : Matrix (Fin m) (Fin m) ℤ) i j = 1 := fun i j => by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hX₁ : IsWeighingMatrixOn (k₁ ^ 2) X₁ := by
    refine ⟨kron4_entries W₁.hA_weigh.1 hent_one hent_one hent_one, ?_⟩
    simp only [X₁, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, W₁.hA_weigh.2]
    simp only [kron4, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have hX₂ : IsWeighingMatrixOn (k₂ ^ 2) X₂ := by
    refine ⟨kron4_entries hent_one W₂.hA_weigh.1 hent_one hent_one, ?_⟩
    simp only [X₂, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, W₂.hA_weigh.2]
    simp only [kron4, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have hX₃ : IsWeighingMatrixOn (k₃ ^ 2) X₃ := by
    refine ⟨kron4_entries hent_one hent_one W₃.hA_weigh.1 hent_one, ?_⟩
    simp only [X₃, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, W₃.hA_weigh.2]
    simp only [kron4, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  have hX₄ : IsWeighingMatrixOn (k₄ ^ 2) X₄ := by
    refine ⟨kron4_entries hent_one hent_one hent_one W₄.hA_weigh.1, ?_⟩
    simp only [X₄, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, W₄.hA_weigh.2]
    simp only [kron4, Matrix.kronecker_smul, Matrix.one_kronecker_one]
  have hRX₁ : permMat σ * X₁ * permMat σ = X₁ᵀ := by
    simp only [hR_eq, X₁, kron4_mul, kron4_transpose, Matrix.transpose_one, Matrix.mul_one,
      hR1, hS2, hS3, hS4]
  have hRX₂ : permMat σ * X₂ * permMat σ = X₂ᵀ := by
    simp only [hR_eq, X₂, kron4_mul, kron4_transpose, Matrix.transpose_one, Matrix.mul_one,
      hR2, hS1, hS3, hS4]
  have hRX₃ : permMat σ * X₃ * permMat σ = X₃ᵀ := by
    simp only [hR_eq, X₃, kron4_mul, kron4_transpose, Matrix.transpose_one, Matrix.mul_one,
      hR3, hS1, hS2, hS4]
  have hRX₄ : permMat σ * X₄ * permMat σ = X₄ᵀ := by
    simp only [hR_eq, X₄, kron4_mul, kron4_transpose, Matrix.transpose_one, Matrix.mul_one,
      hR4, hS1, hS2, hS3]
  obtain ⟨G, hG⟩ := goethalsSeidel X₁ X₂ X₃ X₄ σ hinv hX₁ hX₂ hX₃ hX₄ hRX₁ hRX₂ hRX₃ hRX₄
    (by simp only [X₁, X₂, kron4_mul, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₁, X₃, kron4_mul, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₁, X₄, kron4_mul, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₂, X₃, kron4_mul, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₂, X₄, kron4_mul, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₃, X₄, kron4_mul, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₁, X₂, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₁, X₃, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₁, X₄, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₂, X₃, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₂, X₄, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul])
    (by simp only [X₃, X₄, kron4_transpose, kron4_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul])
  rw [hsum] at hG
  let eα : Fin N ≃ (Fin W₁.n × Fin W₂.n) × (Fin W₃.n × Fin W₄.n) :=
    finProdFinEquiv.symm.trans (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm)
  let e4 : Fin (4 * N) ≃ Fin 4 × ((Fin W₁.n × Fin W₂.n) × (Fin W₃.n × Fin W₄.n)) :=
    finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr eα)
  exact ⟨N, hN_odd, G.submatrix e4 e4, isWeighingMatrixOn_submatrix_equiv hG e4⟩

private lemma frobenius_coin {p q m : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p q)
    (hm : p * q ≤ m) : ∃ a b : ℕ, a * p + b * q = m := by
  have : NeZero p := ⟨by omega⟩
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop.symm
  let b : ℕ := ((m : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)).val
  have hb_lt : b < p := ZMod.val_lt _
  have hbq_le : b * q ≤ m := by
    have : b * q ≤ p * q := Nat.mul_le_mul_right q (le_of_lt hb_lt)
    omega
  have hbq_mod : ((b * q : ℕ) : ZMod p) = (m : ZMod p) := by
    push_cast
    have hb_cast : (b : ZMod p) = (m : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) := ZMod.natCast_zmod_val _
    have hq_cast : (q : ZMod p) = (u : ZMod p) := by simp [u]
    rw [hb_cast, hq_cast, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hdvd : p ∣ m - b * q := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hbq_le, hbq_mod, sub_self]
  refine ⟨(m - b * q) / p, b, ?_⟩
  have h1 : (m - b * q) / p * p = m - b * q := Nat.div_mul_cancel hdvd
  omega

end AsymptoticProof

/--
**Asymptotic existence of weighing matrices** (Eades [Ea76]; Geramita–Seberry [GS79], Thm. 7.17):
for every fixed weight $w$, a weighing matrix $W(4m, w)$ exists for all sufficiently large multiples
$4m$.
-/
theorem weighing_matrix_conjecture.variants.asymptotic (w : ℕ) :
    ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  obtain ⟨Wpow, hWpow⟩ := exists_weighingMatrix_four_mul_two_pow w
  obtain ⟨N, hN_odd, Wodd, hWodd⟩ := exists_odd_weighingMatrix_four_mul w
  have hcop : Nat.Coprime (2 ^ w) N := by
    refine Nat.Coprime.pow_left w (Nat.prime_two.coprime_iff_not_dvd.mpr ?_)
    rcases hN_odd with ⟨t, rfl⟩
    omega
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ w * N, fun m hm => ?_⟩
  obtain ⟨a, b, hab⟩ := frobenius_coin (by positivity) hcop hm
  obtain ⟨Wa, hWa⟩ := isWeighingMatrix_mul_left hWpow a
  obtain ⟨Wb, hWb⟩ := isWeighingMatrix_mul_left hWodd b
  have hord : a * (4 * 2 ^ w) + b * (4 * N) = 4 * m := by
    calc a * (4 * 2 ^ w) + b * (4 * N) = 4 * (a * 2 ^ w + b * N) := by ring
      _ = 4 * m := by rw [hab]
  exact isWeighingMatrix_finCongr hord (isWeighingMatrix_add hWa hWb)

end WeighingMatrix
