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

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Disproof of Conjecture 3.7 of Booth–Vraciu (arXiv:2612.00554v1)

In M. D. Booth and A. Vraciu,
*A family of matrices detecting the weak Lefschetz property for monomial almost complete
intersections in three variables*,
[arXiv:2612.00554v1](https://arxiv.org/abs/2612.00554) (Nov 30 / Dec 2, 2026),
for a field $\mathbb{F}$ of characteristic zero, integer triples $(K, L, a_3)$ satisfying
equation (12) ($K, a_3 \ge 1$ and $K + a_3 \le L \le 2K$), and $\varepsilon \in \{0, 1\}$,
Equations (10)–(11) define a $2L \times 2L$ polynomial matrix $A^{(\varepsilon)}(t) \in
M_{2L}(\mathbb{F}[t])$ whose determinant controls the weak Lefschetz property of the
monomial almost complete intersection
$\mathbb{F}[x, y, z] / (x^{a_1 + t}, y^{a_2 + t}, z^{a_3 + t}, x^{a_1} y^{a_2} z^{a_3})$
under Assumptions 1.2 and Notation 2.4 ($K = (2a_2 - a_1 - a_3)/3$,
$L = (a_1 + a_2 + a_3)/3$).

Section 3 poses:

> **Conjecture 3.7.** Let $(K, L, a_3)$ be a triple of integers satisfying (12), and set
> $\delta = L - K$. Then the degree of $\det(A^{(\varepsilon)}(t))$ is
> $L^2 - a_3 \delta + \max\{0, \delta - K + 2a_3 - 3\}$.

We unconditionally **disprove Conjecture 3.7** over every field $\mathbb{F}$ of
characteristic zero, for both parities $\varepsilon \in \{0, 1\}$, and even under the full
geometric hypotheses of Assumptions 1.2:

1. **Smallest counterexample (`counterexample_5_10_5_eps0`, `counterexample_5_10_5_eps1`):**
   For $(K, L, a_3) = (5, 10, 5)$ (arising from $(a_1, a_2, a_3) = (10, 15, 5)$ under
   Assumptions 1.2), Conjecture 3.7 predicts degree $82$, whereas
   $\deg(\det A^{(\varepsilon)}(t)) \ge 83$ (in fact, exactly $83$) for both
   $\varepsilon = 0$ and $\varepsilon = 1$.

2. **Larger gap (`counterexample_6_12_6_eps0`, `counterexample_6_12_6_eps1`,
   `conjecture_3_7_gap_at_least_three`):**
   For $(K, L, a_3) = (6, 12, 6)$ (arising from $(a_1, a_2, a_3) = (12, 18, 6)$ under
   Assumptions 1.2), Conjecture 3.7 predicts degree $117$, whereas
   $\deg(\det A^{(\varepsilon)}(t)) \ge 120$ (exceeding the conjecture by at least $3$)
   for both $\varepsilon = 0$ and $\varepsilon = 1$.

   (Along the boundary $L = 2K, a_3 = K$, the true degree follows the quadratic law
   $3K^2 + \lfloor K^2 / 3 \rfloor$, which coincides accidentally with Booth–Vraciu's
   linear excess $3K^2 + 2K - 3$ at $K = 2, 3, 4$ and diverges quadratically from $K = 5$
   onward.)

3. **Main refutations (`not_conjecture_3_7`, `not_conjecture_3_7_under_assumptions_1_2`):**
   Conjecture 3.7 is false over every characteristic-zero field $\mathbb{F}$, both in its
   general form under (12) and when restricted to triples arising from Assumptions 1.2.

### Proof method (pure kernel verification, zero `native_decide`)

For $L = 2K, a_3 = K$ ($K \le 6$), clearing denominators by $18!$ reduces the determinant
degree bound to $(\mathbb{Z}/19\mathbb{Z})[t]$. Reindexing rows and columns exposes a
$2K \times 2K$ unit upper-triangular Toeplitz block $U(t) = \big(\binom{t}{c - r}\big)$
with explicit inverse $U(-t) = \big(\binom{-t}{c - r}\big)$ (proved via Chu–Vandermonde
in $(\mathbb{Z}/19\mathbb{Z})[t]$), reducing $\det(A^{(\varepsilon)}(t))$ via a Schur
complement to a $2K \times 2K$ polynomial matrix. Weighted polynomial reversal maps
$\deg(\det) \ge 4K^2 - K - (D - 1)$ to nonvanishing of the $u^{D - 1}$ coefficient in
$(\mathbb{Z}/19\mathbb{Z})[u]/(u^D)$, which is certified by pivot-free Kronecker-packed
$LU$ factorizations checked inside Lean's kernel via `decide`.
-/

@[expose] public section

namespace BoothVraciuWLP

/-! ### Exported definitions (verbatim from arXiv:2612.00554v1) -/

/-- Generalized binomial coefficient polynomial $\binom{p}{k} \in \mathbb{F}[t]$:
for $k \ge 0$, $\frac{1}{k!} \prod_{r=0}^{k-1} (p - r)$, and for $k < 0$, $0$
(Booth–Vraciu, Section 1 global convention). -/
noncomputable def polyChoose {F : Type*} [Field F] (p : Polynomial F) (k : ℤ) : Polynomial F :=
  if 0 ≤ k then
    let n := k.toNat
    Polynomial.C ((n.factorial : F)⁻¹) *
      ∏ r ∈ Finset.range n, (p - Polynomial.C (r : F))
  else
    0

/-- The $2L \times 2L$ polynomial matrix $A^{(\varepsilon)}(t) \in M_{2L}(\mathbb{F}[t])$
defined in Equations (10)–(11) of Booth–Vraciu (arXiv:2612.00554v1), using $0$-based
indices `row col : Fin (2 * L)` corresponding to $1$-based $i = \mathrm{row} + 1$ and
$j = \mathrm{col} + 1$. -/
noncomputable def boothVraciuMatrix (F : Type*) [Field F] (K L a₃ : ℕ) (eps : Fin 2) :
    Matrix (Fin (2 * L)) (Fin (2 * L)) (Polynomial F) :=
  fun row col =>
    if col.val < 2 * L - a₃ then
      if row.val < L then
        polyChoose Polynomial.X ((row.val : ℤ) - (col.val : ℤ) + (K : ℤ))
      else
        polyChoose Polynomial.X ((col.val : ℤ) - (row.val : ℤ) + (L : ℤ) - (K : ℤ))
    else
      let ℓ : ℕ := col.val - (2 * L - a₃)
      if row.val < L then
        let sgn : F := (-1 : F) ^ ((L : ℤ) - (K : ℤ) + (row.val : ℤ) + 1 - (ℓ : ℤ))
        Polynomial.C sgn *
          polyChoose
            (Polynomial.X + Polynomial.C (((L : ℤ) - (row.val : ℤ) - 1 + (ℓ : ℤ) : ℤ) : F))
            ((a₃ : ℤ) - 1)
      else
        let sgn : F := (-1 : F) ^ ((row.val : ℤ) + 1 - (K : ℤ) - (ℓ : ℤ) + (eps.val : ℤ))
        Polynomial.C sgn *
          polyChoose
            (Polynomial.C (((2 * (L : ℤ) - (row.val : ℤ) - 1 + (ℓ : ℤ) : ℤ) : F)))
            ((a₃ : ℤ) - 1)

/-- The admissibility conditions (12) of Booth–Vraciu (arXiv:2612.00554v1):
$K, a_3 \ge 1$ and $K + a_3 \le L \le 2K$. -/
def ValidTriple (K L a₃ : ℕ) : Prop :=
  1 ≤ K ∧ 1 ≤ a₃ ∧ K + a₃ ≤ L ∧ L ≤ 2 * K

/-- Assumptions 1.2 and Notation 2.4 of Booth–Vraciu (arXiv:2612.00554v1):
a triple $(a_1, a_2, a_3)$ of pairwise-distinct positive integers with
$3 \mid (a_1 + a_2 + a_3)$ and $a_1 + a_3 \le a_2 \le 2a_1 - a_3$, with
$K = (2a_2 - (a_1 + a_3))/3$ and $L = (a_1 + a_2 + a_3)/3$. -/
def SatisfiesAssumptions12 (a₁ a₂ a₃ K L : ℕ) : Prop :=
  1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧
  a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
  3 ∣ (a₁ + a₂ + a₃) ∧
  a₁ + a₃ ≤ a₂ ∧ a₂ + a₃ ≤ 2 * a₁ ∧
  3 * K + a₁ + a₃ = 2 * a₂ ∧
  3 * L = a₁ + a₂ + a₃

/-- The degree predicted by Conjecture 3.7 of Booth–Vraciu (arXiv:2612.00554v1):
$L^2 - a_3 \delta + \max\{0, \delta - K + 2a_3 - 3\}$, where $\delta = L - K$. -/
def conjecturedDeg (K L a₃ : ℕ) : ℕ :=
  let δ : ℤ := (L : ℤ) - (K : ℤ)
  ((L : ℤ) ^ 2 - (a₃ : ℤ) * δ + max 0 (δ - (K : ℤ) + 2 * (a₃ : ℤ) - 3)).toNat

end BoothVraciuWLP

end

namespace BoothVraciuWLP

/-! ### Part A: Characteristic-zero field independence and reduction modulo $19$ -/

private instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private lemma polyChoose_map {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) (p : Polynomial F₁) (k : ℤ) :
    (polyChoose p k).map φ = polyChoose (p.map φ) k := by
  unfold polyChoose
  split_ifs with hk
  · simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub]
  · simp

private lemma boothVraciuMatrix_map_ratCast {F : Type*} [Field F] [CharZero F]
    (K L a₃ : ℕ) (eps : Fin 2) :
    boothVraciuMatrix F K L a₃ eps =
      (Polynomial.mapRingHom (Rat.castHom F)).mapMatrix (boothVraciuMatrix ℚ K L a₃ eps) := by
  ext row col
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_mapRingHom,
    boothVraciuMatrix]
  split_ifs <;> simp [polyChoose_map, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_add, Polynomial.map_X, map_zpow₀]

private lemma natDegree_det_boothVraciuMatrix_eq_rat {F : Type*} [Field F] [CharZero F]
    (K L a₃ : ℕ) (eps : Fin 2) :
    (boothVraciuMatrix F K L a₃ eps).det.natDegree =
      (boothVraciuMatrix ℚ K L a₃ eps).det.natDegree := by
  rw [boothVraciuMatrix_map_ratCast, ← RingHom.map_det, Polynomial.coe_mapRingHom]
  exact Polynomial.natDegree_map_eq_of_injective (RingHom.injective (Rat.castHom F)) _

private def Dclear : ℕ := Nat.factorial 18

private def intSign (e : ℤ) : ℤ := if e % 2 = 0 then 1 else -1

private lemma intSign_cast {F : Type*} [Field F] (e : ℤ) :
    ((intSign e : ℤ) : F) = (-1 : F) ^ e := by
  unfold intSign
  rcases Int.even_or_odd' e with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m) % 2 = 0 := by omega
    rw [ite_eq_left h1, Int.cast_one, zpow_mul]
    have hsq : (-1 : F) ^ (2 : ℤ) = 1 := by norm_num
    rw [hsq, one_zpow]
  · have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right h1, Int.cast_neg, Int.cast_one,
      zpow_add_one₀ (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)), zpow_mul]
    have hsq : (-1 : F) ^ (2 : ℤ) = 1 := by norm_num
    rw [hsq, one_zpow, one_mul]

private noncomputable def polyChooseIntScaled (p : Polynomial ℤ) (k : ℤ) : Polynomial ℤ :=
  if 0 ≤ k then
    let n := k.toNat
    Polynomial.C ((Dclear / n.factorial : ℕ) : ℤ) *
      ∏ r ∈ Finset.range n, (p - Polynomial.C (r : ℤ))
  else
    0

private lemma polyChooseIntScaled_map {F : Type*} [Field F]
    (p : Polynomial ℤ) (k : ℤ) (hk : k ≤ 18)
    (hfac : ∀ n ≤ 18, ((n.factorial : ℕ) : F) ≠ 0) :
    (polyChooseIntScaled p k).map (Int.castRingHom F) =
      Polynomial.C (Dclear : F) * polyChoose (p.map (Int.castRingHom F)) k := by
  unfold polyChooseIntScaled polyChoose
  split_ifs with h0
  · have hn : k.toNat ≤ 18 := by omega
    have hne : ((k.toNat.factorial : ℕ) : F) ≠ 0 := hfac k.toNat hn
    have hdvd : k.toNat.factorial ∣ Dclear := Nat.factorial_dvd_factorial hn
    have hmul : (Dclear / k.toNat.factorial) * k.toNat.factorial = Dclear :=
      Nat.div_mul_cancel hdvd
    have hmulF : ((Dclear / k.toNat.factorial : ℕ) : F) * ((k.toNat.factorial : ℕ) : F) =
        (Dclear : F) := by rw [← Nat.cast_mul, hmul]
    have hdivF : ((Dclear / k.toNat.factorial : ℕ) : F) =
        (Dclear : F) * ((k.toNat.factorial : ℕ) : F)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hne).mpr hmulF
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub]
    simp only [eq_intCast, Int.cast_natCast]
    rw [hdivF, Polynomial.C_mul, mul_assoc]
  · simp

private noncomputable def boothVraciuIntScaled (K L a₃ : ℕ) (eps : Fin 2) :
    Matrix (Fin (2 * L)) (Fin (2 * L)) (Polynomial ℤ) :=
  fun row col =>
    if col.val < 2 * L - a₃ then
      if row.val < L then
        polyChooseIntScaled Polynomial.X ((row.val : ℤ) - (col.val : ℤ) + (K : ℤ))
      else
        polyChooseIntScaled Polynomial.X ((col.val : ℤ) - (row.val : ℤ) + (L : ℤ) - (K : ℤ))
    else
      let ℓ : ℕ := col.val - (2 * L - a₃)
      if row.val < L then
        let sgn : ℤ := intSign ((L : ℤ) - (K : ℤ) + (row.val : ℤ) + 1 - (ℓ : ℤ))
        Polynomial.C sgn *
          polyChooseIntScaled
            (Polynomial.X + Polynomial.C ((L : ℤ) - (row.val : ℤ) - 1 + (ℓ : ℤ)))
            ((a₃ : ℤ) - 1)
      else
        let sgn : ℤ := intSign ((row.val : ℤ) + 1 - (K : ℤ) - (ℓ : ℤ) + (eps.val : ℤ))
        Polynomial.C sgn *
          polyChooseIntScaled
            (Polynomial.C (2 * (L : ℤ) - (row.val : ℤ) - 1 + (ℓ : ℤ)))
            ((a₃ : ℤ) - 1)

private lemma boothVraciuIntScaled_map {F : Type*} [Field F]
    (K L a₃ : ℕ) (eps : Fin 2) (hLK : L + K ≤ 18) (hL2 : 2 * L ≤ 18 + K + a₃) (ha₃ : a₃ ≤ 19)
    (hfac : ∀ n ≤ 18, ((n.factorial : ℕ) : F) ≠ 0) :
    (Polynomial.mapRingHom (Int.castRingHom F)).mapMatrix (boothVraciuIntScaled K L a₃ eps) =
      Polynomial.C (Dclear : F) • boothVraciuMatrix F K L a₃ eps := by
  ext row col
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_mapRingHom,
    Matrix.smul_apply, smul_eq_mul, boothVraciuIntScaled, boothVraciuMatrix]
  split_ifs with hc hr hr
  · rw [polyChooseIntScaled_map _ _ (by omega) hfac, Polynomial.map_X]
  · rw [polyChooseIntScaled_map _ _ (by omega) hfac, Polynomial.map_X]
  · simp only [Polynomial.map_mul, Polynomial.map_C]
    rw [polyChooseIntScaled_map _ _ (by omega) hfac, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C]
    simp only [eq_intCast, intSign_cast]
    rw [mul_left_comm]
  · simp only [Polynomial.map_mul, Polynomial.map_C]
    rw [polyChooseIntScaled_map _ _ (by omega) hfac, Polynomial.map_C]
    simp only [eq_intCast, intSign_cast]
    rw [mul_left_comm]

private lemma factorial_ne_zero_zmod19 : ∀ n ≤ 18, ((n.factorial : ℕ) : ZMod 19) ≠ 0 := by
  intro n hn
  have h : ∀ m : Fin 19, ((m.val.factorial : ℕ) : ZMod 19) ≠ 0 := by decide
  exact h ⟨n, by omega⟩

private lemma Dclear_ne_zero_zmod19 : (Dclear : ZMod 19) ≠ 0 :=
  factorial_ne_zero_zmod19 18 (le_refl 18)

private lemma natDegree_det_zmod19_le_field {F : Type*} [Field F] [CharZero F]
    (K L a₃ : ℕ) (eps : Fin 2) (hLK : L + K ≤ 18) (hL2 : 2 * L ≤ 18 + K + a₃) (ha₃ : a₃ ≤ 19) :
    (boothVraciuMatrix (ZMod 19) K L a₃ eps).det.natDegree ≤
      (boothVraciuMatrix F K L a₃ eps).det.natDegree := by
  rw [natDegree_det_boothVraciuMatrix_eq_rat (F := F)]
  have hQ : ((boothVraciuIntScaled K L a₃ eps).det).map (Int.castRingHom ℚ) =
      Polynomial.C ((Dclear : ℚ) ^ (2 * L)) * (boothVraciuMatrix ℚ K L a₃ eps).det := by
    have hmap := congrArg Matrix.det
      (boothVraciuIntScaled_map (F := ℚ) K L a₃ eps hLK hL2 ha₃
        (fun n _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    rw [← RingHom.map_det, Polynomial.coe_mapRingHom, Matrix.det_smul, Fintype.card_fin,
      ← Polynomial.C_pow] at hmap
    exact hmap
  have hZ : ((boothVraciuIntScaled K L a₃ eps).det).map (Int.castRingHom (ZMod 19)) =
      Polynomial.C ((Dclear : ZMod 19) ^ (2 * L)) *
        (boothVraciuMatrix (ZMod 19) K L a₃ eps).det := by
    have hmap := congrArg Matrix.det
      (boothVraciuIntScaled_map (F := ZMod 19) K L a₃ eps hLK hL2 ha₃ factorial_ne_zero_zmod19)
    rw [← RingHom.map_det, Polynomial.coe_mapRingHom, Matrix.det_smul, Fintype.card_fin,
      ← Polynomial.C_pow] at hmap
    exact hmap
  have hdegQ : (boothVraciuIntScaled K L a₃ eps).det.natDegree =
      (boothVraciuMatrix ℚ K L a₃ eps).det.natDegree := by
    have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    have h1 := Polynomial.natDegree_map_eq_of_injective hinj
      (boothVraciuIntScaled K L a₃ eps).det
    rw [← h1, hQ,
      Polynomial.natDegree_C_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 18)))]
  have hdegZ : (boothVraciuMatrix (ZMod 19) K L a₃ eps).det.natDegree =
      (((boothVraciuIntScaled K L a₃ eps).det).map (Int.castRingHom (ZMod 19))).natDegree := by
    rw [hZ, Polynomial.natDegree_C_mul (pow_ne_zero _ Dclear_ne_zero_zmod19)]
  rw [hdegZ, ← hdegQ]
  exact Polynomial.natDegree_map_le

/-! ### Part B: Chu–Vandermonde identity in $(\mathbb{Z}/19\mathbb{Z})[t]$ -/

private lemma polyChoose_zero {F : Type*} [Field F] (p : Polynomial F) :
    polyChoose p 0 = 1 := by
  simp [polyChoose]

private lemma polyChoose_of_neg {F : Type*} [Field F] (p : Polynomial F) {k : ℤ} (hk : k < 0) :
    polyChoose p k = 0 := by
  unfold polyChoose
  rw [ite_eq_right (not_le.mpr hk)]

private lemma polyChoose_nat_succ_add_one (p : Polynomial (ZMod 19)) {n : ℕ} (hn : n < 18) :
    polyChoose (p + 1) ((n + 1 : ℕ) : ℤ) =
      polyChoose p ((n + 1 : ℕ) : ℤ) + polyChoose p (n : ℤ) := by
  have h0a : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
  have h0b : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg _
  unfold polyChoose
  rw [ite_eq_left h0a, ite_eq_left h0a, ite_eq_left h0b]
  simp only [Int.toNat_natCast]
  have hprod1 : ∏ r ∈ Finset.range (n + 1), (p + 1 - Polynomial.C (r : ZMod 19)) =
      (p + 1) * ∏ r ∈ Finset.range n, (p - Polynomial.C (r : ZMod 19)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, map_zero, sub_zero, Nat.cast_add, Nat.cast_one, map_add, map_one]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro r _
    ring
  have hprod2 : ∏ r ∈ Finset.range (n + 1), (p - Polynomial.C (r : ZMod 19)) =
      (∏ r ∈ Finset.range n, (p - Polynomial.C (r : ZMod 19))) *
        (p - Polynomial.C (n : ZMod 19)) := Finset.prod_range_succ _ n
  have hfac_ne : (((n + 1 : ℕ) : ZMod 19)) ≠ 0 := by
    have h : ∀ m : Fin 18, (((m.val + 1 : ℕ) : ZMod 19)) ≠ 0 := by decide
    exact h ⟨n, hn⟩
  have hinv : ((n.factorial : ZMod 19))⁻¹ =
      (((n + 1).factorial : ZMod 19))⁻¹ * ((n + 1 : ℕ) : ZMod 19) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm (((n + 1 : ℕ) : ZMod 19)⁻¹),
      mul_assoc, inv_mul_cancel₀ hfac_ne, mul_one]
  rw [hprod1, hprod2, hinv, Polynomial.C_mul]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
  ring

private lemma polyChoose_coeff_eq_zero_of_gt {F : Type*} [Field F]
    {p : Polynomial F} (hp : ∀ m > 1, p.coeff m = 0) (k : ℤ) {m : ℕ} (hm : m > k.toNat) :
    (polyChoose p k).coeff m = 0 := by
  unfold polyChoose
  split_ifs with h0
  · suffices h : ∀ n : ℕ, ∀ m > n, (∏ r ∈ Finset.range n, (p - Polynomial.C (r : F))).coeff m = 0 by
      rw [Polynomial.coeff_C_mul, h k.toNat m hm, mul_zero]
    intro n
    induction n with
    | zero =>
      intro m hm
      simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
      rw [ite_eq_right (by omega)]
    | succ n ih =>
      intro m hm
      rw [Finset.prod_range_succ, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : x.1 > n
      · rw [ih x.1 hx1, zero_mul]
      · have hx2 : x.2 > 1 := by omega
        have hc : (p - Polynomial.C (n : F)).coeff x.2 = 0 := by
          rw [Polynomial.coeff_sub, hp x.2 hx2, Polynomial.coeff_C, ite_eq_right (by omega), sub_zero]
        rw [hc, mul_zero]
  · simp

private noncomputable def chuPoly (d : ℕ) : Polynomial (ZMod 19) :=
  ∑ k ∈ Finset.range (d + 1),
    polyChoose Polynomial.X (k : ℤ) * polyChoose (-Polynomial.X) ((d - k : ℕ) : ℤ)

private lemma chuPoly_shift_eq {d : ℕ} (hd : d ≤ 18) :
    ∑ k ∈ Finset.range (d + 1),
      polyChoose (Polynomial.X + 1) (k : ℤ) * polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ) =
    chuPoly d := by
  cases d with
  | zero => simp [chuPoly, polyChoose_zero]
  | succ d =>
    unfold chuPoly
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, Nat.sub_zero, polyChoose_zero, one_mul]
    have hsplit :
        ∑ k ∈ Finset.range (d + 1),
          polyChoose ((Polynomial.X : Polynomial (ZMod 19)) + 1) ((k + 1 : ℕ) : ℤ) *
            polyChoose (-Polynomial.X - 1) ((d + 1 - (k + 1) : ℕ) : ℤ) =
        (∑ k ∈ Finset.range (d + 1),
          polyChoose Polynomial.X ((k + 1 : ℕ) : ℤ) *
            polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ)) +
        (∑ k ∈ Finset.range (d + 1),
          polyChoose Polynomial.X (k : ℤ) *
            polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [polyChoose_nat_succ_add_one Polynomial.X (by omega), add_mul, Nat.add_sub_add_right]
    rw [hsplit]
    have hcomb1 :
        (∑ k ∈ Finset.range (d + 1),
          polyChoose (Polynomial.X : Polynomial (ZMod 19)) ((k + 1 : ℕ) : ℤ) *
            polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ)) +
        polyChoose (-Polynomial.X - 1) ((d + 1 : ℕ) : ℤ) =
        ∑ k ∈ Finset.range (d + 2),
          polyChoose Polynomial.X (k : ℤ) *
            polyChoose (-Polynomial.X - 1) ((d + 1 - k : ℕ) : ℤ) := by
      symm
      rw [Finset.sum_range_succ']
      simp [polyChoose_zero]
    calc
      (∑ k ∈ Finset.range (d + 1),
          polyChoose Polynomial.X ((k + 1 : ℕ) : ℤ) *
            polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ)) +
        (∑ k ∈ Finset.range (d + 1),
          polyChoose Polynomial.X (k : ℤ) *
            polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ)) +
        polyChoose (-Polynomial.X - 1) ((d + 1 : ℕ) : ℤ)
      _ = ((∑ k ∈ Finset.range (d + 1),
            polyChoose Polynomial.X ((k + 1 : ℕ) : ℤ) *
              polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ)) +
          polyChoose (-Polynomial.X - 1) ((d + 1 : ℕ) : ℤ)) +
          (∑ k ∈ Finset.range (d + 1),
            polyChoose Polynomial.X (k : ℤ) *
              polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ)) := by ring
      _ = (∑ k ∈ Finset.range (d + 2),
            polyChoose Polynomial.X (k : ℤ) *
              polyChoose (-Polynomial.X - 1) ((d + 1 - k : ℕ) : ℤ)) +
          (∑ k ∈ Finset.range (d + 1),
            polyChoose Polynomial.X (k : ℤ) *
              polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ)) := by rw [hcomb1]
      _ = (∑ k ∈ Finset.range (d + 1),
            polyChoose Polynomial.X (k : ℤ) *
              polyChoose (-Polynomial.X - 1) ((d + 1 - k : ℕ) : ℤ)) +
          polyChoose Polynomial.X ((d + 1 : ℕ) : ℤ) *
            polyChoose (-Polynomial.X - 1) ((0 : ℕ) : ℤ) +
          (∑ k ∈ Finset.range (d + 1),
            polyChoose Polynomial.X (k : ℤ) *
              polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ)) := by
            rw [Finset.sum_range_succ]; simp
      _ = (∑ k ∈ Finset.range (d + 1),
            polyChoose Polynomial.X (k : ℤ) *
              (polyChoose (-Polynomial.X - 1) ((d + 1 - k : ℕ) : ℤ) +
               polyChoose (-Polynomial.X - 1) ((d - k : ℕ) : ℤ))) +
          polyChoose Polynomial.X ((d + 1 : ℕ) : ℤ) *
            polyChoose (-Polynomial.X) ((0 : ℕ) : ℤ) := by
            rw [add_right_comm, ← Finset.sum_add_distrib]
            simp only [Nat.cast_zero, polyChoose_zero]
            congr 1
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = (∑ k ∈ Finset.range (d + 1),
            polyChoose Polynomial.X (k : ℤ) *
              polyChoose (-Polynomial.X) ((d + 1 - k : ℕ) : ℤ)) +
          polyChoose Polynomial.X ((d + 1 : ℕ) : ℤ) *
            polyChoose (-Polynomial.X) ((0 : ℕ) : ℤ) := by
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have hsub : d + 1 - k = (d - k) + 1 := by omega
            rw [hsub, ← polyChoose_nat_succ_add_one (-Polynomial.X - 1) (by omega)]
            congr 2
            ring
      _ = ∑ k ∈ Finset.range (d + 2),
            polyChoose Polynomial.X (k : ℤ) *
              polyChoose (-Polynomial.X) ((d + 1 - k : ℕ) : ℤ) := by
            symm
            rw [Finset.sum_range_succ]
            simp

private lemma chuPoly_eval_add_one {d : ℕ} (hd : d ≤ 18) (x : ZMod 19) :
    (chuPoly d).eval (x + 1) = (chuPoly d).eval x := by
  have h := congrArg (Polynomial.eval x) (chuPoly_shift_eq hd)
  rw [← h]
  unfold chuPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  · simp [polyChoose, Polynomial.eval_prod]
  · simp only [polyChoose, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_one]
    congr 1
    apply Finset.prod_congr rfl
    intro r _
    ring

private lemma chuPoly_eval_zero {d : ℕ} (hd : 1 ≤ d) : (chuPoly d).eval 0 = 0 := by
  unfold chuPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Polynomial.eval_mul]
  have eval_zero_of_pos : ∀ {p : Polynomial (ZMod 19)} {n : ℕ},
      p.eval 0 = 0 → 1 ≤ n → (polyChoose p (n : ℤ)).eval 0 = 0 := by
    intro p n hp hn
    simp only [polyChoose, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.prod_eq_zero h0 (by simp [hp]), mul_zero]
  by_cases hk0 : k = 0
  · subst hk0
    rw [eval_zero_of_pos (p := -Polynomial.X) (n := d - 0) (by simp) (by omega), mul_zero]
  · rw [eval_zero_of_pos (p := Polynomial.X) (n := k) (by simp) (by omega), zero_mul]

private lemma chuPoly_eq_zero {d : ℕ} (hd1 : 1 ≤ d) (hd18 : d ≤ 18) : chuPoly d = 0 := by
  have heval_nat : ∀ m : ℕ, (chuPoly d).eval (m : ZMod 19) = 0 := by
    intro m
    induction m with
    | zero => simpa using chuPoly_eval_zero hd1
    | succ m ih =>
      rw [Nat.cast_succ, chuPoly_eval_add_one hd18, ih]
  have heval_all : ∀ x : ZMod 19, (chuPoly d).eval x = 0 := by
    intro x
    rw [← ZMod.natCast_zmod_val x]
    exact heval_nat x.val
  have hdeg : (chuPoly d).natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro m hm
    unfold chuPoly
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 > k
    · rw [polyChoose_coeff_eq_zero_of_gt (by intro j hj; simp [Polynomial.coeff_X, show 1 ≠ j by omega])
        (k : ℤ) (by simpa using hx1), zero_mul]
    · have hx2 : x.2 > d - k := by omega
      rw [polyChoose_coeff_eq_zero_of_gt (by intro j hj; simp [Polynomial.coeff_X, show 1 ≠ j by omega])
        ((d - k : ℕ) : ℤ) (by simpa using hx2), mul_zero]
  by_contra hne
  have hsub : (Finset.univ : Finset (ZMod 19)).val ⊆ (chuPoly d).roots := by
    intro x _
    exact (Polynomial.mem_roots hne).mpr (heval_all x)
  have hcard := Polynomial.card_le_degree_of_subset_roots hsub
  have huniv : (Finset.univ : Finset (ZMod 19)).card = 19 := by decide
  omega

/-! ### Part C: Block Schur complement reduction ($4K \times 4K \to 2K \times 2K$) -/

private def rowEquiv (K : ℕ) : Fin (2 * K) ⊕ Fin (2 * K) ≃ Fin (2 * (2 * K)) where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr r => ⟨2 * K + r.val, by omega⟩
  invFun row :=
    if h : row.val < 2 * K then Sum.inl ⟨row.val, h⟩
    else Sum.inr ⟨row.val - 2 * K, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr r =>
      have h : ¬ (2 * K + r.val < 2 * K) := by omega
      simp [h]
  right_inv row := by
    dsimp only
    by_cases h : row.val < 2 * K
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext; dsimp; omega

private def colEquiv (K : ℕ) : Fin (2 * K) ⊕ Fin (2 * K) ≃ Fin (2 * (2 * K)) where
  toFun
    | Sum.inl k =>
      if k.val < K then ⟨k.val, by omega⟩
      else ⟨2 * K + k.val, by omega⟩
    | Sum.inr c => ⟨K + c.val, by omega⟩
  invFun col :=
    if h1 : col.val < K then Sum.inl ⟨col.val, by omega⟩
    else if h2 : col.val < 3 * K then Sum.inr ⟨col.val - K, by omega⟩
    else Sum.inl ⟨col.val - 2 * K, by omega⟩
  left_inv x := by
    cases x with
    | inl k =>
      dsimp only
      by_cases hk : k.val < K
      · simp [hk]
      · have h1 : ¬ (2 * K + k.val < K) := by omega
        have h2 : ¬ (2 * K + k.val < 3 * K) := by omega
        simp only [hk, ↓reduceIte, h1, ↓reduceDIte, h2]
        congr 1; ext; dsimp; omega
    | inr c =>
      have h1 : ¬ (K + c.val < K) := by omega
      have h2 : K + c.val < 3 * K := by omega
      simp [h1, h2]
  right_inv col := by
    dsimp only
    by_cases h1 : col.val < K
    · simp [h1]
    · by_cases h2 : col.val < 3 * K
      · simp only [h1, ↓reduceDIte, h2]
        ext; dsimp; omega
      · have h3 : ¬ (col.val - 2 * K < K) := by omega
        simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
        ext; dsimp; omega

private noncomputable def M11Mod (K : ℕ) :
    Matrix (Fin (2 * K)) (Fin (2 * K)) (Polynomial (ZMod 19)) :=
  fun i k =>
    if k.val < K then
      polyChoose Polynomial.X ((i.val : ℤ) - (k.val : ℤ) + (K : ℤ))
    else
      let ℓ : ℕ := k.val - K
      let sgn : ZMod 19 := (-1 : ZMod 19) ^ ((K : ℤ) + (i.val : ℤ) + 1 - (ℓ : ℤ))
      Polynomial.C sgn *
        polyChoose
          (Polynomial.X + Polynomial.C (((2 * (K : ℤ) - (i.val : ℤ) - 1 + (ℓ : ℤ) : ℤ) : ZMod 19)))
          ((K : ℤ) - 1)

private noncomputable def M12Mod (K : ℕ) :
    Matrix (Fin (2 * K)) (Fin (2 * K)) (Polynomial (ZMod 19)) :=
  fun i c => polyChoose Polynomial.X ((i.val : ℤ) - (c.val : ℤ))

private noncomputable def M21Mod (K : ℕ) (eps : Fin 2) :
    Matrix (Fin (2 * K)) (Fin (2 * K)) (Polynomial (ZMod 19)) :=
  fun r k =>
    if k.val < K then
      0
    else
      let ℓ : ℕ := k.val - K
      let sgn : ZMod 19 := (-1 : ZMod 19) ^ ((K : ℤ) + (r.val : ℤ) + 1 - (ℓ : ℤ) + (eps.val : ℤ))
      Polynomial.C sgn *
        polyChoose
          (Polynomial.C (((2 * (K : ℤ) - (r.val : ℤ) - 1 + (ℓ : ℤ) : ℤ) : ZMod 19)))
          ((K : ℤ) - 1)

private noncomputable def UMatMod (K : ℕ) :
    Matrix (Fin (2 * K)) (Fin (2 * K)) (Polynomial (ZMod 19)) :=
  fun r c => polyChoose Polynomial.X ((c.val : ℤ) - (r.val : ℤ))

private noncomputable def UInvMod (K : ℕ) :
    Matrix (Fin (2 * K)) (Fin (2 * K)) (Polynomial (ZMod 19)) :=
  fun r c => polyChoose (-Polynomial.X) ((c.val : ℤ) - (r.val : ℤ))

private noncomputable def reducedModMatrix (K : ℕ) (eps : Fin 2) :
    Matrix (Fin (2 * K)) (Fin (2 * K)) (Polynomial (ZMod 19)) :=
  M11Mod K - M12Mod K * (UInvMod K * M21Mod K eps)

private lemma reindexed_eq_fromBlocks (K : ℕ) (eps : Fin 2) :
    (boothVraciuMatrix (ZMod 19) K (2 * K) K eps).submatrix (rowEquiv K) (colEquiv K) =
      Matrix.fromBlocks (M11Mod K) (M12Mod K) (M21Mod K eps) (UMatMod K) := by
  refine Matrix.ext fun a b => ?_
  cases a with
  | inl i =>
    cases b with
    | inl k =>
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, rowEquiv, colEquiv,
        Equiv.coe_fn_mk, boothVraciuMatrix, M11Mod]
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceIte]
        have hc : k.val < 2 * (2 * K) - K := by omega
        simp [hc, i.isLt]
      · simp only [hk, ↓reduceIte]
        have hc : ¬ (2 * K + k.val < 2 * (2 * K) - K) := by omega
        have hell : 2 * K + k.val - (2 * (2 * K) - K) = k.val - K := by omega
        simp only [hc, ↓reduceIte, i.isLt, hell]
        have h1 : ((2 * K : ℕ) : ℤ) - (K : ℤ) + (i.val : ℤ) + 1 - ((k.val - K : ℕ) : ℤ) =
            (K : ℤ) + (i.val : ℤ) + 1 - ((k.val - K : ℕ) : ℤ) := by push_cast; ring
        have h2 : ((2 * K : ℕ) : ℤ) - (i.val : ℤ) - 1 + ((k.val - K : ℕ) : ℤ) =
            2 * (K : ℤ) - (i.val : ℤ) - 1 + ((k.val - K : ℕ) : ℤ) := by push_cast; ring
        rw [h1, h2]
    | inr c =>
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, rowEquiv, colEquiv,
        Equiv.coe_fn_mk, boothVraciuMatrix, M12Mod]
      have hc : K + c.val < 2 * (2 * K) - K := by omega
      simp only [hc, ↓reduceIte, i.isLt]
      congr 1; push_cast; ring
  | inr r =>
    cases b with
    | inl k =>
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, rowEquiv, colEquiv,
        Equiv.coe_fn_mk, boothVraciuMatrix, M21Mod]
      by_cases hk : k.val < K
      · simp only [hk, ↓reduceIte]
        have hc : k.val < 2 * (2 * K) - K := by omega
        have hr : ¬ (2 * K + r.val < 2 * K) := by omega
        simp only [hc, ↓reduceIte, hr]
        exact polyChoose_of_neg _ (by omega)
      · simp only [hk, ↓reduceIte]
        have hc : ¬ (2 * K + k.val < 2 * (2 * K) - K) := by omega
        have hr : ¬ (2 * K + r.val < 2 * K) := by omega
        have hell : 2 * K + k.val - (2 * (2 * K) - K) = k.val - K := by omega
        simp only [hc, ↓reduceIte, hr, hell]
        congr 1
        · congr 2; push_cast; ring
        · congr 1; congr 1; congr 1; push_cast; ring
    | inr c =>
      simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, rowEquiv, colEquiv,
        Equiv.coe_fn_mk, boothVraciuMatrix, UMatMod]
      have hc : K + c.val < 2 * (2 * K) - K := by omega
      have hr : ¬ (2 * K + r.val < 2 * K) := by omega
      simp only [hc, ↓reduceIte, hr]
      congr 1; push_cast; ring

private lemma UMatMod_det (K : ℕ) : (UMatMod K).det = 1 := by
  have htri : (UMatMod K).IsUpperTriangular := by
    intro r c hcr
    have hlt : c.val < r.val := hcr
    exact polyChoose_of_neg _ (by omega)
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_eq_one
  intro i _
  simp [UMatMod, polyChoose_zero]

private lemma UMatMod_mul_UInvMod {K : ℕ} (hK : 2 * K ≤ 19) :
    UMatMod K * UInvMod K = 1 := by
  refine Matrix.ext fun r s => ?_
  simp only [Matrix.mul_apply, Matrix.one_apply, UMatMod, UInvMod]
  by_cases hrs : s.val < r.val
  · rw [ite_eq_right (by intro h; subst h; omega)]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hcr : c.val < r.val
    · rw [polyChoose_of_neg Polynomial.X (by omega), zero_mul]
    · rw [polyChoose_of_neg (-Polynomial.X) (by omega), mul_zero]
  · have hle : r.val ≤ s.val := by omega
    let d := s.val - r.val
    have hsum : (∑ c : Fin (2 * K),
        polyChoose Polynomial.X ((c.val : ℤ) - (r.val : ℤ)) *
        polyChoose (-Polynomial.X) ((s.val : ℤ) - (c.val : ℤ))) = chuPoly d := by
      unfold chuPoly
      have hfilter :
          (∑ c : Fin (2 * K),
            polyChoose (Polynomial.X : Polynomial (ZMod 19)) ((c.val : ℤ) - (r.val : ℤ)) *
            polyChoose (-Polynomial.X) ((s.val : ℤ) - (c.val : ℤ))) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin (2 * K) => r.val ≤ c.val ∧ c.val ≤ s.val),
            polyChoose Polynomial.X ((c.val : ℤ) - (r.val : ℤ)) *
            polyChoose (-Polynomial.X) ((s.val : ℤ) - (c.val : ℤ)) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro c _ hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hc
        rcases hc with h1 | h2
        · rw [polyChoose_of_neg Polynomial.X (by omega), zero_mul]
        · rw [polyChoose_of_neg (-Polynomial.X) (by omega), mul_zero]
      rw [hfilter]
      refine Finset.sum_nbij (fun c => c.val - r.val) ?_ ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact Finset.mem_range.mpr (by omega)
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        dsimp only at heq
        ext; omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨⟨r.val + k, by omega⟩, ?_, by simp⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        congr 2 <;> omega
    rw [hsum]
    by_cases heq : r = s
    · subst heq
      rw [ite_eq_left rfl]
      simp [d, chuPoly, polyChoose_zero]
    · rw [ite_eq_right heq]
      have hd1 : 1 ≤ d := by
        have : r.val ≠ s.val := fun h => heq (Fin.ext h)
        omega
      have hd18 : d ≤ 18 := by omega
      exact chuPoly_eq_zero hd1 hd18

private lemma natDegree_det_eq_reducedModMatrix {K : ℕ} (hK : 2 * K ≤ 19) (eps : Fin 2) :
    (boothVraciuMatrix (ZMod 19) K (2 * K) K eps).det.natDegree =
      (reducedModMatrix K eps).det.natDegree := by
  let A := boothVraciuMatrix (ZMod 19) K (2 * K) K eps
  let σ : Equiv.Perm (Fin (2 * (2 * K))) := (rowEquiv K).symm.trans (colEquiv K)
  have hsub : A.submatrix (rowEquiv K) (colEquiv K) =
      (A.submatrix id σ).submatrix (rowEquiv K) (rowEquiv K) := by
    ext a b
    simp [σ]
  have hdet_reindex : (A.submatrix (rowEquiv K) (colEquiv K)).det =
      ((Equiv.Perm.sign σ : ℤ) : Polynomial (ZMod 19)) * A.det := by
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  have hdeg_reindex : (A.submatrix (rowEquiv K) (colEquiv K)).det.natDegree = A.det.natDegree := by
    rw [hdet_reindex]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [← hdeg_reindex, reindexed_eq_fromBlocks]
  let Q : Matrix (Fin (2 * K) ⊕ Fin (2 * K)) (Fin (2 * K) ⊕ Fin (2 * K)) (Polynomial (ZMod 19)) :=
    Matrix.fromBlocks 1 0 (-(UInvMod K * M21Mod K eps)) 1
  have hQdet : Q.det = 1 := by
    simp [Q]
  have hmul :
      Matrix.fromBlocks (M11Mod K) (M12Mod K) (M21Mod K eps) (UMatMod K) * Q =
        Matrix.fromBlocks (reducedModMatrix K eps) (M12Mod K) 0 (UMatMod K) := by
    simp only [Q, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, zero_add,
      Matrix.mul_neg, ← Matrix.mul_assoc, UMatMod_mul_UInvMod hK, Matrix.one_mul,
      add_neg_cancel, ← sub_eq_add_neg, reducedModMatrix]
  have hdet_eq :
      (Matrix.fromBlocks (M11Mod K) (M12Mod K) (M21Mod K eps) (UMatMod K)).det =
        (reducedModMatrix K eps).det := by
    calc
      (Matrix.fromBlocks (M11Mod K) (M12Mod K) (M21Mod K eps) (UMatMod K)).det
      _ = (Matrix.fromBlocks (M11Mod K) (M12Mod K) (M21Mod K eps) (UMatMod K)).det * Q.det := by
            rw [hQdet, mul_one]
      _ = (Matrix.fromBlocks (M11Mod K) (M12Mod K) (M21Mod K eps) (UMatMod K) * Q).det := by
            rw [Matrix.det_mul]
      _ = (Matrix.fromBlocks (reducedModMatrix K eps) (M12Mod K) 0 (UMatMod K)).det := by
            rw [hmul]
      _ = (reducedModMatrix K eps).det * (UMatMod K).det := Matrix.det_fromBlocks_zero₂₁ _ _ _
      _ = (reducedModMatrix K eps).det := by rw [UMatMod_det, mul_one]
  rw [hdet_eq]

/-! ### Part D: Weighted polynomial reversal of the Schur complement -/

private noncomputable def revPoly {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) :
    Polynomial R :=
  ∑ m ∈ Finset.range (d + 1), Polynomial.C (p.coeff m) * Polynomial.X ^ (d - m)

private lemma revPoly_coeff {R : Type*} [CommRing R] (d : ℕ) (p : Polynomial R) (k : ℕ) :
    (revPoly d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  unfold revPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ d
  · rw [ite_eq_left hk]
    rw [Finset.sum_eq_single (d - k)]
    · rw [ite_eq_left (by omega)]
    · intro m hm hne
      rw [Finset.mem_range] at hm
      rw [ite_eq_right (by omega)]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_range.mpr (by omega))
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    rw [ite_eq_right (by omega)]

private lemma revPoly_add {R : Type*} [CommRing R] (d : ℕ) (p q : Polynomial R) :
    revPoly d (p + q) = revPoly d p + revPoly d q := by
  ext k; simp [revPoly_coeff]; split_ifs <;> simp

private lemma revPoly_sub {R : Type*} [CommRing R] (d : ℕ) (p q : Polynomial R) :
    revPoly d (p - q) = revPoly d p - revPoly d q := by
  ext k; simp [revPoly_coeff]; split_ifs <;> simp

private lemma revPoly_C_mul {R : Type*} [CommRing R] (d : ℕ) (c : R) (p : Polynomial R) :
    revPoly d (Polynomial.C c * p) = Polynomial.C c * revPoly d p := by
  ext k; simp [revPoly_coeff]

private lemma revPoly_zsmul {R : Type*} [CommRing R] (d : ℕ) (z : ℤ) (p : Polynomial R) :
    revPoly d (z • p) = z • revPoly d p := by
  ext k; simp [revPoly_coeff]

private lemma revPoly_sum {R : Type*} [CommRing R] {ι : Type*} (d : ℕ)
    (s : Finset ι) (f : ι → Polynomial R) :
    revPoly d (∑ i ∈ s, f i) = ∑ i ∈ s, revPoly d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; simp [revPoly_coeff]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, revPoly_add, ih]

private lemma revPoly_add_deg {R : Type*} [CommRing R] {d : ℕ} (s : ℕ) {p : Polynomial R}
    (hp : ∀ m > d, p.coeff m = 0) :
    revPoly (d + s) p = Polynomial.X ^ s * revPoly d p := by
  ext k
  rw [revPoly_coeff, Polynomial.coeff_X_pow_mul']
  split_ifs with h1 h2 h3
  · rw [revPoly_coeff, ite_eq_left (by omega)]
    congr 1; omega
  · exact hp (d + s - k) (by omega)
  · rw [revPoly_coeff, ite_eq_right (by omega)]
  · rfl

private lemma coeff_mul_eq_zero_of_gt {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {p q : Polynomial R}
    (hp : ∀ m > d₁, p.coeff m = 0) (hq : ∀ m > d₂, q.coeff m = 0) {m : ℕ} (hm : m > d₁ + d₂) :
    (p * q).coeff m = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  by_cases h1 : x.1 > d₁
  · rw [hp x.1 h1, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

private lemma revPoly_mul {R : Type*} [CommRing R] {d₁ d₂ : ℕ} {p q : Polynomial R}
    (hp : ∀ m > d₁, p.coeff m = 0) (hq : ∀ m > d₂, q.coeff m = 0) :
    revPoly (d₁ + d₂) (p * q) = revPoly d₁ p * revPoly d₂ q := by
  ext k
  rw [revPoly_coeff]
  by_cases hk : k ≤ d₁ + d₂
  · rw [ite_eq_left hk, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have hL :
        (∑ x ∈ Finset.antidiagonal (d₁ + d₂ - k), p.coeff x.1 * q.coeff x.2) =
        ∑ x ∈ (Finset.antidiagonal (d₁ + d₂ - k)).filter (fun x => x.1 ≤ d₁ ∧ x.2 ≤ d₂),
          p.coeff x.1 * q.coeff x.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      simp only [Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [hp x.1 h1, zero_mul]
      · rw [hq x.2 h2, mul_zero]
    have hR :
        (∑ y ∈ Finset.antidiagonal k, (revPoly d₁ p).coeff y.1 * (revPoly d₂ q).coeff y.2) =
        ∑ y ∈ (Finset.antidiagonal k).filter (fun y => y.1 ≤ d₁ ∧ y.2 ≤ d₂),
          (revPoly d₁ p).coeff y.1 * (revPoly d₂ q).coeff y.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hy hnot
      simp only [Finset.mem_filter, hy, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [revPoly_coeff d₁, ite_eq_right (by omega), zero_mul]
      · rw [revPoly_coeff d₂, ite_eq_right (by omega), mul_zero]
    rw [hL, hR]
    refine Finset.sum_nbij (fun x => (d₁ - x.1, d₂ - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx₁ hx₂
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hy
      refine ⟨(d₁ - y.1, d₂ - y.2), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal]
        omega
      · ext <;> dsimp <;> omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
      rw [revPoly_coeff d₁, revPoly_coeff d₂, ite_eq_left (by omega), ite_eq_left (by omega)]
      congr 2 <;> omega
  · rw [ite_eq_right hk, Polynomial.coeff_mul]
    symm
    apply Finset.sum_eq_zero
    intro y hy
    rw [Finset.mem_antidiagonal] at hy
    by_cases h1 : y.1 ≤ d₁
    · rw [revPoly_coeff d₂, ite_eq_right (by omega), mul_zero]
    · rw [revPoly_coeff d₁, ite_eq_right h1, zero_mul]

private lemma revPoly_prod {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (d : ι → ℕ) (f : ι → Polynomial R)
    (hf : ∀ i ∈ s, ∀ m > d i, (f i).coeff m = 0) :
    (∀ m > ∑ i ∈ s, d i, (∏ i ∈ s, f i).coeff m = 0) ∧
    revPoly (∑ i ∈ s, d i) (∏ i ∈ s, f i) = ∏ i ∈ s, revPoly (d i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · intro m hm; simp only [Finset.sum_empty] at hm; simp [Polynomial.coeff_one, show m ≠ 0 by omega]
    · ext k; simp [revPoly_coeff, Polynomial.coeff_one]
  | insert a s ha ih =>
    have hfs : ∀ i ∈ s, ∀ m > d i, (f i).coeff m = 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa : ∀ m > d a, (f a).coeff m = 0 := hf a (Finset.mem_insert_self a s)
    obtain ⟨hdeg_s, hrev_s⟩ := ih hfs
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨fun m hm => coeff_mul_eq_zero_of_gt hfa hdeg_s hm,
      by rw [revPoly_mul hfa hdeg_s, hrev_s]⟩

private lemma revPoly_det {R : Type*} [CommRing R] {n : ℕ}
    (rw_w cw_w : Fin n → ℕ) (M : Matrix (Fin n) (Fin n) (Polynomial R))
    (hM : ∀ i j, ∀ m > rw_w i + cw_w j, (M i j).coeff m = 0) :
    revPoly (∑ i, rw_w i + ∑ j, cw_w j) M.det =
      (Matrix.of fun i j => revPoly (rw_w i + cw_w j) (M i j)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, revPoly_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have hsum : (∑ i : Fin n, (rw_w (σ i) + cw_w i)) = ∑ i, rw_w i + ∑ j, cw_w j := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ rw_w]
  rw [← hsum]
  change revPoly _ ((Equiv.Perm.sign σ : ℤ) • ∏ i, M (σ i) i) =
    (Equiv.Perm.sign σ : ℤ) • ∏ i, revPoly (rw_w (σ i) + cw_w i) (M (σ i) i)
  rw [revPoly_zsmul]
  congr 1
  exact (revPoly_prod Finset.univ (fun i => rw_w (σ i) + cw_w i) (fun i => M (σ i) i)
    (fun i _ => hM (σ i) i)).2

private lemma revPoly_polyChoose_linear (a b : ZMod 19) (n : ℕ) :
    revPoly n (polyChoose (Polynomial.C a * Polynomial.X + Polynomial.C b) (n : ℤ)) =
      Polynomial.C ((n.factorial : ZMod 19)⁻¹) *
        ∏ r ∈ Finset.range n, (Polynomial.C a + Polynomial.C (b - (r : ZMod 19)) * Polynomial.X) := by
  simp only [polyChoose, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  rw [revPoly_C_mul]
  congr 1
  have h1 : ∀ r : ℕ, ∀ m > 1,
      (Polynomial.C a * Polynomial.X + Polynomial.C b - Polynomial.C (r : ZMod 19)).coeff m = 0 := by
    intro r m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_C]
    simp [show m ≠ 1 by omega, show m ≠ 0 by omega]
  have hrev1 : ∀ r : ℕ,
      revPoly 1 (Polynomial.C a * Polynomial.X + Polynomial.C b - Polynomial.C (r : ZMod 19)) =
        Polynomial.C a + Polynomial.C (b - (r : ZMod 19)) * Polynomial.X := by
    intro r
    ext k
    rw [revPoly_coeff]
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [ite_eq_right (by omega)]
      simp
  have hp := (revPoly_prod (Finset.range n) (fun _ => 1)
    (fun r => Polynomial.C a * Polynomial.X + Polynomial.C b - Polynomial.C (r : ZMod 19))
    (fun r _ => h1 r)).2
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hp
  rw [hp]
  apply Finset.prod_congr rfl
  intro r _
  exact hrev1 r

private def rwWeight (K : ℕ) (i : Fin (2 * K)) : ℕ := i.val + 1

private def cwWeight (K : ℕ) (k : Fin (2 * K)) : ℕ :=
  if k.val < K then K - 1 - k.val else k.val - 1

private lemma totalWeight_eq (K : ℕ) (hK : 1 ≤ K) :
    (∑ i : Fin (2 * K), rwWeight K i) + (∑ k : Fin (2 * K), cwWeight K k) = 4 * K ^ 2 - K := by
  have hr : ∑ i : Fin (2 * K), rwWeight K i = ∑ i ∈ Finset.range (2 * K), (i + 1) := by
    unfold rwWeight
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) (2 * K)
  have hc : ∑ k : Fin (2 * K), cwWeight K k =
      (∑ k ∈ Finset.range K, (K - 1 - k)) + (∑ ℓ ∈ Finset.range K, (K + ℓ - 1)) := by
    unfold cwWeight
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < K then K - 1 - k else k - 1) (2 * K)]
    rw [show 2 * K = K + K by omega, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      rw [ite_eq_left (Finset.mem_range.mp hk)]
    · apply Finset.sum_congr rfl
      intro ℓ _
      rw [ite_eq_right (by omega)]
  have hsum_id : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases m with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
  have h1 : 2 * ∑ i ∈ Finset.range (2 * K), (i + 1) = 2 * K * (2 * K + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      mul_add, hsum_id]
    have hK2 : 2 * K ≥ 1 := by omega
    zify [hK2]
    ring
  have h2 : ∑ k ∈ Finset.range K, (K - 1 - k) = ∑ j ∈ Finset.range K, j := by
    refine Finset.sum_nbij (fun k => K - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      dsimp only at heq
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨K - 1 - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      dsimp only; omega
    · intro k _; rfl
  have h3 : 2 * ((∑ k ∈ Finset.range K, (K - 1 - k)) +
      (∑ ℓ ∈ Finset.range K, (K + ℓ - 1))) = 4 * K * (K - 1) := by
    rw [h2]
    have hshift : ∑ ℓ ∈ Finset.range K, (K + ℓ - 1) =
        ∑ ℓ ∈ Finset.range K, ((K - 1) + ℓ) := by
      apply Finset.sum_congr rfl; intro ℓ _; omega
    rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hi := hsum_id K
    zify [hK] at hi ⊢
    nlinarith
  rw [hr, hc]
  have hge : K ≤ 4 * K ^ 2 := by nlinarith
  zify [hge, hK] at h1 h3 ⊢
  nlinarith

private lemma polyChoose_nat_eval_C {F : Type*} [Field F]
    (m k : ℕ) (hfac : ((k.factorial : ℕ) : F) ≠ 0) :
    polyChoose (Polynomial.C (m : F)) (k : ℤ) = Polynomial.C ((Nat.choose m k : ℕ) : F) := by
  simp only [polyChoose, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  have hprod : ∀ n : ℕ, ∏ r ∈ Finset.range n, (Polynomial.C (m : F) - Polynomial.C (r : F)) =
      Polynomial.C ((Nat.descFactorial m n : ℕ) : F) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ← Polynomial.C_sub, ← Polynomial.C_mul,
        Nat.descFactorial_succ]
      congr 1
      by_cases hmn : n ≤ m
      · rw [Nat.cast_mul, Nat.cast_sub hmn, mul_comm]
      · have h0 : Nat.descFactorial m n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [h0]
  rw [hprod k, ← Polynomial.C_mul]
  congr 1
  have hch : Nat.choose m k * k.factorial = Nat.descFactorial m k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hchF : ((Nat.choose m k : ℕ) : F) * ((k.factorial : ℕ) : F) =
      ((Nat.descFactorial m k : ℕ) : F) := by rw [← Nat.cast_mul, hch]
  rw [mul_comm, ← (eq_mul_inv_iff_mul_eq₀ hfac).mpr hchF]

private noncomputable def revReducedModMatrix (K : ℕ) (eps : Fin 2) :
    Matrix (Fin (2 * K)) (Fin (2 * K)) (Polynomial (ZMod 19)) :=
  Matrix.of fun i k => revPoly (rwWeight K i + cwWeight K k) (reducedModMatrix K eps i k)

private lemma reducedModMatrix_deg_bound {K : ℕ} (hK1 : 1 ≤ K) (hK6 : K ≤ 6) (eps : Fin 2)
    (i k : Fin (2 * K)) :
    ∀ m > rwWeight K i + cwWeight K k, (reducedModMatrix K eps i k).coeff m = 0 := by
  have hX : ∀ m > 1, (Polynomial.X : Polynomial (ZMod 19)).coeff m = 0 := by
    intro m hm; simp [Polynomial.coeff_X, show 1 ≠ m by omega]
  have hnegX : ∀ m > 1, (-Polynomial.X : Polynomial (ZMod 19)).coeff m = 0 := by
    intro m hm; simp [Polynomial.coeff_X, show 1 ≠ m by omega]
  have hXadd : ∀ c : ZMod 19, ∀ m > 1,
      (Polynomial.X + Polynomial.C c : Polynomial (ZMod 19)).coeff m = 0 := by
    intro c m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  unfold reducedModMatrix
  simp only [Matrix.sub_apply, Matrix.mul_apply, M11Mod, M12Mod, UInvMod, M21Mod]
  by_cases hk : k.val < K
  · simp only [hk, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_zero]
    intro m hm
    have hd : rwWeight K i + cwWeight K k = ((i.val : ℤ) - (k.val : ℤ) + (K : ℤ)).toNat := by
      unfold rwWeight cwWeight
      rw [ite_eq_left hk]
      omega
    exact polyChoose_coeff_eq_zero_of_gt hX _ (by omega)
  · simp only [hk, ↓reduceIte]
    intro m hm
    have hd : rwWeight K i + cwWeight K k = i.val + k.val := by
      unfold rwWeight cwWeight
      rw [ite_eq_right hk]
      omega
    rw [Polynomial.coeff_sub]
    have h1 :
        (Polynomial.C ((-1 : ZMod 19) ^ ((K : ℤ) + (i.val : ℤ) + 1 - ((k.val - K : ℕ) : ℤ))) *
          polyChoose
            (Polynomial.X +
              Polynomial.C (((2 * (K : ℤ) - (i.val : ℤ) - 1 + ((k.val - K : ℕ) : ℤ) : ℤ) : ZMod 19)))
            ((K : ℤ) - 1)).coeff m = 0 := by
      rw [Polynomial.coeff_C_mul]
      rw [polyChoose_coeff_eq_zero_of_gt (hXadd _) ((K : ℤ) - 1) (by omega), mul_zero]
    have h2 :
        (∑ c : Fin (2 * K),
          polyChoose Polynomial.X ((i.val : ℤ) - (c.val : ℤ)) *
          ∑ r : Fin (2 * K),
            polyChoose (-Polynomial.X) ((r.val : ℤ) - (c.val : ℤ)) *
            (Polynomial.C
                ((-1 : ZMod 19) ^
                  ((K : ℤ) + (r.val : ℤ) + 1 - ((k.val - K : ℕ) : ℤ) + (eps.val : ℤ))) *
              polyChoose
                (Polynomial.C
                  (((2 * (K : ℤ) - (r.val : ℤ) - 1 + ((k.val - K : ℕ) : ℤ) : ℤ) : ZMod 19)))
                ((K : ℤ) - 1))).coeff m = 0 := by
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro c _
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro r _
      by_cases hrc : c.val ≤ i.val ∧ c.val ≤ r.val
      · by_cases hrk : r.val ≤ k.val
        · have htop : ((2 * (K : ℤ) - (r.val : ℤ) - 1 + ((k.val - K : ℕ) : ℤ) : ℤ) : ZMod 19) =
              ((2 * K - 1 - r.val + (k.val - K) : ℕ) : ZMod 19) := by
            push_cast [show 1 ≤ 2 * K by omega, show r.val ≤ 2 * K - 1 by omega]
            ring
          rw [htop, show (K : ℤ) - 1 = ((K - 1 : ℕ) : ℤ) by omega,
            polyChoose_nat_eval_C _ (K - 1) (factorial_ne_zero_zmod19 (K - 1) (by omega)),
            ← mul_assoc, ← Polynomial.C_mul, mul_comm _ (Polynomial.C _), Polynomial.coeff_C_mul]
          have hmul0 := coeff_mul_eq_zero_of_gt (d₁ := i.val - c.val) (d₂ := r.val - c.val)
            (fun j hj => polyChoose_coeff_eq_zero_of_gt hX ((i.val : ℤ) - (c.val : ℤ)) (by omega))
            (fun j hj => polyChoose_coeff_eq_zero_of_gt hnegX ((r.val : ℤ) - (c.val : ℤ)) (by omega))
            (m := m) (by omega)
          rw [hmul0, mul_zero]
        · have htop : ((2 * (K : ℤ) - (r.val : ℤ) - 1 + ((k.val - K : ℕ) : ℤ) : ℤ) : ZMod 19) =
              ((2 * K - 1 - r.val + (k.val - K) : ℕ) : ZMod 19) := by
            push_cast [show 1 ≤ 2 * K by omega, show r.val ≤ 2 * K - 1 by omega]
            ring
          rw [htop, show (K : ℤ) - 1 = ((K - 1 : ℕ) : ℤ) by omega,
            polyChoose_nat_eval_C _ (K - 1) (factorial_ne_zero_zmod19 (K - 1) (by omega)),
            Nat.choose_eq_zero_of_lt (by omega)]
          simp
      · rw [not_and_or] at hrc
        rcases hrc with hci | hcr
        · rw [polyChoose_of_neg Polynomial.X (by omega)]; simp
        · rw [polyChoose_of_neg (-Polynomial.X) (by omega)]; simp
    rw [h1, h2, sub_zero]

private lemma revPoly_det_reducedModMatrix {K : ℕ} (hK1 : 1 ≤ K) (hK6 : K ≤ 6) (eps : Fin 2) :
    revPoly (4 * K ^ 2 - K) (reducedModMatrix K eps).det =
      (revReducedModMatrix K eps).det := by
  rw [← totalWeight_eq K hK1]
  exact revPoly_det (rwWeight K) (cwWeight K) (reducedModMatrix K eps)
    (reducedModMatrix_deg_bound hK1 hK6 eps)

private lemma natDegree_ge_of_revDet_coeff_ne_zero {F : Type*} [Field F] [CharZero F]
    {K D : ℕ} (hK1 : 1 ≤ K) (hK6 : K ≤ 6) (hDW : D - 1 ≤ 4 * K ^ 2 - K)
    (eps : Fin 2)
    (hcoeff : (revReducedModMatrix K eps).det.coeff (D - 1) ≠ 0) :
    4 * K ^ 2 - K - (D - 1) ≤ (boothVraciuMatrix F K (2 * K) K eps).det.natDegree := by
  rw [← revPoly_det_reducedModMatrix hK1 hK6 eps, revPoly_coeff, ite_eq_left hDW] at hcoeff
  have h1 : 4 * K ^ 2 - K - (D - 1) ≤ (reducedModMatrix K eps).det.natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff
  have h2 : (reducedModMatrix K eps).det.natDegree =
      (boothVraciuMatrix (ZMod 19) K (2 * K) K eps).det.natDegree :=
    (natDegree_det_eq_reducedModMatrix (by omega) eps).symm
  have h3 : (boothVraciuMatrix (ZMod 19) K (2 * K) K eps).det.natDegree ≤
      (boothVraciuMatrix F K (2 * K) K eps).det.natDegree :=
    natDegree_det_zmod19_le_field K (2 * K) K eps (by omega) (by omega) (by omega)
  omega

/-! ### Part E: Truncated polynomial quotient ring and Kronecker-packed LU verifier -/

private abbrev TruncPoly (D : ℕ) :=
  Polynomial (ZMod 19) ⧸ Ideal.span {(Polynomial.X : Polynomial (ZMod 19)) ^ D}

private noncomputable abbrev truncHom (D : ℕ) : Polynomial (ZMod 19) →+* TruncPoly D :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial (ZMod 19)) ^ D})

private lemma truncHom_eq_iff (D : ℕ) (p q : Polynomial (ZMod 19)) :
    truncHom D p = truncHom D q ↔ ∀ k < D, p.coeff k = q.coeff k := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp [sub_eq_zero]

private def B : ℕ := 131072

private def inv19 (n : ℕ) : ℕ :=
  match n % 19 with
  | 1 => 1 | 2 => 10 | 3 => 13 | 4 => 5 | 5 => 4 | 6 => 16
  | 7 => 11 | 8 => 12 | 9 => 17 | 10 => 2 | 11 => 7 | 12 => 8
  | 13 => 3 | 14 => 15 | 15 => 14 | 16 => 6 | 17 => 9 | 18 => 18
  | _ => 0

private lemma inv19_spec (n : ℕ) (hn : n % 19 ≠ 0) :
    ((inv19 n : ℕ) : ZMod 19) = ((n : ZMod 19))⁻¹ := by
  have hfin : ∀ m : Fin 19, m.val ≠ 0 → (inv19 m.val * m.val) % 19 = 1 := by decide
  have h1 := hfin ⟨n % 19, Nat.mod_lt n (by decide)⟩ hn
  have hmod : inv19 (n % 19) = inv19 n := by unfold inv19; rw [Nat.mod_mod]
  rw [hmod] at h1
  have hmul : ((inv19 n : ℕ) : ZMod 19) * ((n : ℕ) : ZMod 19) = 1 := by
    rw [← ZMod.natCast_mod n 19, ← Nat.cast_mul, ← ZMod.natCast_mod, h1, Nat.cast_one]
  exact eq_inv_of_mul_eq_one_left hmul

private def reduceMod19 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x => ((x % B) % 19) + B * reduceMod19 d (x / B)

private def packMul (D a b : ℕ) : ℕ := reduceMod19 D (a * b)

private def packScale (D c a : ℕ) : ℕ := reduceMod19 D ((c % 19) * a)

private def packShift (D s a : ℕ) : ℕ :=
  if s < D then reduceMod19 D (a * B ^ s) else 0

private def isValidPacked : ℕ → ℕ → Bool
  | 0, x => x == 0
  | d + 1, x => (x % B < 19) && isValidPacked d (x / B)

private def checkPacked : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | d + 1, s, t => ((s % B) % 19 == t % B) && checkPacked d (s / B) (t / B)

private def stepPos (D m prev : ℕ) : ℕ :=
  packScale D (inv19 (m + 1)) (packMul D prev (1 + B * ((19 - m % 19) % 19)))

private def stepNeg (D m prev : ℕ) : ℕ :=
  packScale D (inv19 (m + 1)) (packMul D prev (18 + B * ((19 - m % 19) % 19)))

private def buildSeq (step : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | rem + 1, m, cur => cur :: buildSeq step rem (m + 1) (step m cur)

private def revChooseShift (D : ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => if D == 0 then 0 else 1
  | m + 1 =>
    let prev := revChooseShift D a m
    let c := (a + 19 - m % 19) % 19
    packScale D (inv19 (m + 1)) (packMul D prev (1 + B * c))

private def binomMod19 (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    if n < k + 1 then 0
    else (binomMod19 n k * ((n - k) % 19) * inv19 (k + 1)) % 19

private def signMod19 (e : ℕ) : ℕ := if e % 2 == 0 then 1 else 18

private def buildPosArr (K D : ℕ) : Array ℕ :=
  Array.mk (buildSeq (stepPos D) (3 * K) 0 (if D == 0 then 0 else 1))

private def buildNegArr (K D : ℕ) : Array ℕ :=
  Array.mk (buildSeq (stepNeg D) (2 * K) 0 (if D == 0 then 0 else 1))

private def buildShiftArr (K D : ℕ) : Array ℕ :=
  Array.mk ((List.range (3 * K)).map fun a => revChooseShift D a (K - 1))

private def buildPArr (K D : ℕ) (posArr negArr : Array ℕ) : Array (Array ℕ) :=
  let n := 2 * K
  Array.mk ((List.range n).map fun i =>
    Array.mk ((List.range n).map fun r =>
      let lim := min i r
      let s := (List.range (lim + 1)).foldl (fun acc c =>
        if 2 * c < D then acc + (posArr[i - c]! * negArr[r - c]!) * B ^ (2 * c)
        else acc) 0
      reduceMod19 D s))

private def buildNArrFrom (K D eps : ℕ) (posArr shiftArr : Array ℕ)
    (PArr : Array (Array ℕ)) : Array (Array ℕ) :=
  let n := 2 * K
  Array.mk ((List.range n).map fun i =>
    Array.mk ((List.range n).map fun k =>
      if k < K then
        posArr[i + K - k]!
      else
        let ell := k - K
        let sgn1 := signMod19 (K + i + 1 + ell)
        let term1 := packScale D sgn1 (packShift D (i + ell + 1) (shiftArr[2 * K - 1 - i + ell]!))
        let subSum := (List.range (K + ell + 1)).foldl (fun acc r =>
          let sgn2 := signMod19 (K + r + 1 + ell + eps)
          let coeff := (sgn2 * binomMod19 (2 * K - 1 - r + ell) (K - 1)) % 19
          let shiftAmt := K + ell - r
          if shiftAmt < D then
            acc + coeff * ((PArr[i]!)[r]! * B ^ shiftAmt)
          else acc) 0
        let term2 := reduceMod19 D subSum
        reduceMod19 D (term1 + 18 * term2)))

private def diagProdLastNonzero (n D : ℕ) (U : Array (Array ℕ)) : Bool :=
  let prod := (List.range n).foldl (fun acc i => packMul D acc (U[i]!)[i]!) (if D == 0 then 0 else 1)
  ((prod / B ^ (D - 1)) % B) % 19 != 0

private def verifyLUFromN (n D : ℕ) (L U N : Array (Array ℕ)) : Bool :=
  (L.size == n) && (U.size == n) &&
  (List.range n).all (fun i =>
    (L[i]!).size == n && (U[i]!).size == n &&
    (List.range n).all (fun j =>
      isValidPacked D (L[i]!)[j]! && isValidPacked D (U[i]!)[j]! &&
      (if i == j then (L[i]!)[j]! == 1 else if i < j then (L[i]!)[j]! == 0 else true) &&
      (if j < i then (U[i]!)[j]! == 0 else true) &&
      let m := min i j
      let s := (List.range (m + 1)).foldl (fun acc r => acc + (L[i]!)[r]! * (U[r]!)[j]!) 0
      checkPacked D s (N[i]!)[j]!)) &&
  diagProdLastNonzero n D U

/-! #### Base-$B$ digit extraction and unpacking semantics -/

private lemma B_pos : 0 < B := by decide

private lemma sum_digits_lt_pow {c : ℕ → ℕ} {k : ℕ} (hc : ∀ j < k, c j < B) :
    ∑ j ∈ Finset.range k, c j * B ^ j < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := ih (fun j hj => hc j (by omega))
    have h2 : c k ≤ B - 1 := Nat.le_sub_one_of_lt (hc k (by omega))
    have h3 : c k * B ^ k ≤ (B - 1) * B ^ k := Nat.mul_le_mul_right _ h2
    have h4 : B ^ k + (B - 1) * B ^ k = B * B ^ k := by
      have : 1 + (B - 1) = B := by decide
      calc B ^ k + (B - 1) * B ^ k = (1 + (B - 1)) * B ^ k := by ring
      _ = B * B ^ k := by rw [this]
    omega

private lemma nat_digit_of_sum {M : ℕ} {c : ℕ → ℕ} (hc : ∀ j < M, c j < B) (k : ℕ) :
    ((∑ j ∈ Finset.range M, c j * B ^ j) / B ^ k) % B = if k < M then c k else 0 := by
  by_cases hk : k < M
  · rw [ite_eq_left hk]
    have hsplit1 : ∑ j ∈ Finset.range M, c j * B ^ j =
        (∑ j ∈ Finset.range (k + 1), c j * B ^ j) +
        ∑ j ∈ Finset.range (M - (k + 1)), c (k + 1 + j) * B ^ (k + 1 + j) := by
      have hM : M = (k + 1) + (M - (k + 1)) := by omega
      conv_lhs => rw [hM, Finset.sum_range_add]
    have hhi : ∑ j ∈ Finset.range (M - (k + 1)), c (k + 1 + j) * B ^ (k + 1 + j) =
        (∑ j ∈ Finset.range (M - (k + 1)), c (k + 1 + j) * B ^ j) * B * B ^ k := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [show k + 1 + j = j + 1 + k by omega, pow_add, pow_add, pow_one]
      ring
    rw [hsplit1, Finset.sum_range_succ, hhi]
    set low := ∑ j ∈ Finset.range k, c j * B ^ j
    set high := ∑ j ∈ Finset.range (M - (k + 1)), c (k + 1 + j) * B ^ j
    have hlow : low < B ^ k := sum_digits_lt_pow (fun j hj => hc j (by omega))
    have hrew : low + c k * B ^ k + high * B * B ^ k = low + (c k + high * B) * B ^ k := by ring
    rw [hrew, Nat.add_mul_div_right _ _ (pow_pos B_pos k), Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc k hk)]
  · rw [ite_eq_right hk]
    have hlt : ∑ j ∈ Finset.range M, c j * B ^ j < B ^ k :=
      lt_of_lt_of_le (sum_digits_lt_pow hc) (Nat.pow_le_pow_right B_pos (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

private noncomputable def unpackPoly (D : ℕ) (x : ℕ) : Polynomial (ZMod 19) :=
  ∑ k ∈ Finset.range D, Polynomial.C (((x / B ^ k) % B : ℕ) : ZMod 19) * Polynomial.X ^ k

private noncomputable def unpackTrunc (D : ℕ) (x : ℕ) : TruncPoly D :=
  truncHom D (unpackPoly D x)

private lemma unpackPoly_coeff (D x k : ℕ) :
    (unpackPoly D x).coeff k = if k < D then (((x / B ^ k) % B : ℕ) : ZMod 19) else 0 := by
  unfold unpackPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < D
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hk)
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hj
    rw [ite_eq_right (by omega)]

private lemma isValidPacked_spec : ∀ D x, isValidPacked D x = true →
    (∀ k < D, (x / B ^ k) % B < 19) ∧
    x = ∑ k ∈ Finset.range D, ((x / B ^ k) % B) * B ^ k := by
  intro D
  induction D with
  | zero =>
    intro x hx
    simp only [isValidPacked, beq_iff_eq] at hx
    subst hx
    exact ⟨fun k hk => by omega, by simp⟩
  | succ D ih =>
    intro x hx
    simp only [isValidPacked, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨h0, hrest⟩ := hx
    obtain ⟨hdig, hsum⟩ := ih (x / B) hrest
    refine ⟨?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using h0
      | succ k =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        exact hdig k (by omega)
    · rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, mul_one]
      have hterm : ∑ k ∈ Finset.range D, ((x / B ^ (k + 1)) % B) * B ^ (k + 1) =
          B * ∑ k ∈ Finset.range D, (((x / B) / B ^ k) % B) * B ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        ring
      rw [hterm, ← hsum]
      exact (Nat.div_add_mod x B).symm

private lemma isValidPacked_zero : ∀ D, isValidPacked D 0 = true
  | 0 => rfl
  | d + 1 => by
    simp only [isValidPacked, Nat.zero_mod, Nat.zero_div, Bool.and_eq_true]
    exact ⟨by decide, isValidPacked_zero d⟩

private lemma isValidPacked_one : ∀ {D}, 1 ≤ D → isValidPacked D 1 = true
  | 0, h => by omega
  | d + 1, _ => by
    simp only [isValidPacked, Bool.and_eq_true, decide_eq_true_eq]
    have h1 : 1 % B = 1 := by decide
    have h2 : 1 / B = 0 := by decide
    rw [h1, h2]
    exact ⟨by decide, isValidPacked_zero d⟩

private lemma unpackTrunc_zero (D : ℕ) : unpackTrunc D 0 = 0 := by
  unfold unpackTrunc
  rw [← map_zero (truncHom D), truncHom_eq_iff]
  intro k hk
  simp [unpackPoly_coeff, hk]

private lemma unpackTrunc_one (D : ℕ) : unpackTrunc D 1 = 1 := by
  unfold unpackTrunc
  rw [← map_one (truncHom D), truncHom_eq_iff]
  intro k hk
  rw [unpackPoly_coeff, ite_eq_left hk, Polynomial.coeff_one]
  cases k with
  | zero =>
    have h1 : 1 % B = 1 := by decide
    simp [h1]
  | succ k =>
    have hlt : 1 < B ^ (k + 1) := by
      have : B ≤ B ^ (k + 1) := Nat.le_self_pow (by omega) B
      have : 1 < B := by decide
      omega
    rw [Nat.div_eq_of_lt hlt]
    simp

private lemma isValidPacked_linear {D a₀ a₁ : ℕ} (hD : 2 ≤ D) (ha₀ : a₀ < 19) (ha₁ : a₁ < 19) :
    isValidPacked D (a₀ + B * a₁) = true ∧
    unpackTrunc D (a₀ + B * a₁) =
      truncHom D (Polynomial.C (a₀ : ZMod 19) + Polynomial.C (a₁ : ZMod 19) * Polynomial.X) := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 2 := ⟨D - 2, by omega⟩
  have ha₀B : a₀ < B := lt_trans ha₀ (by decide : 19 < B)
  have ha₁B : a₁ < B := lt_trans ha₁ (by decide : 19 < B)
  have hm0 : (a₀ + B * a₁) % B = a₀ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₀B]
  have hd0 : (a₀ + B * a₁) / B = a₁ := by
    rw [Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt ha₀B, zero_add]
  have hm1 : a₁ % B = a₁ := Nat.mod_eq_of_lt ha₁B
  have hd1 : a₁ / B = 0 := Nat.div_eq_of_lt ha₁B
  refine ⟨?_, ?_⟩
  · simp only [isValidPacked, Bool.and_eq_true, decide_eq_true_eq]
    rw [hm0, hd0, hm1, hd1]
    exact ⟨ha₀, ha₁, isValidPacked_zero d⟩
  · unfold unpackTrunc
    rw [truncHom_eq_iff]
    intro k hk
    rw [unpackPoly_coeff, ite_eq_left hk]
    rcases k with _ | _ | k
    · simp [hm0]
    · simp [pow_one, hd0, hm1]
    · have hdiv : (a₀ + B * a₁) / B ^ (k + 2) = 0 := by
        rw [show k + 2 = 1 + 1 + k by omega, pow_add, pow_add, pow_one,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hd0, hd1, Nat.zero_div]
      rw [hdiv]
      simp

private lemma reduceMod19_spec : ∀ D x,
    isValidPacked D (reduceMod19 D x) = true ∧
    ∀ k < D, ((reduceMod19 D x) / B ^ k) % B = ((x / B ^ k) % B) % 19 := by
  intro D
  induction D with
  | zero =>
    intro x
    exact ⟨rfl, fun k hk => by omega⟩
  | succ D ih =>
    intro x
    obtain ⟨hv, hdig⟩ := ih (x / B)
    set r := (x % B) % 19
    have hrB : r < B := lt_trans (Nat.mod_lt _ (by decide)) (by decide : 19 < B)
    have hmod : (r + B * reduceMod19 D (x / B)) % B = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrB]
    have hdiv : (r + B * reduceMod19 D (x / B)) / B = reduceMod19 D (x / B) := by
      rw [Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hrB, zero_add]
    refine ⟨?_, ?_⟩
    · change ((r + B * reduceMod19 D (x / B)) % B < 19) &&
          isValidPacked D ((r + B * reduceMod19 D (x / B)) / B) = true
      rw [hmod, hdiv, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.mod_lt _ (by decide), hv⟩
    · intro k hk
      cases k with
      | zero =>
        simp only [reduceMod19, pow_zero, Nat.div_one]
        exact hmod
      | succ k =>
        simp only [reduceMod19]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv, ← Nat.div_div_eq_div_mul]
        exact hdig k (by omega)

private lemma checkPacked_spec : ∀ D s t, checkPacked D s t = true → isValidPacked D t = true →
    ∀ k < D, ((s / B ^ k) % B) % 19 = (t / B ^ k) % B := by
  intro D
  induction D with
  | zero => intro _ _ _ _ k hk; omega
  | succ D ih =>
    intro s t hck hvt k hk
    simp only [checkPacked, Bool.and_eq_true, beq_iff_eq] at hck
    simp only [isValidPacked, Bool.and_eq_true, decide_eq_true_eq] at hvt
    cases k with
    | zero => simpa using hck.1
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      exact ih (s / B) (t / B) hck.2 hvt.2 k (by omega)

private lemma mul_packed_expand {D a b : ℕ} (ha : isValidPacked D a = true)
    (hb : isValidPacked D b = true) :
    a * b = ∑ m ∈ Finset.range (2 * D),
      (∑ x ∈ Finset.antidiagonal m,
        (if x.1 < D then (a / B ^ x.1) % B else 0) *
        (if x.2 < D then (b / B ^ x.2) % B else 0)) * B ^ m := by
  have haS := (isValidPacked_spec D a ha).2
  have hbS := (isValidPacked_spec D b hb).2
  conv_lhs => rw [haS, hbS]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hfib :
      (∑ x ∈ Finset.range D ×ˢ Finset.range D,
        ((a / B ^ x.1) % B * B ^ x.1) * ((b / B ^ x.2) % B * B ^ x.2)) =
      ∑ m ∈ Finset.range (2 * D),
        ∑ x ∈ (Finset.range D ×ˢ Finset.range D).filter (fun x => x.1 + x.2 = m),
          ((a / B ^ x.1) % B * B ^ x.1) * ((b / B ^ x.2) % B * B ^ x.2) := by
    symm
    apply Finset.sum_fiberwise_of_maps_to
    intro x hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    exact Finset.mem_range.mpr (by omega)
  rw [hfib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_mul]
  have hfilt_eq :
      (Finset.range D ×ˢ Finset.range D).filter (fun x => x.1 + x.2 = m) =
      (Finset.antidiagonal m).filter (fun x => x.1 < D ∧ x.2 < D) := by
    ext ⟨i, j⟩
    simp [Finset.mem_antidiagonal]
    tauto
  rw [hfilt_eq]
  have hsub :
      (∑ x ∈ Finset.antidiagonal m,
        (if x.1 < D then (a / B ^ x.1) % B else 0) *
        (if x.2 < D then (b / B ^ x.2) % B else 0) * B ^ m) =
      ∑ x ∈ (Finset.antidiagonal m).filter (fun x => x.1 < D ∧ x.2 < D),
        (if x.1 < D then (a / B ^ x.1) % B else 0) *
        (if x.2 < D then (b / B ^ x.2) % B else 0) * B ^ m := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnot
    simp only [Finset.mem_filter, hx, true_and, not_and_or, not_lt] at hnot
    rcases hnot with h1 | h2
    · rw [ite_eq_right (not_lt.mpr h1)]; simp
    · rw [ite_eq_right (not_lt.mpr h2)]; simp
  rw [hsub]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
  rw [ite_eq_left hx.2.1, ite_eq_left hx.2.2, ← hx.1, pow_add]
  ring

private lemma conv_digit_bound {D a b : ℕ} (ha : isValidPacked D a = true)
    (hb : isValidPacked D b = true) (m : ℕ) :
    (∑ x ∈ Finset.antidiagonal m,
      (if x.1 < D then (a / B ^ x.1) % B else 0) *
      (if x.2 < D then (b / B ^ x.2) % B else 0)) ≤ D * 324 := by
  have haD := (isValidPacked_spec D a ha).1
  have hbD := (isValidPacked_spec D b hb).1
  have hsub :
      (∑ x ∈ Finset.antidiagonal m,
        (if x.1 < D then (a / B ^ x.1) % B else 0) *
        (if x.2 < D then (b / B ^ x.2) % B else 0)) ≤
      ∑ _i ∈ Finset.range D, 324 := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit :
        (∑ i ∈ Finset.range (m + 1),
          (if i < D then (a / B ^ i) % B else 0) *
          (if m - i < D then (b / B ^ (m - i)) % B else 0)) =
        ∑ i ∈ (Finset.range (m + 1)).filter (fun i => i < D),
          (if i < D then (a / B ^ i) % B else 0) *
          (if m - i < D then (b / B ^ (m - i)) % B else 0) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      simp only [Finset.mem_filter, hi, true_and, not_lt] at hnot
      rw [ite_eq_right (not_lt.mpr hnot), zero_mul]
    rw [hsplit]
    calc
      (∑ i ∈ (Finset.range (m + 1)).filter (fun i => i < D),
          (if i < D then (a / B ^ i) % B else 0) *
          (if m - i < D then (b / B ^ (m - i)) % B else 0))
      _ ≤ ∑ _i ∈ (Finset.range (m + 1)).filter (fun i => i < D), 324 := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_filter] at hi
            rw [ite_eq_left hi.2]
            have h1 : (a / B ^ i) % B ≤ 18 := Nat.le_of_lt_succ (haD i hi.2)
            have h2 : (if m - i < D then (b / B ^ (m - i)) % B else 0) ≤ 18 := by
              split_ifs with hlt
              · exact Nat.le_of_lt_succ (hbD _ hlt)
              · omega
            exact Nat.mul_le_mul h1 h2
      _ ≤ ∑ _i ∈ Finset.range D, 324 := by
            apply Finset.sum_le_sum_of_subset
            intro i hi
            simp only [Finset.mem_filter] at hi
            exact Finset.mem_range.mpr hi.2
  simpa using hsub

private lemma unpackTrunc_packMul {D a b : ℕ} (hD : D ≤ 19)
    (ha : isValidPacked D a = true) (hb : isValidPacked D b = true) :
    isValidPacked D (packMul D a b) = true ∧
    unpackTrunc D (packMul D a b) = unpackTrunc D a * unpackTrunc D b := by
  refine ⟨(reduceMod19_spec D (a * b)).1, ?_⟩
  unfold unpackTrunc
  rw [← map_mul, truncHom_eq_iff]
  intro k hk
  rw [unpackPoly_coeff, ite_eq_left hk, packMul, (reduceMod19_spec D (a * b)).2 k hk,
    mul_packed_expand ha hb]
  rw [nat_digit_of_sum (fun m _ => lt_of_le_of_lt (conv_digit_bound ha hb m) (by unfold B; omega)) k,
    ite_eq_left (by omega)]
  rw [ZMod.natCast_mod, Polynomial.coeff_mul, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [unpackPoly_coeff, unpackPoly_coeff, Nat.cast_mul]
  split_ifs <;> simp

private lemma unpackTrunc_packScale {D c a : ℕ} (ha : isValidPacked D a = true) :
    isValidPacked D (packScale D c a) = true ∧
    unpackTrunc D (packScale D c a) =
      truncHom D (Polynomial.C ((c : ℕ) : ZMod 19)) * unpackTrunc D a := by
  refine ⟨(reduceMod19_spec D ((c % 19) * a)).1, ?_⟩
  unfold unpackTrunc
  rw [← map_mul, truncHom_eq_iff]
  intro k hk
  rw [unpackPoly_coeff, ite_eq_left hk, packScale, (reduceMod19_spec D _).2 k hk]
  have haS := (isValidPacked_spec D a ha).2
  have haD := (isValidPacked_spec D a ha).1
  have hexp : (c % 19) * a = ∑ j ∈ Finset.range D, ((c % 19) * ((a / B ^ j) % B)) * B ^ j := by
    conv_lhs => rw [haS]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexp, nat_digit_of_sum _ k, ite_eq_left hk]
  · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Polynomial.coeff_C_mul,
      unpackPoly_coeff, ite_eq_left hk]
  · intro j hj
    have h1 : c % 19 ≤ 18 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h2 : (a / B ^ j) % B ≤ 18 := Nat.le_of_lt_succ (haD j hj)
    have h3 : (c % 19) * ((a / B ^ j) % B) ≤ 18 * 18 := Nat.mul_le_mul h1 h2
    have hB : 18 * 18 < B := by decide
    omega

private lemma unpackTrunc_packShift {D s a : ℕ} (ha : isValidPacked D a = true) :
    isValidPacked D (packShift D s a) = true ∧
    unpackTrunc D (packShift D s a) =
      truncHom D (Polynomial.X ^ s) * unpackTrunc D a := by
  unfold packShift
  split_ifs with hs
  · refine ⟨(reduceMod19_spec D (a * B ^ s)).1, ?_⟩
    unfold unpackTrunc
    rw [← map_mul, truncHom_eq_iff]
    intro k hk
    rw [unpackPoly_coeff, ite_eq_left hk, (reduceMod19_spec D _).2 k hk]
    have haS := (isValidPacked_spec D a ha).2
    have haD := (isValidPacked_spec D a ha).1
    have hexp : a * B ^ s =
        ∑ m ∈ Finset.range (D + s), (if s ≤ m then (a / B ^ (m - s)) % B else 0) * B ^ m := by
      conv_lhs => rw [haS]
      rw [Finset.sum_mul]
      rw [show D + s = s + D by omega, Finset.sum_range_add]
      have hlo : ∑ j ∈ Finset.range s, (if s ≤ j then (a / B ^ (j - s)) % B else 0) * B ^ j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega), zero_mul]
      rw [hlo, zero_add]
      apply Finset.sum_congr rfl
      intro j _
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, pow_add]
      ring
    rw [hexp, nat_digit_of_sum _ k, ite_eq_left (by omega), Polynomial.coeff_X_pow_mul']
    · split_ifs with hsk
      · rw [ZMod.natCast_mod, unpackPoly_coeff, ite_eq_left (by omega)]
      · simp
    · intro m hm
      split_ifs with hsm
      · exact lt_trans (haD (m - s) (by omega)) (by decide : 19 < B)
      · exact B_pos
  · refine ⟨isValidPacked_zero D, ?_⟩
    rw [unpackTrunc_zero]
    unfold unpackTrunc
    rw [← map_zero (truncHom D), ← map_mul, truncHom_eq_iff]
    intro k hk
    rw [Polynomial.coeff_zero, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]

/-! #### Builders match reversed entries of `reducedModMatrix` -/

private lemma array_mk_getElem! {α : Type*} [Inhabited α] (l : List α) {i : ℕ} (hi : i < l.length) :
    (Array.mk l)[i]! = l[i] := by
  have h : i < (Array.mk l).size := hi
  rw [getElem!_pos (Array.mk l) i h]
  rfl

private lemma array_mk_getElem!_eq_list {α : Type*} [Inhabited α] (l : List α) (i : ℕ) :
    (Array.mk l)[i]! = l[i]! := by
  by_cases h : i < l.length
  · rw [array_mk_getElem! l h, getElem!_pos l i h]
  · have h' : ¬ (i < (Array.mk l).size) := h
    rw [getElem!_neg (Array.mk l) i h', getElem!_neg l i h]

private lemma array_mk_map_range_getElem! {α : Type*} [Inhabited α] (n : ℕ) (f : ℕ → α)
    {i : ℕ} (hi : i < n) : (Array.mk ((List.range n).map f))[i]! = f i := by
  rw [array_mk_getElem! _ (by simp [hi]), List.getElem_map, List.getElem_range]

private lemma array_mk_map_range2_getElem! {α : Type*} [Inhabited α] (n : ℕ) (g : ℕ → ℕ → α)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((Array.mk ((List.range n).map fun i => Array.mk ((List.range n).map fun j => g i j)))[i]!)[j]! =
      g i j := by
  rw [array_mk_map_range_getElem! n _ hi, array_mk_map_range_getElem! n _ hj]

private lemma foldl_range_add (f : ℕ → ℕ) (n init : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) init =
      init + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, add_assoc]

private lemma foldl_range_add_ite (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) (n init : ℕ) :
    (List.range n).foldl (fun acc i => if P i then acc + f i else acc) init =
      init + ∑ i ∈ Finset.range n, if P i then f i else 0 := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]
    split_ifs <;> omega

private lemma buildSeq_length (step : ℕ → ℕ → ℕ) :
    ∀ rem m cur, (buildSeq step rem m cur).length = rem
  | 0, _, _ => rfl
  | rem + 1, m, cur => by simp [buildSeq, buildSeq_length step rem]

private lemma buildSeq_getElem! (step : ℕ → ℕ → ℕ) (spec : ℕ → ℕ)
    (hstep : ∀ m, spec (m + 1) = step m (spec m)) :
    ∀ rem m i, i < rem → (buildSeq step rem m (spec m))[i]! = spec (m + i)
  | 0, _, _, hi => by omega
  | rem + 1, m, 0, _ => by simp [buildSeq]
  | rem + 1, m, i + 1, hi => by
    simp only [buildSeq, List.getElem!_cons_succ]
    rw [← hstep m, buildSeq_getElem! step spec hstep rem (m + 1) i (by omega)]
    congr 1; omega

private def revPosRec (D : ℕ) : ℕ → ℕ
  | 0 => if D == 0 then 0 else 1
  | m + 1 => stepPos D m (revPosRec D m)

private def revNegRec (D : ℕ) : ℕ → ℕ
  | 0 => if D == 0 then 0 else 1
  | m + 1 => stepNeg D m (revNegRec D m)

private lemma neg_nat_zmod19 (m : ℕ) :
    ((((19 - m % 19) % 19 : ℕ) : ZMod 19)) = -(m : ZMod 19) := by
  have h1 : m % 19 < 19 := Nat.mod_lt m (by decide)
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

private lemma sub_nat_zmod19 (a m : ℕ) :
    ((((a + 19 - m % 19) % 19 : ℕ) : ZMod 19)) = (a : ZMod 19) - (m : ZMod 19) := by
  have h1 : m % 19 < 19 := Nat.mod_lt m (by decide)
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod]

private lemma revPosRec_spec {D : ℕ} (hD2 : 2 ≤ D) (hD19 : D ≤ 19) :
    ∀ m ≤ 18, isValidPacked D (revPosRec D m) = true ∧
      unpackTrunc D (revPosRec D m) =
        truncHom D (revPoly m (polyChoose Polynomial.X (m : ℤ))) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [revPosRec, show (D == 0) = false by rw [beq_eq_false_iff_ne]; omega,
      Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, polyChoose_zero]
    refine ⟨isValidPacked_one (by omega), ?_⟩
    rw [unpackTrunc_one D]
    have hrev0 : revPoly 0 (1 : Polynomial (ZMod 19)) = 1 := by
      ext k; simp [revPoly_coeff, Polynomial.coeff_one]
    rw [hrev0, map_one]
  | succ m ih =>
    intro hm
    obtain ⟨hv, hu⟩ := ih (by omega)
    have hlin := isValidPacked_linear hD2 (a₀ := 1) (a₁ := (19 - m % 19) % 19) (by decide)
      (Nat.mod_lt _ (by decide))
    have hmul := unpackTrunc_packMul hD19 hv hlin.1
    have hsc := unpackTrunc_packScale (c := inv19 (m + 1)) hmul.1
    refine ⟨hsc.1, ?_⟩
    simp only [revPosRec, stepPos]
    rw [hsc.2, hmul.2, hu, hlin.2, ← map_mul, ← map_mul]
    congr 1
    have hrev : ∀ n : ℕ, revPoly n (polyChoose Polynomial.X (n : ℤ)) =
        Polynomial.C ((n.factorial : ZMod 19)⁻¹) *
          ∏ r ∈ Finset.range n, (1 + Polynomial.C (-(r : ZMod 19)) * Polynomial.X) := by
      intro n
      simpa using revPoly_polyChoose_linear 1 0 n
    rw [hrev m, hrev (m + 1), Finset.prod_range_succ, inv19_spec (m + 1) (by omega), neg_nat_zmod19]
    simp only [Nat.factorial_succ, Nat.cast_mul, mul_inv, Polynomial.C_mul, map_one, Nat.cast_one]
    ring

private lemma revNegRec_spec {D : ℕ} (hD2 : 2 ≤ D) (hD19 : D ≤ 19) :
    ∀ m ≤ 18, isValidPacked D (revNegRec D m) = true ∧
      unpackTrunc D (revNegRec D m) =
        truncHom D (revPoly m (polyChoose (-Polynomial.X) (m : ℤ))) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [revNegRec, show (D == 0) = false by rw [beq_eq_false_iff_ne]; omega,
      Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, polyChoose_zero]
    refine ⟨isValidPacked_one (by omega), ?_⟩
    rw [unpackTrunc_one D]
    have hrev0 : revPoly 0 (1 : Polynomial (ZMod 19)) = 1 := by
      ext k; simp [revPoly_coeff, Polynomial.coeff_one]
    rw [hrev0, map_one]
  | succ m ih =>
    intro hm
    obtain ⟨hv, hu⟩ := ih (by omega)
    have hlin := isValidPacked_linear hD2 (a₀ := 18) (a₁ := (19 - m % 19) % 19) (by decide)
      (Nat.mod_lt _ (by decide))
    have hmul := unpackTrunc_packMul hD19 hv hlin.1
    have hsc := unpackTrunc_packScale (c := inv19 (m + 1)) hmul.1
    refine ⟨hsc.1, ?_⟩
    simp only [revNegRec, stepNeg]
    rw [hsc.2, hmul.2, hu, hlin.2, ← map_mul, ← map_mul]
    congr 1
    have hrev : ∀ n : ℕ, revPoly n (polyChoose (-Polynomial.X) (n : ℤ)) =
        Polynomial.C ((n.factorial : ZMod 19)⁻¹) *
          ∏ r ∈ Finset.range n, (Polynomial.C (-1) + Polynomial.C (-(r : ZMod 19)) * Polynomial.X) := by
      intro n
      simpa using revPoly_polyChoose_linear (-1) 0 n
    rw [hrev m, hrev (m + 1), Finset.prod_range_succ, inv19_spec (m + 1) (by omega), neg_nat_zmod19]
    have h18 : ((18 : ℕ) : ZMod 19) = -1 := by decide
    rw [h18]
    simp only [Nat.factorial_succ, Nat.cast_mul, mul_inv, Polynomial.C_mul]
    ring

private lemma revChooseShift_spec {D : ℕ} (hD2 : 2 ≤ D) (hD19 : D ≤ 19) (a : ℕ) :
    ∀ m ≤ 18, isValidPacked D (revChooseShift D a m) = true ∧
      unpackTrunc D (revChooseShift D a m) =
        truncHom D (revPoly m (polyChoose (Polynomial.X + Polynomial.C (a : ZMod 19)) (m : ℤ))) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [revChooseShift, show (D == 0) = false by rw [beq_eq_false_iff_ne]; omega,
      Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, polyChoose_zero]
    refine ⟨isValidPacked_one (by omega), ?_⟩
    rw [unpackTrunc_one D]
    have hrev0 : revPoly 0 (1 : Polynomial (ZMod 19)) = 1 := by
      ext k; simp [revPoly_coeff, Polynomial.coeff_one]
    rw [hrev0, map_one]
  | succ m ih =>
    intro hm
    obtain ⟨hv, hu⟩ := ih (by omega)
    have hlin := isValidPacked_linear hD2 (a₀ := 1) (a₁ := (a + 19 - m % 19) % 19) (by decide)
      (Nat.mod_lt _ (by decide))
    have hmul := unpackTrunc_packMul hD19 hv hlin.1
    have hsc := unpackTrunc_packScale (c := inv19 (m + 1)) hmul.1
    refine ⟨hsc.1, ?_⟩
    simp only [revChooseShift]
    rw [hsc.2, hmul.2, hu, hlin.2, ← map_mul, ← map_mul]
    congr 1
    have hrev : ∀ n : ℕ, revPoly n (polyChoose (Polynomial.X + Polynomial.C (a : ZMod 19)) (n : ℤ)) =
        Polynomial.C ((n.factorial : ZMod 19)⁻¹) *
          ∏ r ∈ Finset.range n, (1 + Polynomial.C ((a : ZMod 19) - (r : ZMod 19)) * Polynomial.X) := by
      intro n
      simpa using revPoly_polyChoose_linear 1 (a : ZMod 19) n
    rw [hrev m, hrev (m + 1), Finset.prod_range_succ, inv19_spec (m + 1) (by omega), sub_nat_zmod19]
    simp only [Nat.factorial_succ, Nat.cast_mul, mul_inv, Polynomial.C_mul, map_one, Nat.cast_one]
    ring

private lemma binomMod19_spec (n : ℕ) :
    ∀ k ≤ 18, ((binomMod19 n k : ℕ) : ZMod 19) = ((Nat.choose n k : ℕ) : ZMod 19) := by
  intro k
  induction k with
  | zero => intro _; simp [binomMod19]
  | succ k ih =>
    intro hk
    unfold binomMod19
    split_ifs with hlt
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · have hih := ih (by omega)
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hih, ZMod.natCast_mod,
        inv19_spec (k + 1) (by omega)]
      have hch : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := by
        simpa [mul_comm] using Nat.choose_succ_right_eq n k
      have hchZ : ((Nat.choose n (k + 1) : ℕ) : ZMod 19) * ((k + 1 : ℕ) : ZMod 19) =
          ((Nat.choose n k : ℕ) : ZMod 19) * ((n - k : ℕ) : ZMod 19) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, hch]
      have hne : ((k + 1 : ℕ) : ZMod 19) ≠ 0 := by
        have h : ∀ m : Fin 18, ((m.val + 1 : ℕ) : ZMod 19) ≠ 0 := by decide
        exact h ⟨k, by omega⟩
      exact ((eq_mul_inv_iff_mul_eq₀ hne).mpr hchZ).symm

private lemma signMod19_spec (e : ℕ) :
    ((signMod19 e : ℕ) : ZMod 19) = (-1 : ZMod 19) ^ (e : ℤ) := by
  unfold signMod19
  have h18 : ((18 : ℕ) : ZMod 19) = -1 := by decide
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (m + m) % 2 = 0 := by omega
    simp only [hmod, beq_self_eq_true, ↓reduceIte, Nat.cast_one]
    have he : ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) := by push_cast; ring
    rw [he, zpow_mul]
    have hsq : (-1 : ZMod 19) ^ (2 : ℤ) = 1 := by decide
    rw [hsq, one_zpow]
  · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [beq_eq_false_iff_ne.mpr hmod, Bool.false_eq_true, ↓reduceIte, h18]
    have he : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
    rw [he, zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul]
    have hsq : (-1 : ZMod 19) ^ (2 : ℤ) = 1 := by decide
    rw [hsq, one_zpow, one_mul]

private lemma zpow_neg_one_parity {a b : ℤ} (h : (a - b) % 2 = 0) :
    (-1 : ZMod 19) ^ a = (-1 : ZMod 19) ^ b := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a = b + 2 * m := ⟨(a - b) / 2, by omega⟩
  rw [hm, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul]
  have hsq : (-1 : ZMod 19) ^ (2 : ℤ) = 1 := by decide
  rw [hsq, one_zpow, mul_one]

private lemma buildPosArr_get {K D m : ℕ} (hK : K ≤ 6) (hD2 : 2 ≤ D) (hD19 : D ≤ 19)
    (hm : m < 3 * K) :
    isValidPacked D ((buildPosArr K D)[m]!) = true ∧
    unpackTrunc D ((buildPosArr K D)[m]!) =
      truncHom D (revPoly m (polyChoose Polynomial.X (m : ℤ))) := by
  unfold buildPosArr
  rw [array_mk_getElem!_eq_list]
  have hget := buildSeq_getElem! (stepPos D) (revPosRec D) (fun _ => rfl) (3 * K) 0 m hm
  simp only [revPosRec, zero_add] at hget
  rw [hget]
  exact revPosRec_spec hD2 hD19 m (by omega)

private lemma buildNegArr_get {K D m : ℕ} (hK : K ≤ 6) (hD2 : 2 ≤ D) (hD19 : D ≤ 19)
    (hm : m < 2 * K) :
    isValidPacked D ((buildNegArr K D)[m]!) = true ∧
    unpackTrunc D ((buildNegArr K D)[m]!) =
      truncHom D (revPoly m (polyChoose (-Polynomial.X) (m : ℤ))) := by
  unfold buildNegArr
  rw [array_mk_getElem!_eq_list]
  have hget := buildSeq_getElem! (stepNeg D) (revNegRec D) (fun _ => rfl) (2 * K) 0 m hm
  simp only [revNegRec, zero_add] at hget
  rw [hget]
  exact revNegRec_spec hD2 hD19 m (by omega)

private lemma buildShiftArr_get {K D a : ℕ} (hK : K ≤ 6) (hD2 : 2 ≤ D) (hD19 : D ≤ 19)
    (ha : a < 3 * K) :
    isValidPacked D ((buildShiftArr K D)[a]!) = true ∧
    unpackTrunc D ((buildShiftArr K D)[a]!) =
      truncHom D (revPoly (K - 1) (polyChoose (Polynomial.X + Polynomial.C (a : ZMod 19)) ((K - 1 : ℕ) : ℤ))) := by
  unfold buildShiftArr
  have hlen : a < ((List.range (3 * K)).map fun a => revChooseShift D a (K - 1)).length := by
    simp [ha]
  rw [array_mk_getElem! _ hlen]
  simp only [List.getElem_map, List.getElem_range]
  exact revChooseShift_spec hD2 hD19 a (K - 1) (by omega)

private lemma buildPArr_get {K D i r : ℕ} (hK : K ≤ 6) (hD2 : 2 ≤ D) (hD19 : D ≤ 19)
    (hi : i < 2 * K) (hr : r < 2 * K) :
    let PArr := buildPArr K D (buildPosArr K D) (buildNegArr K D)
    isValidPacked D ((PArr[i]!)[r]!) = true ∧
    unpackTrunc D ((PArr[i]!)[r]!) =
      truncHom D (∑ c ∈ Finset.range (min i r + 1),
        Polynomial.X ^ (2 * c) *
          (revPoly (i - c) (polyChoose Polynomial.X ((i - c : ℕ) : ℤ)) *
           revPoly (r - c) (polyChoose (-Polynomial.X) ((r - c : ℕ) : ℤ)))) := by
  dsimp only [buildPArr]
  rw [array_mk_map_range2_getElem! (2 * K) _ hi hr]
  refine ⟨(reduceMod19_spec D _).1, ?_⟩
  rw [foldl_range_add_ite (fun c => 2 * c < D)
    (fun c => (buildPosArr K D)[i - c]! * (buildNegArr K D)[r - c]! * B ^ (2 * c)), zero_add]
  unfold unpackTrunc
  rw [truncHom_eq_iff]
  intro k hk
  rw [unpackPoly_coeff, ite_eq_left hk, (reduceMod19_spec D _).2 k hk]
  set posArr := buildPosArr K D
  set negArr := buildNegArr K D
  have hpos : ∀ c ≤ min i r, isValidPacked D (posArr[i - c]!) = true ∧
      unpackTrunc D (posArr[i - c]!) =
        truncHom D (revPoly (i - c) (polyChoose Polynomial.X ((i - c : ℕ) : ℤ))) :=
    fun c hc => buildPosArr_get hK hD2 hD19 (by omega)
  have hneg : ∀ c ≤ min i r, isValidPacked D (negArr[r - c]!) = true ∧
      unpackTrunc D (negArr[r - c]!) =
        truncHom D (revPoly (r - c) (polyChoose (-Polynomial.X) ((r - c : ℕ) : ℤ))) :=
    fun c hc => buildNegArr_get hK hD2 hD19 (by omega)
  let convTerm (c m : ℕ) : ℕ :=
    if 2 * c < D ∧ 2 * c ≤ m then
      ∑ x ∈ Finset.antidiagonal (m - 2 * c),
        (if x.1 < D then ((posArr[i - c]!) / B ^ x.1) % B else 0) *
        (if x.2 < D then ((negArr[r - c]!) / B ^ x.2) % B else 0)
    else 0
  have hexp :
      (∑ c ∈ Finset.range (min i r + 1),
        if 2 * c < D then (posArr[i - c]! * negArr[r - c]!) * B ^ (2 * c) else 0) =
      ∑ m ∈ Finset.range (3 * D),
        (∑ c ∈ Finset.range (min i r + 1), convTerm c m) * B ^ m := by
    have hswap :
        (∑ m ∈ Finset.range (3 * D),
          (∑ c ∈ Finset.range (min i r + 1), convTerm c m) * B ^ m) =
        ∑ c ∈ Finset.range (min i r + 1),
          ∑ m ∈ Finset.range (3 * D), convTerm c m * B ^ m := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [hswap]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_range] at hc
    split_ifs with h2c
    · rw [mul_packed_expand (hpos c (by omega)).1 (hneg c (by omega)).1, Finset.sum_mul]
      have hsplit : ∑ m ∈ Finset.range (3 * D), convTerm c m * B ^ m =
          (∑ m ∈ Finset.range (2 * c), convTerm c m * B ^ m) +
          (∑ m ∈ Finset.range (2 * D), convTerm c (2 * c + m) * B ^ (2 * c + m)) +
          (∑ m ∈ Finset.range (3 * D - (2 * c + 2 * D)),
            convTerm c (2 * c + 2 * D + m) * B ^ (2 * c + 2 * D + m)) := by
        have h1 : 3 * D = (2 * c + 2 * D) + (3 * D - (2 * c + 2 * D)) := by omega
        conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_add]
      rw [hsplit]
      have hlo : ∑ m ∈ Finset.range (2 * c), convTerm c m * B ^ m = 0 := by
        apply Finset.sum_eq_zero; intro m hm; rw [Finset.mem_range] at hm
        simp [convTerm, show ¬ (2 * c ≤ m) by omega]
      have hhi : ∑ m ∈ Finset.range (3 * D - (2 * c + 2 * D)),
          convTerm c (2 * c + 2 * D + m) * B ^ (2 * c + 2 * D + m) = 0 := by
        apply Finset.sum_eq_zero; intro m _
        have hzero : convTerm c (2 * c + 2 * D + m) = 0 := by
          simp only [convTerm, h2c, show 2 * c ≤ 2 * c + 2 * D + m by omega, and_self, ↓reduceIte]
          apply Finset.sum_eq_zero; intro x hx; rw [Finset.mem_antidiagonal] at hx
          by_cases hx1 : x.1 < D
          · rw [ite_eq_left hx1, ite_eq_right (by omega), mul_zero]
          · rw [ite_eq_right hx1, zero_mul]
        rw [hzero, zero_mul]
      rw [hlo, hhi, zero_add, add_zero]
      apply Finset.sum_congr rfl
      intro m _
      simp only [convTerm, h2c, show 2 * c ≤ 2 * c + m by omega, and_self, ↓reduceIte,
        Nat.add_sub_cancel_left, pow_add]
      ring
    · symm
      apply Finset.sum_eq_zero
      intro m _
      simp [convTerm, h2c]
  have hbound : ∀ m < 3 * D, ∑ c ∈ Finset.range (min i r + 1), convTerm c m < B := by
    intro m _
    have hle : ∑ c ∈ Finset.range (min i r + 1), convTerm c m ≤
        ∑ _c ∈ Finset.range (min i r + 1), (D * 324) := by
      apply Finset.sum_le_sum
      intro c hc
      rw [Finset.mem_range] at hc
      unfold convTerm
      split_ifs
      · exact conv_digit_bound (hpos c (by omega)).1 (hneg c (by omega)).1 _
      · omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    have : min i r + 1 ≤ 12 := by omega
    unfold B
    nlinarith
  rw [hexp, nat_digit_of_sum hbound k, ite_eq_left (by omega), ZMod.natCast_mod,
    Nat.cast_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_range] at hc
  rw [Polynomial.coeff_X_pow_mul']
  unfold convTerm
  by_cases hck : 2 * c ≤ k
  · have h2c : 2 * c < D := by omega
    rw [ite_eq_left ⟨h2c, hck⟩, ite_eq_left hck]
    have hmul : truncHom D (unpackPoly D (posArr[i - c]!) * unpackPoly D (negArr[r - c]!)) =
        truncHom D (revPoly (i - c) (polyChoose Polynomial.X ((i - c : ℕ) : ℤ)) *
          revPoly (r - c) (polyChoose (-Polynomial.X) ((r - c : ℕ) : ℤ))) := by
      rw [map_mul, map_mul]
      exact congrArg₂ (· * ·) (hpos c (by omega)).2 (hneg c (by omega)).2
    rw [← (truncHom_eq_iff D _ _).mp hmul (k - 2 * c) (by omega), Polynomial.coeff_mul,
      Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [unpackPoly_coeff, unpackPoly_coeff, Nat.cast_mul]
    split_ifs <;> simp
  · rw [ite_eq_right (by omega), ite_eq_right hck, Nat.cast_zero]

private lemma buildNArrFrom_get {K D : ℕ} (hK1 : 1 ≤ K) (hK6 : K ≤ 6)
    (hD2 : 2 ≤ D) (hD19 : D ≤ 19) (eps : Fin 2) (i k : Fin (2 * K)) :
    let posArr := buildPosArr K D
    let negArr := buildNegArr K D
    let shiftArr := buildShiftArr K D
    let PArr := buildPArr K D posArr negArr
    let N := buildNArrFrom K D eps.val posArr shiftArr PArr
    isValidPacked D ((N[i.val]!)[k.val]!) = true ∧
    unpackTrunc D ((N[i.val]!)[k.val]!) = truncHom D (revReducedModMatrix K eps i k) := by
  dsimp only [buildNArrFrom]
  rw [array_mk_map_range2_getElem! (2 * K) _ i.isLt k.isLt]
  have hX : ∀ m > 1, (Polynomial.X : Polynomial (ZMod 19)).coeff m = 0 := by
    intro m hm; simp [Polynomial.coeff_X, show 1 ≠ m by omega]
  have hnegX : ∀ m > 1, (-Polynomial.X : Polynomial (ZMod 19)).coeff m = 0 := by
    intro m hm; simp [Polynomial.coeff_X, show 1 ≠ m by omega]
  have hXadd : ∀ c : ZMod 19, ∀ m > 1,
      (Polynomial.X + Polynomial.C c : Polynomial (ZMod 19)).coeff m = 0 := by
    intro c m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  split_ifs with hlt
  · have hp := buildPosArr_get (K := K) (D := D) (m := i.val + K - k.val) hK6 hD2 hD19 (by omega)
    refine ⟨hp.1, ?_⟩
    rw [hp.2]
    congr 1
    simp only [revReducedModMatrix, Matrix.of_apply, reducedModMatrix, Matrix.sub_apply,
      Matrix.mul_apply, M11Mod, M21Mod, hlt, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_zero,
      rwWeight, cwWeight]
    have hd : i.val + 1 + (K - 1 - k.val) = i.val + K - k.val := by omega
    have hz : ((i.val + K - k.val : ℕ) : ℤ) = (i.val : ℤ) - (k.val : ℤ) + (K : ℤ) := by omega
    rw [hd, hz]
  · refine ⟨(reduceMod19_spec D _).1, ?_⟩
    set ell := k.val - K
    set posArr := buildPosArr K D
    set negArr := buildNegArr K D
    set shiftArr := buildShiftArr K D
    set PArr := buildPArr K D posArr negArr
    set sgn1 := signMod19 (K + i.val + 1 + ell)
    set term1 := packScale D sgn1 (packShift D (i.val + ell + 1) (shiftArr[2 * K - 1 - i.val + ell]!))
    set subSum := (List.range (K + ell + 1)).foldl (fun acc r =>
      let sgn2 := signMod19 (K + r + 1 + ell + eps.val)
      let coeff := (sgn2 * binomMod19 (2 * K - 1 - r + ell) (K - 1)) % 19
      let shiftAmt := K + ell - r
      if shiftAmt < D then acc + coeff * ((PArr[i.val]!)[r]! * B ^ shiftAmt)
      else acc) 0
    set term2 := reduceMod19 D subSum
    have hsh := buildShiftArr_get (K := K) (D := D) (a := 2 * K - 1 - i.val + ell) hK6 hD2 hD19 (by omega)
    have hps := unpackTrunc_packShift (s := i.val + ell + 1) hsh.1
    have ht1 := unpackTrunc_packScale (c := sgn1) hps.1
    have ht2v : isValidPacked D term2 = true := (reduceMod19_spec D subSum).1
    have hcomb : unpackTrunc D (reduceMod19 D (term1 + 18 * term2)) =
        unpackTrunc D term1 - unpackTrunc D term2 := by
      unfold unpackTrunc
      rw [← map_sub, truncHom_eq_iff]
      intro m hm
      rw [unpackPoly_coeff, ite_eq_left hm, (reduceMod19_spec D _).2 m hm]
      have ht1S := (isValidPacked_spec D term1 ht1.1).2
      have ht1D := (isValidPacked_spec D term1 ht1.1).1
      have ht2S := (isValidPacked_spec D term2 ht2v).2
      have ht2D := (isValidPacked_spec D term2 ht2v).1
      have hexp : term1 + 18 * term2 =
          ∑ j ∈ Finset.range D, (((term1 / B ^ j) % B) + 18 * ((term2 / B ^ j) % B)) * B ^ j := by
        conv_lhs => rw [ht1S, ht2S]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hexp, nat_digit_of_sum _ m, ite_eq_left hm]
      · rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Polynomial.coeff_sub,
          unpackPoly_coeff, unpackPoly_coeff, ite_eq_left hm, ite_eq_left hm]
        have h18 : ((18 : ℕ) : ZMod 19) = -1 := by decide
        rw [h18]; ring
      · intro j hj
        have h1 := ht1D j hj
        have h2 := ht2D j hj
        have hB : 19 + 18 * 19 ≤ B := by decide
        omega
    rw [hcomb]
    have hM11_eq : unpackTrunc D term1 =
        truncHom D (revPoly (rwWeight K i + cwWeight K k) (M11Mod K i k)) := by
      rw [ht1.2, hps.2, hsh.2, ← map_mul, ← map_mul]
      congr 1
      simp only [M11Mod, hlt, ↓reduceIte, rwWeight, cwWeight]
      have hd : i.val + 1 + (k.val - 1) = (K - 1) + (i.val + ell + 1) := by omega
      have htop : ((2 * (K : ℤ) - (i.val : ℤ) - 1 + (ell : ℤ) : ℤ) : ZMod 19) =
          ((2 * K - 1 - i.val + ell : ℕ) : ZMod 19) := by
        push_cast [show 1 ≤ 2 * K by omega, show i.val ≤ 2 * K - 1 by omega]; ring
      have hsgn : ((sgn1 : ℕ) : ZMod 19) =
          (-1 : ZMod 19) ^ ((K : ℤ) + (i.val : ℤ) + 1 - (ell : ℤ)) := by
        rw [signMod19_spec]
        exact zpow_neg_one_parity (by push_cast; omega)
      rw [hd, revPoly_C_mul, htop, show (K : ℤ) - 1 = ((K - 1 : ℕ) : ℤ) by omega,
        revPoly_add_deg (i.val + ell + 1) (fun m hm => polyChoose_coeff_eq_zero_of_gt (hXadd _) _ (by simpa using hm)),
        hsgn]
    have hM12_eq : unpackTrunc D term2 =
        truncHom D (revPoly (rwWeight K i + cwWeight K k)
          ((M12Mod K * (UInvMod K * M21Mod K eps)) i k)) := by
      have hP : ∀ r ≤ K + ell, isValidPacked D ((PArr[i.val]!)[r]!) = true ∧
          unpackTrunc D ((PArr[i.val]!)[r]!) =
            truncHom D (∑ c ∈ Finset.range (min i.val r + 1),
              Polynomial.X ^ (2 * c) *
                (revPoly (i.val - c) (polyChoose Polynomial.X ((i.val - c : ℕ) : ℤ)) *
                 revPoly (r - c) (polyChoose (-Polynomial.X) ((r - c : ℕ) : ℤ)))) :=
        fun r hr => buildPArr_get (K := K) (D := D) hK6 hD2 hD19 i.isLt (by omega)
      let coeffN (r : ℕ) : ℕ :=
        (signMod19 (K + r + 1 + ell + eps.val) * binomMod19 (2 * K - 1 - r + ell) (K - 1)) % 19
      have ht2_poly : unpackTrunc D term2 =
          truncHom D (∑ r ∈ Finset.range (K + ell + 1),
            Polynomial.C ((coeffN r : ℕ) : ZMod 19) *
              (Polynomial.X ^ (K + ell - r) *
                ∑ c ∈ Finset.range (min i.val r + 1),
                  Polynomial.X ^ (2 * c) *
                    (revPoly (i.val - c) (polyChoose Polynomial.X ((i.val - c : ℕ) : ℤ)) *
                     revPoly (r - c) (polyChoose (-Polynomial.X) ((r - c : ℕ) : ℤ))))) := by
        unfold unpackTrunc
        rw [truncHom_eq_iff]
        intro m hm
        rw [unpackPoly_coeff, ite_eq_left hm, (reduceMod19_spec D subSum).2 m hm]
        have hfold : subSum = ∑ r ∈ Finset.range (K + ell + 1),
            if K + ell - r < D then coeffN r * (((PArr[i.val]!)[r]!) * B ^ (K + ell - r)) else 0 := by
          simpa [subSum, coeffN] using foldl_range_add_ite (fun r => K + ell - r < D)
            (fun r => coeffN r * (((PArr[i.val]!)[r]!) * B ^ (K + ell - r)))
            (K + ell + 1) 0
        let rTerm (r j : ℕ) : ℕ :=
          if K + ell - r < D ∧ K + ell - r ≤ j ∧ j - (K + ell - r) < D then
            coeffN r * ((((PArr[i.val]!)[r]!) / B ^ (j - (K + ell - r))) % B)
          else 0
        have hexp2 : subSum = ∑ j ∈ Finset.range (2 * D),
            (∑ r ∈ Finset.range (K + ell + 1), rTerm r j) * B ^ j := by
          rw [hfold]
          have hswap : (∑ j ∈ Finset.range (2 * D),
              (∑ r ∈ Finset.range (K + ell + 1), rTerm r j) * B ^ j) =
              ∑ r ∈ Finset.range (K + ell + 1), ∑ j ∈ Finset.range (2 * D), rTerm r j * B ^ j := by
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
          rw [hswap]
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.mem_range] at hr
          split_ifs with hshD
          · have hPS := (isValidPacked_spec D ((PArr[i.val]!)[r]!) (hP r (by omega)).1).2
            conv_lhs => rw [hPS]
            rw [Finset.sum_mul, Finset.mul_sum]
            set s := K + ell - r
            have hsplit : ∑ j ∈ Finset.range (2 * D), rTerm r j * B ^ j =
                (∑ j ∈ Finset.range s, rTerm r j * B ^ j) +
                (∑ j ∈ Finset.range D, rTerm r (s + j) * B ^ (s + j)) +
                (∑ j ∈ Finset.range (2 * D - (s + D)), rTerm r (s + D + j) * B ^ (s + D + j)) := by
              have h1 : 2 * D = (s + D) + (2 * D - (s + D)) := by omega
              conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_add]
            rw [hsplit]
            have hlo : ∑ j ∈ Finset.range s, rTerm r j * B ^ j = 0 := by
              apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hj
              unfold rTerm
              rw [ite_eq_right (by omega), zero_mul]
            have hhi : ∑ j ∈ Finset.range (2 * D - (s + D)),
                rTerm r (s + D + j) * B ^ (s + D + j) = 0 := by
              apply Finset.sum_eq_zero; intro j _
              simp [rTerm, s, show ¬ (s + D + j - s < D) by omega]
            rw [hlo, hhi, zero_add, add_zero]
            apply Finset.sum_congr rfl
            intro j hj
            rw [Finset.mem_range] at hj
            simp only [rTerm, s, hshD, show K + ell - r ≤ K + ell - r + j by omega,
              Nat.add_sub_cancel_left, hj, and_self, ↓reduceIte, pow_add]
            ring
          · symm
            apply Finset.sum_eq_zero; intro j _
            simp [rTerm, hshD]
        have hbd2 : ∀ j < 2 * D, ∑ r ∈ Finset.range (K + ell + 1), rTerm r j < B := by
          intro j _
          have hle : ∑ r ∈ Finset.range (K + ell + 1), rTerm r j ≤
              ∑ _r ∈ Finset.range (K + ell + 1), 324 := by
            apply Finset.sum_le_sum
            intro r hr
            rw [Finset.mem_range] at hr
            unfold rTerm
            split_ifs with hcond
            · have hc1 : coeffN r ≤ 18 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
              have hc2 : (((PArr[i.val]!)[r]!) / B ^ (j - (K + ell - r))) % B ≤ 18 :=
                Nat.le_of_lt_succ ((isValidPacked_spec D _ (hP r (by omega)).1).1 _ hcond.2.2)
              exact Nat.mul_le_mul hc1 hc2
            · omega
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
          have : K + ell + 1 ≤ 12 := by omega
          unfold B; nlinarith
        rw [hexp2, nat_digit_of_sum hbd2 m, ite_eq_left (by omega), ZMod.natCast_mod,
          Nat.cast_sum, Polynomial.finsetSum_coeff]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        unfold rTerm
        by_cases hrm : K + ell - r ≤ m
        · rw [ite_eq_left ⟨by omega, hrm, by omega⟩, ite_eq_left hrm, Nat.cast_mul]
          congr 1
          have hPr := (truncHom_eq_iff D _ _).mp (hP r (by omega)).2 (m - (K + ell - r)) (by omega)
          rw [unpackPoly_coeff, ite_eq_left (by omega)] at hPr
          exact hPr
        · rw [ite_eq_right (by omega), ite_eq_right hrm, Nat.cast_zero, mul_zero]
      rw [ht2_poly]
      congr 1
      have hd : rwWeight K i + cwWeight K k = i.val + K + ell := by
        unfold rwWeight cwWeight; rw [ite_eq_right hlt]; omega
      rw [hd]
      have hmat :
          (M12Mod K * (UInvMod K * M21Mod K eps)) i k =
          ∑ r : Fin (2 * K),
            (∑ c : Fin (2 * K),
              polyChoose Polynomial.X ((i.val : ℤ) - (c.val : ℤ)) *
              polyChoose (-Polynomial.X) ((r.val : ℤ) - (c.val : ℤ))) *
            M21Mod K eps r k := by
        simp only [Matrix.mul_apply, M12Mod, UInvMod]
        calc
          (∑ c : Fin (2 * K),
            polyChoose Polynomial.X ((i.val : ℤ) - (c.val : ℤ)) *
            ∑ r : Fin (2 * K),
              polyChoose (-Polynomial.X) ((r.val : ℤ) - (c.val : ℤ)) * M21Mod K eps r k)
          _ = ∑ c : Fin (2 * K), ∑ r : Fin (2 * K),
              (polyChoose Polynomial.X ((i.val : ℤ) - (c.val : ℤ)) *
               polyChoose (-Polynomial.X) ((r.val : ℤ) - (c.val : ℤ))) * M21Mod K eps r k := by
                apply Finset.sum_congr rfl; intro c _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro r _; ring
          _ = ∑ r : Fin (2 * K), ∑ c : Fin (2 * K),
              (polyChoose Polynomial.X ((i.val : ℤ) - (c.val : ℤ)) *
               polyChoose (-Polynomial.X) ((r.val : ℤ) - (c.val : ℤ))) * M21Mod K eps r k :=
                Finset.sum_comm
          _ = _ := by
                apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_mul]
      rw [hmat, revPoly_sum]
      have hM21_val : ∀ r : Fin (2 * K),
          M21Mod K eps r k =
          Polynomial.C (((coeffN r.val : ℕ) : ZMod 19)) := by
        intro r
        simp only [M21Mod, hlt, ↓reduceIte, coeffN]
        have htop : ((2 * (K : ℤ) - (r.val : ℤ) - 1 + (ell : ℤ) : ℤ) : ZMod 19) =
            ((2 * K - 1 - r.val + ell : ℕ) : ZMod 19) := by
          push_cast [show 1 ≤ 2 * K by omega, show r.val ≤ 2 * K - 1 by omega]; ring
        rw [htop, show (K : ℤ) - 1 = ((K - 1 : ℕ) : ℤ) by omega,
          polyChoose_nat_eval_C _ (K - 1) (factorial_ne_zero_zmod19 (K - 1) (by omega)),
          ← Polynomial.C_mul]
        congr 1
        rw [ZMod.natCast_mod, Nat.cast_mul, signMod19_spec, binomMod19_spec _ (K - 1) (by omega)]
        congr 1
        exact zpow_neg_one_parity (by push_cast; omega)
      have hfilter_r :
          (∑ r : Fin (2 * K),
            revPoly (i.val + K + ell)
              ((∑ c : Fin (2 * K),
                  polyChoose Polynomial.X ((i.val : ℤ) - (c.val : ℤ)) *
                  polyChoose (-Polynomial.X) ((r.val : ℤ) - (c.val : ℤ))) *
                M21Mod K eps r k)) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * K) => r.val ≤ K + ell),
            revPoly (i.val + K + ell)
              ((∑ c : Fin (2 * K),
                  polyChoose Polynomial.X ((i.val : ℤ) - (c.val : ℤ)) *
                  polyChoose (-Polynomial.X) ((r.val : ℤ) - (c.val : ℤ))) *
                M21Mod K eps r k) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro r _ hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
        rw [hM21_val r]
        have hch0 : ((coeffN r.val : ℕ) : ZMod 19) = 0 := by
          simp only [coeffN]
          rw [ZMod.natCast_mod, Nat.cast_mul, binomMod19_spec _ (K - 1) (by omega),
            Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
        rw [hch0, map_zero, mul_zero]
        ext m; simp [revPoly_coeff]
      rw [hfilter_r]
      symm
      refine Finset.sum_nbij (fun r : Fin (2 * K) => r.val) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_range.mpr (by omega)
      · intro r₁ _ r₂ _ heq; exact Fin.ext heq
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        refine ⟨⟨r, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [hM21_val r, mul_comm _ (Polynomial.C _), revPoly_C_mul]
        congr 1
        rw [revPoly_sum, Finset.mul_sum]
        have hfilter_c :
            (∑ c : Fin (2 * K),
              revPoly (i.val + K + ell)
                (polyChoose (Polynomial.X : Polynomial (ZMod 19)) ((i.val : ℤ) - (c.val : ℤ)) *
                 polyChoose (-Polynomial.X) ((r.val : ℤ) - (c.val : ℤ)))) =
            ∑ c ∈ Finset.univ.filter (fun c : Fin (2 * K) => c.val ≤ min i.val r.val),
              revPoly (i.val + K + ell)
                (polyChoose Polynomial.X ((i.val : ℤ) - (c.val : ℤ)) *
                 polyChoose (-Polynomial.X) ((r.val : ℤ) - (c.val : ℤ))) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro c _ hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hc
          by_cases hci : i.val < c.val
          · rw [polyChoose_of_neg Polynomial.X (by omega), zero_mul]; ext m; simp [revPoly_coeff]
          · rw [polyChoose_of_neg (-Polynomial.X) (by omega), mul_zero]; ext m; simp [revPoly_coeff]
        rw [hfilter_c]
        refine Finset.sum_nbij (fun c : Fin (2 * K) => c.val) ?_ ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact Finset.mem_range.mpr (by omega)
        · intro c₁ _ c₂ _ heq; exact Fin.ext heq
        · intro c hc
          rw [Finset.mem_coe, Finset.mem_range] at hc
          refine ⟨⟨c, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          have hci : c.val ≤ i.val := le_trans hc (min_le_left _ _)
          have hcr : c.val ≤ r.val := le_trans hc (min_le_right _ _)
          have hd_eq : i.val + K + ell = ((i.val - c.val) + (r.val - c.val)) +
              ((K + ell - r.val) + 2 * c.val) := by omega
          have hzi : (i.val : ℤ) - (c.val : ℤ) = ((i.val - c.val : ℕ) : ℤ) := by omega
          have hzr : (r.val : ℤ) - (c.val : ℤ) = ((r.val - c.val : ℕ) : ℤ) := by omega
          rw [hd_eq, hzi, hzr]
          have hdeg_mul : ∀ m > (i.val - c.val) + (r.val - c.val),
              (polyChoose (Polynomial.X : Polynomial (ZMod 19)) ((i.val - c.val : ℕ) : ℤ) *
               polyChoose (-Polynomial.X) ((r.val - c.val : ℕ) : ℤ)).coeff m = 0 :=
            fun m hm => coeff_mul_eq_zero_of_gt
              (fun j hj => polyChoose_coeff_eq_zero_of_gt hX ((i.val - c.val : ℕ) : ℤ) (by simpa using hj))
              (fun j hj => polyChoose_coeff_eq_zero_of_gt hnegX ((r.val - c.val : ℕ) : ℤ) (by simpa using hj)) hm
          rw [revPoly_add_deg _ hdeg_mul,
            revPoly_mul (fun j hj => polyChoose_coeff_eq_zero_of_gt hX ((i.val - c.val : ℕ) : ℤ) (by simpa using hj))
              (fun j hj => polyChoose_coeff_eq_zero_of_gt hnegX ((r.val - c.val : ℕ) : ℤ) (by simpa using hj)),
            pow_add, mul_assoc]
    rw [hM11_eq, hM12_eq, ← map_sub]
    congr 1
    simp only [revReducedModMatrix, Matrix.of_apply, reducedModMatrix, Matrix.sub_apply, revPoly_sub]

/-! #### Soundness of `verifyLUFromN` -/

private lemma verifyLUFromN_sound {n D : ℕ} (hn12 : n ≤ 12) (hD1 : 1 ≤ D) (hD19 : D ≤ 19)
    (L U N : Array (Array ℕ)) (M : Matrix (Fin n) (Fin n) (Polynomial (ZMod 19)))
    (hN : ∀ i j : Fin n,
      isValidPacked D ((N[i.val]!)[j.val]!) = true ∧
      unpackTrunc D ((N[i.val]!)[j.val]!) = truncHom D (M i j))
    (hver : verifyLUFromN n D L U N = true) :
    M.det.coeff (D - 1) ≠ 0 := by
  unfold verifyLUFromN at hver
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hver
  obtain ⟨⟨⟨_, _⟩, hrows⟩, hdiag⟩ := hver
  have hcell : ∀ i j : Fin n,
      isValidPacked D ((L[i.val]!)[j.val]!) = true ∧
      isValidPacked D ((U[i.val]!)[j.val]!) = true ∧
      (i = j → (L[i.val]!)[j.val]! = 1) ∧
      (i.val < j.val → (L[i.val]!)[j.val]! = 0) ∧
      (j.val < i.val → (U[i.val]!)[j.val]! = 0) ∧
      checkPacked D
        ((List.range (min i.val j.val + 1)).foldl
          (fun acc r => acc + (L[i.val]!)[r]! * (U[r]!)[j.val]!) 0)
        ((N[i.val]!)[j.val]!) = true := by
    intro i j
    obtain ⟨⟨⟨⟨hLv, hUv⟩, hLtri⟩, hUtri⟩, hck⟩ := (hrows i.val i.isLt).2 j.val j.isLt
    refine ⟨hLv, hUv, ?_, ?_, ?_, hck⟩
    · intro hij; subst hij; simpa using hLtri
    · intro hlt
      rw [ite_eq_right (by omega), ite_eq_left hlt] at hLtri
      simpa using hLtri
    · intro hlt
      rw [ite_eq_left hlt] at hUtri
      simpa using hUtri
  let L_mat : Matrix (Fin n) (Fin n) (TruncPoly D) :=
    fun i j => unpackTrunc D ((L[i.val]!)[j.val]!)
  let U_mat : Matrix (Fin n) (Fin n) (TruncPoly D) :=
    fun i j => unpackTrunc D ((U[i.val]!)[j.val]!)
  have hL_tri : L_mat.IsLowerTriangular := by
    intro i j hij
    have h0 := (hcell i j).2.2.2.1 hij
    simp only [L_mat, h0]
    exact unpackTrunc_zero D
  have hL_det : L_mat.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ hL_tri]
    apply Finset.prod_eq_one
    intro i _
    have h1 := (hcell i i).2.2.1 rfl
    simp only [L_mat, h1]
    exact unpackTrunc_one D
  have hU_tri : U_mat.IsUpperTriangular := by
    intro i j hij
    have h0 := (hcell i j).2.2.2.2.1 hij
    simp only [U_mat, h0]
    exact unpackTrunc_zero D
  have hU_det : U_mat.det = ∏ i : Fin n, U_mat i i :=
    Matrix.det_of_isUpperTriangular hU_tri
  have hLU : L_mat * U_mat = (truncHom D).mapMatrix M := by
    ext i j
    simp only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [← (hN i j).2]
    have htrunc_sum :
        (∑ r : Fin n, L_mat i r * U_mat r j) =
        ∑ r ∈ Finset.range (min i.val j.val + 1),
          unpackTrunc D ((L[i.val]!)[r]!) * unpackTrunc D ((U[r]!)[j.val]!) := by
      have hfilt :
          (∑ r : Fin n, L_mat i r * U_mat r j) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val ≤ min i.val j.val),
            L_mat i r * U_mat r j := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro r _ hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, min_lt_iff] at hr
        rcases hr with hri | hrj
        · rw [hL_tri hri, zero_mul]
        · rw [hU_tri hrj, mul_zero]
      rw [hfilt]
      refine Finset.sum_nbij (fun r : Fin n => r.val) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Finset.mem_range.mpr (by omega)
      · intro r₁ _ r₂ _ heq; exact Fin.ext heq
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        refine ⟨⟨r, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro _ _; rfl
    rw [htrunc_sum]
    have hck := (hcell i j).2.2.2.2.2
    rw [foldl_range_add, zero_add] at hck
    have hck_dig := checkPacked_spec D _ _ hck (hN i j).1
    unfold unpackTrunc
    simp_rw [← map_mul]
    rw [← map_sum, truncHom_eq_iff]
    intro k hk
    rw [unpackPoly_coeff, ite_eq_left hk, ← hck_dig k hk]
    let dotDigit (m : ℕ) : ℕ :=
      ∑ r ∈ Finset.range (min i.val j.val + 1),
        ∑ x ∈ Finset.antidiagonal m,
          (if x.1 < D then (((L[i.val]!)[r]!) / B ^ x.1) % B else 0) *
          (if x.2 < D then (((U[r]!)[j.val]!) / B ^ x.2) % B else 0)
    have hexp :
        (∑ r ∈ Finset.range (min i.val j.val + 1), (L[i.val]!)[r]! * (U[r]!)[j.val]!) =
        ∑ m ∈ Finset.range (2 * D), dotDigit m * B ^ m := by
      have hswap : (∑ m ∈ Finset.range (2 * D), dotDigit m * B ^ m) =
          ∑ r ∈ Finset.range (min i.val j.val + 1),
            ∑ m ∈ Finset.range (2 * D),
              (∑ x ∈ Finset.antidiagonal m,
                (if x.1 < D then (((L[i.val]!)[r]!) / B ^ x.1) % B else 0) *
                (if x.2 < D then (((U[r]!)[j.val]!) / B ^ x.2) % B else 0)) * B ^ m := by
        simp_rw [dotDigit, Finset.sum_mul]
        exact Finset.sum_comm
      rw [hswap]
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      have hrn : r < n := by omega
      exact mul_packed_expand (hcell i ⟨r, hrn⟩).1 (hcell ⟨r, hrn⟩ j).2.1
    have hbd : ∀ m < 2 * D, dotDigit m < B := by
      intro m _
      have hle : dotDigit m ≤ ∑ _r ∈ Finset.range (min i.val j.val + 1), (D * 324) := by
        apply Finset.sum_le_sum
        intro r hr
        rw [Finset.mem_range] at hr
        have hrn : r < n := by omega
        exact conv_digit_bound (hcell i ⟨r, hrn⟩).1 (hcell ⟨r, hrn⟩ j).2.1 m
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      have : min i.val j.val + 1 ≤ 12 := by omega
      unfold B; nlinarith
    rw [hexp, nat_digit_of_sum hbd k, ite_eq_left (by omega), ZMod.natCast_mod,
      Nat.cast_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro r _
    rw [Polynomial.coeff_mul, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [unpackPoly_coeff, unpackPoly_coeff, Nat.cast_mul]
    split_ifs <;> simp
  have hdet_trunc : truncHom D M.det = ∏ i : Fin n, U_mat i i := by
    rw [RingHom.map_det, ← hLU, Matrix.det_mul, hL_det, one_mul, hU_det]
  have hfold_prod : ∀ m ≤ n,
      let prod := (List.range m).foldl (fun acc i => packMul D acc (U[i]!)[i]!)
        (if D == 0 then 0 else 1)
      isValidPacked D prod = true ∧
      unpackTrunc D prod = ∏ i ∈ Finset.range m, unpackTrunc D ((U[i]!)[i]!) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.prod_empty,
        show (D == 0) = false by rw [beq_eq_false_iff_ne]; omega, Bool.false_eq_true, ↓reduceIte]
      exact ⟨isValidPacked_one hD1, unpackTrunc_one D⟩
    | succ m ih =>
      intro hm
      obtain ⟨hv, hu⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.prod_range_succ]
      have hUm := (hcell ⟨m, by omega⟩ ⟨m, by omega⟩).2.1
      have hpm := unpackTrunc_packMul hD19 hv hUm
      exact ⟨hpm.1, by rw [hpm.2, hu]⟩
  obtain ⟨_, hprod_eq⟩ := hfold_prod n (le_refl n)
  set prod := (List.range n).foldl (fun acc i => packMul D acc (U[i]!)[i]!)
    (if D == 0 then 0 else 1)
  have hprod_fin : ∏ i ∈ Finset.range n, unpackTrunc D ((U[i]!)[i]!) = ∏ i : Fin n, U_mat i i := by
    rw [Fin.prod_univ_eq_prod_range (fun i => unpackTrunc D ((U[i]!)[i]!))]
  rw [hprod_fin, ← hdet_trunc] at hprod_eq
  have hcoeff := (truncHom_eq_iff D (unpackPoly D prod) M.det).mp hprod_eq (D - 1) (by omega)
  rw [unpackPoly_coeff, ite_eq_left (by omega)] at hcoeff
  rw [← hcoeff]
  unfold diagProdLastNonzero at hdiag
  simp only [bne_iff_ne, ne_eq] at hdiag
  intro hzero
  rw [ZMod.natCast_eq_zero_iff] at hzero
  exact hdiag (Nat.mod_eq_zero_of_dvd hzero)

private lemma natDegree_ge_of_verifyLU {F : Type*} [Field F] [CharZero F]
    {K D : ℕ} (hK1 : 1 ≤ K) (hK6 : K ≤ 6) (hD2 : 2 ≤ D) (hD19 : D ≤ 19)
    (hDW : D - 1 ≤ 4 * K ^ 2 - K) (eps : Fin 2)
    (L U : Array (Array ℕ))
    (hver : verifyLUFromN (2 * K) D L U
      (buildNArrFrom K D eps.val (buildPosArr K D) (buildShiftArr K D)
        (buildPArr K D (buildPosArr K D) (buildNegArr K D))) = true) :
    4 * K ^ 2 - K - (D - 1) ≤ (boothVraciuMatrix F K (2 * K) K eps).det.natDegree := by
  apply natDegree_ge_of_revDet_coeff_ne_zero hK1 hK6 hDW eps
  exact verifyLUFromN_sound (by omega) (by omega) hD19 L U _ (revReducedModMatrix K eps)
    (fun i j => buildNArrFrom_get hK1 hK6 hD2 hD19 eps i j) hver

/-! ### Part F: Kronecker-packed LU certificates and kernel verification -/

private def L5_0 : Array (Array ℕ) := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1966096, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[292058038277, 524291, 1, 0, 0, 0, 0, 0, 0, 0],
  #[36029089077133315, 85901180944, 1310737, 1, 0, 0, 0, 0, 0, 0],
  #[2656358168452458348557, 24769815131455496, 206159347720, 262155, 1, 0, 0, 0, 0, 0],
  #[348173882675970398535024647, 2361221522100376305665, 11259273948168206, 274878300177, 917514, 1, 0, 0, 0, 0],
  #[81130218699295249126709285617675, 270804401108065121572487184, 5017536906356374634510, 20266301403693066, 188979609601, 128557593629761600162059667991585536352563652004362774955425796, 1, 0, 0, 0],
  #[11298463317686703510707568218390134796, 91271036648400593778515485917194, 154744570946008961631256577, 5312673552382039162887, 29273655276732422, 282821488121910086269746975599320513014041544944667963279802385, 68720001034, 1, 0, 0],
  #[1306686947447607347533521810314870013689873, 10633910166907002897206385502486528018, 55776703783950920681390643347460, 348173882675970398535024647, 885452722926293614609, 179979807203981976390929668593168875889611014544369827989684227, 784663158755256517393017938021123548990734357984596590602, 10476226424702365146705390950387640500105901016875010, 1, 0],
  #[11419288230589004143630635242237524807203815432, 784017219612021694703050828081542188892174, 11298463317686703510707568218390134796, 40565476865900692509827605331983, 464228105027828150772563971, 257111264064952227269685710650804995166265581340232742949093387, 1176980520753426818151189005632974788712933535368077246465, 22448699403347305065109061922663409849906483594002438, 55776665099210132225006505033734, 1]]
private def U5_0 : Array (Array ℕ) := #[#[1180629901468864217104, 31525300472643588, 223339479056, 1179658, 1, 2656353664904371896323, 38688872863632408806424585, 55776897214738369902216749776911, 3323115624883900850033052345903742986, 174225901091516316896812986083005046587393],
  #[0, 885459478257014931465, 20266284223823886, 188978561032, 1703949, 193431672919958288348348428, 70988627045339203402465683046417, 35494216806390423242010768965635, 1132461046396655927220872448629262361690114, 11419114012663234966678993751414633046370549764],
  #[0, 0, 3836922767623644512264, 15762822035668998, 17181310986, 10141475604160934962300052439057, 76059422869956054282160320806925, 609791318454587856082626395200176884285449, 205523841982205474650199000754206131042351316998, 26938500942336657395920291452519238045191938192310284],
  #[0, 0, 0, 295156912636307570691, 40532637166862339, 11963138162769287071070714557982179342, 609795970782996137409560781281196561399812, 22836224430787053403258660460993041272016994317, 22448699404741101640032437521470216370895608894980111, 1961598782212638649046105462788422584208043712532632698891],
  #[0, 0, 0, 0, 3836958796386304655374, 522682355587746430635013514498882808446981, 68508063479774900500532065720676998613719580687, 25442026027282352772822655355898324610000220055404550, 3530872719481632387389688673605327945806642437175154573316, 51422409748615509427754620578932620047780906234078517307113480],
  #[0, 0, 0, 0, 0, 34254293078074498880267124078485414928520708098, 10476180752776208525260012778288167538601106019188742, 588497743305060524036084592664272357727633581787396833290, 51422213593675943116059157508931511956331210494870335598231565, 257110087105383744003260954389490915220543561697657423196454919],
  #[0, 0, 0, 0, 0, 0, 17959057718800007361199590993685698819472694691627008, 179978434074508229972585995558960891103730214968735792064626688, 154269583142534487122299068999554742339173300929983458616541184, 154269583142534498540890395319578822461595670250851950580072448],
  #[0, 0, 0, 0, 0, 0, 0, 231401236138988817352564693061534424197667605229436043656167424, 154266836889573202231243478215492598688798944985024890018988032, 385665326784580097990157092166932062022561498020650333702717440],
  #[0, 0, 0, 0, 0, 0, 0, 0, 334243113226822270309781485735924360961707133277886718704353280, 102846584920121155240188552653622755803481922047308713051553792],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 411377904784620132094281644552323322861599779923553091219095552]]
private def L5_1 : Array (Array ℕ) := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1966096, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[292058038277, 524291, 1, 0, 0, 0, 0, 0, 0, 0],
  #[36029089077133315, 85901180944, 1310737, 1, 0, 0, 0, 0, 0, 0],
  #[2656358168452458348557, 24769815131455496, 206159347720, 262155, 1, 0, 0, 0, 0, 0],
  #[348173882675970398535024647, 2361221522100376305665, 11259273948168206, 274878300177, 917514, 1, 0, 0, 0, 0],
  #[81130218699295249126709285617675, 270804401108065121572487184, 5017536906356374634510, 20266301403693066, 188979609601, 1966084, 1, 0, 0, 0],
  #[11298463317686703510707568218390134796, 91271036648400593778515485917194, 154744570946008961631256577, 5312673552382039162887, 29273655276732422, 154269386969636080034933796076741309751825332379227718895927313, 2353919137172055994610397603530159249115732732073114337290, 1, 0, 0],
  #[1306686947447607347533521810314870013689873, 10633910166907002897206385502486528018, 55776703783950920681390643347460, 348173882675970398535024647, 885452722926293614609, 257110675586664683201253020935309945801049647350416236644532227, 2353920633795405331624839227657299543922440078982375407626, 14965776766791126908795907024513560201265916572336130, 1, 0],
  #[11419288230589004143630635242237524807203815432, 784017219612021694703050828081542188892174, 11298463317686703510707568218390134796, 40565476865900692509827605331983, 464228105027828150772563971, 437090090438863352022456068455077130649722985656679938880569355, 1961621230900622969448134777158474430629006648807958904833, 25441820503440374555031992511643713400534483069829126, 958240462176558201582582823166457896763398, 1]]
private def U5_1 : Array (Array ℕ) := #[#[1180629901468864217104, 31525300472643588, 223339479056, 1179658, 1, 193429606900384803373842448, 86200627677094558542624299024394, 9304636535739160597360284361962684420, 1480910854686988704881381085529115906801673, 57090169057059277979623230821626875623375634450],
  #[0, 885459478257014931465, 20266284223823886, 188978561032, 1703949, 65918295439972981475897549914119, 10633823966743555383439966895473688578, 1393806544209403563289199714967692404326416, 68509021712261668518779397380980462873569132561, 26938443852603166418599098851333532143567591744208911],
  #[0, 0, 3836922767623644512264, 15762822035668998, 17181310986, 5981607111173449470867677629984669698, 87112950560970294482067257686802420858886, 79926219243335982007319414655638051387449933834, 11972678504229151891752223750585804885932176047472653, 1765439352993221898482074818436572691059842639843580706823],
  #[0, 0, 0, 295156912636307570691, 40532637166862339, 87114944392822999168398415234764334563333, 137017259408633013859032564880847585907007160335, 26938558031895916490608775400405074132190119071186950, 588491756960099984925154934097709870499264303756909871108, 102846584929100701226865770446413269186101748579676386009546760],
  #[0, 0, 0, 0, 3836958796386304655374, 182688750014458700461673628468784753982379786254, 5986379215441982981057883967517759560588986250821636, 1765455815244903395462469061814269562443668370078134829069, 359956279670728573336509044056993592657258872446305988290936847, 462799529865587107562841052886165262861531949729159675312209931],
  #[0, 0, 0, 0, 0, 26938489523832437380286778273193581943526984086323217, 3334723766157518787366083858128137503953656945303154196493, 359957260484337207546419091137964271922035438145929192094040073, 25712381848093874342234917922982413760475829424880520733917190, 17959091971350832406197735909846326567702751832702988],
  #[0, 0, 0, 0, 0, 0, 179977453281851865923156444393124854145151833679729628368994304, 205690619739227527892051193661537355501940924819237241839681536, 411378297088512908338367928809290578632168845813772395370250240, 282823253547793640623955907056744589099289440846692891616215040],
  #[0, 0, 0, 0, 0, 0, 0, 179977453289334662962002777375580152619478812955327472542416896, 231401432293928269486012772764568694014061115739829969595924480, 308535046889164778098979233418660974804191790177586224763502592],
  #[0, 0, 0, 0, 0, 0, 0, 0, 51422605900561703443588887959700952083894801136473491436994560, 437087540361793583898873701176553799601723357212762614632808448],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 128557789789190968011350703432809233453768514594241696728350720]]
private def L6_0 : Array (Array ℕ) := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1310731, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[257699741714, 1048581, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[27021718025273346, 274878562308, 2228237, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3541801883921798529028, 15762804854751249, 309238693902, 1179656, 1, 0, 0, 0, 0, 0, 0, 0],
  #[580285574031412776918974473, 4132102198017570373643, 24769935390670853, 154619346951, 2359312, 1, 0, 0, 0, 0, 0, 0],
  #[50706604297654668510005707931663, 193432263231531262930452483, 2656351413104557031427, 15762804854751249, 274878562308, 2097162, 1, 0, 0, 0, 0, 0],
  #[664629210318633646362492390376079367, 35494255493787547348505631391745, 77376269978731549794893829, 4722402511786924703762, 36028848558702601, 34360131594, 786434, 1, 0, 0, 0, 0],
  #[1219572003059855260259310268621058532704266, 2658516839069442674724135889210310665, 81129831845984449245521712119813, 657656236199945919010177038, 3541801883921798529028, 13511022222639105, 2085939759471195406845684759352846087366989035002274813867211529524616583282631926754894020614, 6962563252662509475230941505004699394161012288799581704768016626315231982661754644070410, 1, 0, 0, 0],
  #[125598319632504694375568765535585740803750756359, 1480908860865277204999827210719792474357764, 1329258419902234786546307311947087886, 30423962580835959412658391744521, 618970905115679347965820930, 2656351413104557031427, 651864442914656371817487639897801625807365932628487542020136496526724132125879894799261106181, 17903644100171126669327898833206494712286496347830712699410884690539453564965252995612681, 45531417953629765785966492775547548965122608774160624958893758935335093312582713361, 1, 0, 0],
  #[25441831920899241157933048648399444405700993378025476, 34254989973703486829543031208712327931396489230, 1219572003059855260259310268621058532704266, 11963133091818716997836865900535873548, 35494255493787547348505631391745, 116061601062998120839249937, 1042968387792448052951963952144412946439457421462806855700683582756316771976071560189494558738, 12930540741255697362159380379959346468035825682659498522483049899679012467725387964350474, 136594485449043204846065481755897485167634115607055535688432433071193133435456716803, 3533737939855771440451138391802739823891685409739761165493155414828646416, 1, 0],
  #[588491757051443314582626979565975324525066787759335407633, 1496680439157621692550926292824879057594958875852817, 114179989649688706966655967224695418816829849615, 1393796574994364187162682582963136082477062, 5981566546276874752007771684669227014, 81129831845984449245521712119813, 1694829846676623766990879114884352429700892193499995511234220846272893238711058644361841475587, 14919712269452219356526431827627973878008557366794794395855328912529411016449572974362640, 60708750265389160633982506747404949521234839047205316418029664678477239835996061710, 6625730413275075459408883430847448800937593500639606584703404570501578769, 60660034267533522225476940645927743822355134959998339435650445082629, 1]]
private def U6_0 : Array (Array ℕ) := #[#[116061305919596575475236873, 1180629901468864217104, 31525300472643588, 223339479056, 1179658, 1, 38688872863632408806424585, 50706604297654668510005707931663, 9304661888519053175435959882630561802, 609791318505293802716961332054529421344769, 11418939786097610582494914298167112400149676049, 23945391261009132151699347171753777690014144314867726],
  #[0, 38688577742748810037428228, 4722393504673568784394, 38280614012780562, 309237645313, 2359314, 76059152072638509452245179039749, 1329319266782877466696311106095022082, 1480919494734879331478390966023434532552718, 148435240958920720515793216656824402259805995017, 25441946101150218399707489771412159614581889691942913, 2746236498964702714721891855048228697649252124342163210252],
  #[0, 0, 270800564219074890271031297, 4427218577776191733778, 2251971614736393, 103080394755, 11963107739309626164497576610874392593, 696902939812914603936728654527875179872259, 171271291151843498604892251816668970749992370178, 26938546613565923705320127102776713000398713483821060, 3334737235527877106748649706808187977970855725065382920203, 411376139345267401484826169961601017544396354463161243227258898],
  #[0, 0, 0, 154746637012870431672238093, 2656369427245368082440, 24770090009755653, 871130170162850590952799886190209186529298, 174225901137152202735495439843615563841547, 4489755867063195044721429850897958754600598001942529, 2746246975179710219549982700686114147466986189053447372802, 231402413088081439570654661351844762807297962666873299714703375, 2550081559523990209998899713542412568741054508572357296137],
  #[0, 0, 0, 0, 464231351659288809179840521, 295170423297749024772, 102762879228906493385696597049565296693131083784, 19455623977009745549017112829144000583510299712290823, 2746255954634350605283277210477479603945263452369144643595, 334245859457334844379508242434955625061735536311228314677018627, 43809964759079607868677394573441862298598024789119442643291725234189, 5742310250673528030309756911043070231766065250848124645083818233670533124],
  #[0, 0, 0, 0, 0, 348174177835134422338895883, 26938523777167278980303228898284522109624687594962955, 1373124984161822223172713996626394716718899155963667415052, 154269386986098548657992946850962734100028503322105578540236808, 33700344710862272251614852828069962520693336913268142228204709478416, 441731986180309808004447912498517135556972588613249312008978388876394502, 926337597365872148738694509914562971473581443892038619860066190612466370478095],
  #[0, 0, 0, 0, 0, 0, 3334717779869647197722930463881745458534982281177698926594, 1569276930538527243014653906366138609611123317341115121680, 154268798488355232181316727123318834195316146057832871877279761, 40440151403139065732223778960162846346171778172372643334640476094479, 7509106765577624815057251102908098666256385782886888397293218753182564360, 926340689334755409022260093727397850946422449057505422433848886490358080471041],
  #[0, 0, 0, 0, 0, 0, 0, 462801687626791420936365736303476703390590371493847262379900928, 10110391377497803738339524036535603852549006375913249289834409885696, 4858869868471934360125342645810802741733795867783765286870621502582947840, 463171890670354362265277651515902128173983174922480761647703614670725194973184, 53119910420933934224358678764955146754296834927468983846077746794381647994553499648],
  #[0, 0, 0, 0, 0, 0, 0, 0, 1303709987402146714890185888472237967447159690305389826926208049489603430228698535986450137088, 1825190202735245316790619633838691572729544102940295463464338146862667656775056578401364082688, 2085939759531903925524245154536847367250485808033288465549371501129142865195905358064116563968, 11935825971540772952880526191352498103860974726365058800251789641010592283975550920294400],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 782223804281274784116928636690534778398835425164313633990826660174863511653526840609484046336, 2085932796999005059189226886272566591987030688278497471844123418789294531796434239809375961088, 912598085291864711147847237448000774434109187091019758941666666898217501867511503811340402688],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 521484193941755589171711042001038659644508601368962594830793264694106965352975504497518313472, 912600074668284114778783905397000526254939678219272154830006160242003404332164239409322917888],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1173350626126592528011909435599403420435024169180370913030605593457297271694103203972537909248]]
private def L6_1 : Array (Array ℕ) := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[1310731, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[257699741714, 1048581, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[27021718025273346, 274878562308, 2228237, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[3541801883921798529028, 15762804854751249, 309238693902, 1179656, 1, 0, 0, 0, 0, 0, 0, 0],
  #[580285574031412776918974473, 4132102198017570373643, 24769935390670853, 154619346951, 2359312, 1, 0, 0, 0, 0, 0, 0],
  #[50706604297654668510005707931663, 193432263231531262930452483, 2656351413104557031427, 15762804854751249, 274878562308, 2097162, 1, 0, 0, 0, 0, 0],
  #[664629210318633646362492390376079367, 35494255493787547348505631391745, 77376269978731549794893829, 4722402511786924703762, 36028848558702601, 34360131594, 1694818905679250659711893575399293846094522400108055254748111052900342568198294325857621114882, 1, 0, 0, 0, 0],
  #[1219572003059855260259310268621058532704266, 2658516839069442674724135889210310665, 81129831845984449245521712119813, 657656236199945919010177038, 3541801883921798529028, 13511022222639105, 1042968387868333556555414964689705974530489255034905802278470323733652536831895563028831141894, 17903727573819818506445456693178526173466609530945331818966174814544757283565714501664778, 1, 0, 0, 0],
  #[125598319632504694375568765535585740803750756359, 1480908860865277204999827210719792474357764, 1329258419902234786546307311947087886, 30423962580835959412658391744521, 618970905115679347965820930, 2656351413104557031427, 1173349631381468437960989568114920287547149719874312309144826912231327239186504747475242582021, 8951833432997950657881707004824579465559234034291811759093842549322580167513285799051273, 136594080180706270024998598942218190959232064128593777893851634781600823092088012817, 1, 0, 0],
  #[25441831920899241157933048648399444405700993378025476, 34254989973703486829543031208712327931396489230, 1219572003059855260259310268621058532704266, 11963133091818716997836865900535873548, 35494255493787547348505631391745, 116061601062998120839249937, 912594106698384650912041599158790698930338700225704353541688445949636220057326006929132355602, 8951954849745818279587884776085617535914578158738914338466902336167480360781653765259274, 98651444164886059931776497070945834124431370354992479225045381639937968913646747651, 5742263070921126176617127636106680492153343023778856627408310492326658064, 1, 0],
  #[588491757051443314582626979565975324525066787759335407633, 1496680439157621692550926292824879057594958875852817, 114179989649688706966655967224695418816829849615, 1393796574994364187162682582963136082477062, 5981566546276874752007771684669227014, 81129831845984449245521712119813, 130371297192588389874772092958318417564612729611207897990885284749418108182544340652171460611, 9946586145406776772649019720420939019738873373473206251383009012135859477479612341813264, 83475096096044610184041068383547906304472251376047621408499817253000950778027704334, 5742263070535461046003949344693824996665399492884319340540413296634757137, 16850146645403242338714796896331298973388666974593454667774178885637, 1]]
private def U6_1 : Array (Array ℕ) := #[#[116061305919596575475236873, 1180629901468864217104, 31525300472643588, 223339479056, 1179658, 1, 35494216811407937630248745566218, 4652338550569326294614015321328713732, 871132163949067371111870890012740847403017, 159852438488665724878793842736290716123325399058, 25441820503875934655493221883853513367816502037839874, 2942404907741523601355696576532849245362186007964821749765],
  #[0, 38688577742748810037428228, 4722393504673568784394, 38280614012780562, 309237645313, 2359314, 10633839178512076037719712607512166414, 1132465034060361220536951280417188686200849, 22836834217453133946096491332293408603429797893, 4489904300387674370286401953065105758598717044293642, 2942406404387708117448177110250699228699807294409585721362, 1765439352856206816887236309550987112374247146706008539143],
  #[0, 0, 270800564219074890271031297, 4427218577776191733778, 2251971614736393, 103080394755, 784021871859300685786014606250082364030978, 114180599433031737802363740222675812051588612112, 17959023463548697464490913900022130229718902564847633, 196159429436359009651307243069340979673153583673131401231, 385668269183501426044110501087847278980130593688430490388922376, 57290015223915612844767847620598501788656342900256541195271293632513],
  #[0, 0, 0, 154746637012870431672238093, 2656369427245368082440, 24770090009755653, 205524277538318216397496743108924403262181474305, 11972701340018007956795879570607281115022611101909000, 2942418376894940445663553099967733269041209436006422020114, 51423979022552812674130900163921404864127943158743954956091409, 37069978091507314692808917605189628764708285039222411339768508841988, 7067411849323981750708722898085453123345561933075958011337194295055613962],
  #[0, 0, 0, 0, 464231351659288809179840521, 295170423297749024772, 11972804102113226954512349911898079725061381757861899, 1569291896212531154910662427740901903142041836098991423500, 102844623318346038445273538170919378885728052621438410098737160, 43810221867205103994222113227805361095208526795479031330662804619280, 5742263070715437322318749713367883257348217676893672931281470606017298438, 231587712219312079017944722223154133871040843130431389550078630288168521302031],
  #[0, 0, 0, 0, 0, 348174177835134422338895883, 20952270161090279258297315417254001485712218603257864, 257110675570202191742492115083518379298087775062376296277082119, 43809964757510329441584027886235924742828669337384313078588334800907, 5300591744672242417376406207323689089215607302115123155257217477839814659, 926337597328801939251051219352144531548811323778666975624563713152054949314573, 45531417960255445648955897096738003138413708162151598994724394256267387313621303300],
  #[0, 0, 0, 0, 0, 0, 179978826394863326406319844960173750154489726404830583184031761, 43810247580371553887098460560874311944336830390933810524664325865475, 3975453075812299288238545376813143827145365315389146998473000187521925122, 521068377031108671706716116086405453825626056263020056753890427057373426089988, 37943330764821960081054987442012697760339172328200424666572110201459470819381215243, 4973338604671353777401583498302822419467098447151843337570359084671030064821713132322834],
  #[0, 0, 0, 0, 0, 0, 0, 1766860545163094632728246403152012549671913936366378409130076100349657088, 173690784143421710201092770937288509412080177792828577173272970680151467753472, 53120431488427477770767855891096184901888167807821501960267743939250361210190561280, 14919719858349954997531961325764069075658792879778341720275097682885880700720170862116864, 1173336701075972532924177841490765368240472912264870464405506384580850722389611148946480168960],
  #[0, 0, 0, 0, 0, 0, 0, 0, 130377265063837220121252970147999737563617881331528253477268694835180499366644138056586625024, 260753535466024172570673622811537363234080856619664096855649217109403399225231929275156791296, 651864442846359765951886265852833050064711916041851857088006838563685335204362234487015211008, 912606042486412108275567869464434843902862624514155829969407281386274808585409816319475318784],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2346665444752505708958253780353478636696277141873172129328552797057993767409283675087244886016, 521488172588355733511725573660584790028332350706030520658471984833103375110446622990204403712, 391111902231699793746714395829578511572146914050568414906819949159973312705843968746314530816],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1173349631381467569523853975633307531378133259832632917843226336294818409738238817498463993856, 130384227573969972208027453500172455317009592503399446920090311966021431246295003719723384832],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 912603058615290950168992905684895102399599248253132698641597877934400053464565946158101299200]]

private def pos5 : Array ℕ := buildPosArr 5 13
private def neg5 : Array ℕ := buildNegArr 5 13
private def sh5 : Array ℕ := buildShiftArr 5 13
private def P5 : Array (Array ℕ) := buildPArr 5 13 pos5 neg5
private def N5_0 : Array (Array ℕ) := buildNArrFrom 5 13 0 pos5 sh5 P5
private def N5_1 : Array (Array ℕ) := buildNArrFrom 5 13 1 pos5 sh5 P5

private def pos6 : Array ℕ := buildPosArr 6 19
private def neg6 : Array ℕ := buildNegArr 6 19
private def sh6 : Array ℕ := buildShiftArr 6 19
private def P6 : Array (Array ℕ) := buildPArr 6 19 pos6 neg6
private def N6_0 : Array (Array ℕ) := buildNArrFrom 6 19 0 pos6 sh6 P6
private def N6_1 : Array (Array ℕ) := buildNArrFrom 6 19 1 pos6 sh6 P6

private theorem cert_5_0 : verifyLUFromN 10 13 L5_0 U5_0 N5_0 = true := by decide
private theorem cert_5_1 : verifyLUFromN 10 13 L5_1 U5_1 N5_1 = true := by decide
private theorem cert_6_0 : verifyLUFromN 12 19 L6_0 U6_0 N6_0 = true := by decide
private theorem cert_6_1 : verifyLUFromN 12 19 L6_1 U6_1 N6_1 = true := by decide

end BoothVraciuWLP

/-! ### Exported main theorems -/

public section

namespace BoothVraciuWLP

/-- Smallest counterexample to Conjecture 3.7 ($\varepsilon = 0$):
for $(K, L, a_3) = (5, 10, 5)$ (corresponding to $(a_1, a_2, a_3) = (10, 15, 5)$ under
Assumptions 1.2), Conjecture 3.7 predicts degree $82$, whereas
$\deg(\det A^{(0)}(t)) \ge 83$. -/
theorem counterexample_5_10_5_eps0 {F : Type*} [Field F] [CharZero F] :
    ValidTriple 5 10 5 ∧
    SatisfiesAssumptions12 10 15 5 5 10 ∧
    conjecturedDeg 5 10 5 = 82 ∧
    83 ≤ (boothVraciuMatrix F 5 10 5 0).det.natDegree := by
  refine ⟨by unfold ValidTriple; omega, by unfold SatisfiesAssumptions12; omega, by decide, ?_⟩
  exact natDegree_ge_of_verifyLU (K := 5) (D := 13) (by omega) (by omega) (by omega) (by omega)
    (by omega) 0 L5_0 U5_0 cert_5_0

/-- Smallest counterexample to Conjecture 3.7 ($\varepsilon = 1$):
for $(K, L, a_3) = (5, 10, 5)$ (corresponding to $(a_1, a_2, a_3) = (10, 15, 5)$ under
Assumptions 1.2), Conjecture 3.7 predicts degree $82$, whereas
$\deg(\det A^{(1)}(t)) \ge 83$. -/
theorem counterexample_5_10_5_eps1 {F : Type*} [Field F] [CharZero F] :
    ValidTriple 5 10 5 ∧
    SatisfiesAssumptions12 10 15 5 5 10 ∧
    conjecturedDeg 5 10 5 = 82 ∧
    83 ≤ (boothVraciuMatrix F 5 10 5 1).det.natDegree := by
  refine ⟨by unfold ValidTriple; omega, by unfold SatisfiesAssumptions12; omega, by decide, ?_⟩
  exact natDegree_ge_of_verifyLU (K := 5) (D := 13) (by omega) (by omega) (by omega) (by omega)
    (by omega) 1 L5_1 U5_1 cert_5_1

/-- Counterexample with gap at least $3$ ($\varepsilon = 0$):
for $(K, L, a_3) = (6, 12, 6)$ (corresponding to $(a_1, a_2, a_3) = (12, 18, 6)$ under
Assumptions 1.2), Conjecture 3.7 predicts degree $117$, whereas
$\deg(\det A^{(0)}(t)) \ge 120$. -/
theorem counterexample_6_12_6_eps0 {F : Type*} [Field F] [CharZero F] :
    ValidTriple 6 12 6 ∧
    SatisfiesAssumptions12 12 18 6 6 12 ∧
    conjecturedDeg 6 12 6 = 117 ∧
    120 ≤ (boothVraciuMatrix F 6 12 6 0).det.natDegree := by
  refine ⟨by unfold ValidTriple; omega, by unfold SatisfiesAssumptions12; omega, by decide, ?_⟩
  exact natDegree_ge_of_verifyLU (K := 6) (D := 19) (by omega) (by omega) (by omega) (by omega)
    (by omega) 0 L6_0 U6_0 cert_6_0

/-- Counterexample with gap at least $3$ ($\varepsilon = 1$):
for $(K, L, a_3) = (6, 12, 6)$ (corresponding to $(a_1, a_2, a_3) = (12, 18, 6)$ under
Assumptions 1.2), Conjecture 3.7 predicts degree $117$, whereas
$\deg(\det A^{(1)}(t)) \ge 120$. -/
theorem counterexample_6_12_6_eps1 {F : Type*} [Field F] [CharZero F] :
    ValidTriple 6 12 6 ∧
    SatisfiesAssumptions12 12 18 6 6 12 ∧
    conjecturedDeg 6 12 6 = 117 ∧
    120 ≤ (boothVraciuMatrix F 6 12 6 1).det.natDegree := by
  refine ⟨by unfold ValidTriple; omega, by unfold SatisfiesAssumptions12; omega, by decide, ?_⟩
  exact natDegree_ge_of_verifyLU (K := 6) (D := 19) (by omega) (by omega) (by omega) (by omega)
    (by omega) 1 L6_1 U6_1 cert_6_1

/-- **Disproof of Conjecture 3.7 of Booth–Vraciu (arXiv:2612.00554v1)** over every field
$\mathbb{F}$ of characteristic zero. -/
theorem not_conjecture_3_7 {F : Type*} [Field F] [CharZero F] :
    ¬ ∀ (K L a₃ : ℕ) (eps : Fin 2),
      ValidTriple K L a₃ →
      (boothVraciuMatrix F K L a₃ eps).det.natDegree = conjecturedDeg K L a₃ := by
  intro h
  obtain ⟨hv, _, hconj, hdeg⟩ := counterexample_5_10_5_eps0 (F := F)
  have heq := h 5 10 5 0 hv
  omega

/-- **Disproof of Conjecture 3.7 even under the full geometric Assumptions 1.2** (and
Notation 2.4) of Booth–Vraciu (arXiv:2612.00554v1), over every field $\mathbb{F}$ of
characteristic zero and for both parities $\varepsilon \in \{0, 1\}$. -/
theorem not_conjecture_3_7_under_assumptions_1_2 {F : Type*} [Field F] [CharZero F] :
    ¬ ∀ (a₁ a₂ a₃ K L : ℕ) (eps : Fin 2),
      SatisfiesAssumptions12 a₁ a₂ a₃ K L →
      ValidTriple K L a₃ →
      (boothVraciuMatrix F K L a₃ eps).det.natDegree = conjecturedDeg K L a₃ := by
  intro h
  obtain ⟨hv, hass, hconj, hdeg⟩ := counterexample_5_10_5_eps0 (F := F)
  have heq := h 10 15 5 5 10 0 hass hv
  omega

/-- The actual degree of $\det(A^{(\varepsilon)}(t))$ exceeds Booth–Vraciu's Conjecture 3.7
by at least $3$ at $(K, L, a_3) = (6, 12, 6)$ (under Assumptions 1.2 via
$(a_1, a_2, a_3) = (12, 18, 6)$), for both $\varepsilon = 0$ and $\varepsilon = 1$. -/
theorem conjecture_3_7_gap_at_least_three {F : Type*} [Field F] [CharZero F] (eps : Fin 2) :
    ValidTriple 6 12 6 ∧
    SatisfiesAssumptions12 12 18 6 6 12 ∧
    conjecturedDeg 6 12 6 + 3 ≤ (boothVraciuMatrix F 6 12 6 eps).det.natDegree := by
  match eps with
  | ⟨0, _⟩ =>
    obtain ⟨hv, hass, hconj, hdeg⟩ := counterexample_6_12_6_eps0 (F := F)
    exact ⟨hv, hass, by rw [hconj]; exact hdeg⟩
  | ⟨1, _⟩ =>
    obtain ⟨hv, hass, hconj, hdeg⟩ := counterexample_6_12_6_eps1 (F := F)
    exact ⟨hv, hass, by rw [hconj]; exact hdeg⟩

end BoothVraciuWLP

end
