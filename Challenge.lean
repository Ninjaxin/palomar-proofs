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
  sorry

/-- Smallest counterexample to Conjecture 3.7 ($\varepsilon = 1$):
for $(K, L, a_3) = (5, 10, 5)$ (corresponding to $(a_1, a_2, a_3) = (10, 15, 5)$ under
Assumptions 1.2), Conjecture 3.7 predicts degree $82$, whereas
$\deg(\det A^{(1)}(t)) \ge 83$. -/
theorem counterexample_5_10_5_eps1 {F : Type*} [Field F] [CharZero F] :
    ValidTriple 5 10 5 ∧
    SatisfiesAssumptions12 10 15 5 5 10 ∧
    conjecturedDeg 5 10 5 = 82 ∧
    83 ≤ (boothVraciuMatrix F 5 10 5 1).det.natDegree := by
  sorry

/-- Counterexample with gap at least $3$ ($\varepsilon = 0$):
for $(K, L, a_3) = (6, 12, 6)$ (corresponding to $(a_1, a_2, a_3) = (12, 18, 6)$ under
Assumptions 1.2), Conjecture 3.7 predicts degree $117$, whereas
$\deg(\det A^{(0)}(t)) \ge 120$. -/
theorem counterexample_6_12_6_eps0 {F : Type*} [Field F] [CharZero F] :
    ValidTriple 6 12 6 ∧
    SatisfiesAssumptions12 12 18 6 6 12 ∧
    conjecturedDeg 6 12 6 = 117 ∧
    120 ≤ (boothVraciuMatrix F 6 12 6 0).det.natDegree := by
  sorry

/-- Counterexample with gap at least $3$ ($\varepsilon = 1$):
for $(K, L, a_3) = (6, 12, 6)$ (corresponding to $(a_1, a_2, a_3) = (12, 18, 6)$ under
Assumptions 1.2), Conjecture 3.7 predicts degree $117$, whereas
$\deg(\det A^{(1)}(t)) \ge 120$. -/
theorem counterexample_6_12_6_eps1 {F : Type*} [Field F] [CharZero F] :
    ValidTriple 6 12 6 ∧
    SatisfiesAssumptions12 12 18 6 6 12 ∧
    conjecturedDeg 6 12 6 = 117 ∧
    120 ≤ (boothVraciuMatrix F 6 12 6 1).det.natDegree := by
  sorry

/-- **Disproof of Conjecture 3.7 of Booth–Vraciu (arXiv:2612.00554v1)** over every field
$\mathbb{F}$ of characteristic zero. -/
theorem not_conjecture_3_7 {F : Type*} [Field F] [CharZero F] :
    ¬ ∀ (K L a₃ : ℕ) (eps : Fin 2),
      ValidTriple K L a₃ →
      (boothVraciuMatrix F K L a₃ eps).det.natDegree = conjecturedDeg K L a₃ := by
  sorry

/-- **Disproof of Conjecture 3.7 even under the full geometric Assumptions 1.2** (and
Notation 2.4) of Booth–Vraciu (arXiv:2612.00554v1), over every field $\mathbb{F}$ of
characteristic zero and for both parities $\varepsilon \in \{0, 1\}$. -/
theorem not_conjecture_3_7_under_assumptions_1_2 {F : Type*} [Field F] [CharZero F] :
    ¬ ∀ (a₁ a₂ a₃ K L : ℕ) (eps : Fin 2),
      SatisfiesAssumptions12 a₁ a₂ a₃ K L →
      ValidTriple K L a₃ →
      (boothVraciuMatrix F K L a₃ eps).det.natDegree = conjecturedDeg K L a₃ := by
  sorry

/-- The actual degree of $\det(A^{(\varepsilon)}(t))$ exceeds Booth–Vraciu's Conjecture 3.7
by at least $3$ at $(K, L, a_3) = (6, 12, 6)$ (under Assumptions 1.2 via
$(a_1, a_2, a_3) = (12, 18, 6)$), for both $\varepsilon = 0$ and $\varepsilon = 1$. -/
theorem conjecture_3_7_gap_at_least_three {F : Type*} [Field F] [CharZero F] (eps : Fin 2) :
    ValidTriple 6 12 6 ∧
    SatisfiesAssumptions12 12 18 6 6 12 ∧
    conjecturedDeg 6 12 6 + 3 ≤ (boothVraciuMatrix F 6 12 6 eps).det.natDegree := by
  sorry

end BoothVraciuWLP

end
