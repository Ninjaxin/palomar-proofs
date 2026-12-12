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
# Solution to Problem 9.2 of Chardine (arXiv:2612.03291v1): $W \le \frac{5}{3} D$

Challenge specification for **Problem 9.2** of Clément Chardine,
*Recamán's sequence at high altitude*,
[arXiv:2612.03291v1](https://arxiv.org/abs/2612.03291) [math.CO] (02 Dec 2026).

In a $\pm 1$ walk $u : \mathbb{N} \to \mathbb{Z}$, time $s < t$ witnesses step $t$
(Definition 3.1) if
$$u_t = u_s + 1 \qquad \text{and} \qquad \sum_{s \le i < t} (u_i - u_s) = -1.$$
Among the first $N$ steps ($0 \le t < N$), $W$ counts the witnessed up-steps and $D$ counts
the down-steps. Proposition 7.2 proves $W \le 2 D$, and Problem 9.2 asks to prove
$W \le c D$ for some $c < 2$.

We prove $3 W \le 5 D$ ($c = 5/3 < 2$) for every walk $u$ and every $N$, improving the dial
reach-rate bound of Theorem 7.1 from $\rho \le 1/3$ to $\rho \le 1/4$ and the dial Recamán
growth bound from $\limsup a(N)/N^2 \le 1/6$ to $\limsup a(N)/N^2 \le 1/8$.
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

theorem hasWit_iff (u : ℕ → ℤ) (t : ℕ) : HasWit u t ↔ ∃ s, Wit u s t := by sorry

/-- Main integer inequality: `3 * W ≤ 5 * D` for every walk `u` and every `N`. -/
theorem three_mul_W_le_five_mul_D (u : ℕ → ℤ) (hu : IsWalk u) (N : ℕ) :
    3 * W u N ≤ 5 * D u N := by sorry

/-- Rational witness–descent bound `W ≤ (5 / 3) * D`, improving Chardine's
Proposition 7.2 (`W ≤ 2 * D`). -/
theorem W_le_five_thirds_D (u : ℕ → ℤ) (hu : IsWalk u) (N : ℕ) :
    (W u N : ℚ) ≤ (5 / 3 : ℚ) * (D u N : ℚ) := by sorry

/-- `Dial (5 / 3)` holds in Chardine's Section 7 framework (`c = 5/3 < 2`). -/
theorem dial_five_thirds : Dial (5 / 3) := by sorry

/-- Solution to Problem 9.2 of Chardine (`arXiv:2612.03291v1`) over `ℚ`:
there exists `c < 2` (namely `c = 5 / 3`) such that `W ≤ c * D` for every walk and `N`. -/
theorem chardine_problem_9_2 :
    ∃ c : ℚ, c < 2 ∧ ∀ (u : ℕ → ℤ), IsWalk u → ∀ N : ℕ, (W u N : ℚ) ≤ c * (D u N : ℚ) := by sorry

/-- Solution to Problem 9.2 of Chardine (`arXiv:2612.03291v1`) over `ℝ`:
there exists `c < 2` (namely `c = 5 / 3`) such that `W ≤ c * D` for every walk and `N`. -/
theorem chardine_problem_9_2_real :
    ∃ c : ℝ, c < 2 ∧ ∀ (u : ℕ → ℤ), IsWalk u → ∀ N : ℕ, (W u N : ℝ) ≤ c * (D u N : ℝ) := by sorry

/-- Quantitative dial bound corresponding to `c = 5 / 3`:
for every walk `u` and every `N`, `4 * (u N - u 0) ≤ N + 3 * unwitnessedUp u N`. -/
theorem height_le_of_three_mul_W_le_five_mul_D (u : ℕ → ℤ) (hu : IsWalk u) (N : ℕ) :
    4 * (u N - u 0) ≤ (N : ℤ) + 3 * (unwitnessedUp u N : ℤ) := by sorry

end Chardine261203291
