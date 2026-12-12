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

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Tactic

/-!
# OEIS A206911: Joint ranking of harmonic partial sums and $\{\log(k+1)\}$

Complete Lean 4 proofs of Clark Kimberling's two conjectures on
[OEIS A206911](https://oeis.org/A206911), matching the definitions and theorem statements in
`Challenge.lean` (copied verbatim from `google-deepmind/formal-conjectures`,
`FormalConjectures/OEIS/206911.lean` at commit `2055e5adadae0b2e392365938faa82ef6f1464f0`).

## Proof overview

Let $U(n) = H_n - \log(n + 1/2)$ and $L(n) = U(n) - \frac{1}{16 n^2}$. Using Taylor bounds for
$\log\!\left(\frac{1+t}{1-t}\right)$ with $t = \frac{1}{2(n+1)}$, we show that $U(n)$ is strictly
decreasing and $L(n)$ is strictly increasing for $n \ge 1$, both converging to the
Euler–Mascheroni constant $\gamma$. Evaluating at $n = 12$ yields $0.576 < \gamma < 0.5776$,
whence $16/9 < e^\gamma < 41/23$.

1. **Conjecture 1 (`conjecture_1`):** For $n \ge 5$, the upper/lower bounds on $U(n)$ imply
   $1 < e^{H_{n+1}} - e^{H_n} < 2$, so $\lfloor e^{H_{n+1}} - 1 \rfloor - \lfloor e^{H_n} - 1 \rfloor \in \{1, 2\}$,
   giving $a(n+1) - a(n) \in \{2, 3\}$. The initial cases $1 \le n \le 4$ are verified directly.
2. **Conjecture 2 (`conjecture_2`):** Since every difference is $2$ or $3$, telescoping yields
   $\text{count}_2(N) + \text{count}_3(N) = N$ and
   $2\,\text{count}_2(N) + 3\,\text{count}_3(N) = a(N+1) - 2$. As $a(N+1)/N \to 1 + e^\gamma$,
   we obtain $\text{count}_3(N) / \text{count}_2(N) \to \frac{e^\gamma - 1}{2 - e^\gamma} \in (3.5, 3.6)$.
-/

@[expose] public section

namespace OeisA206911

/-- Position of $n$-th partial sum of the harmonic series when all the partial sums are jointly
ranked with the set $\{\log(k+1)\}$. -/
noncomputable def a (n : ℕ) : ℕ :=
  n + (Int.floor (Real.exp (harmonic n : ℝ) - 1)).toNat

/-- The difference sequence $d(n) = a(n+1) - a(n)$. -/
noncomputable def diff (n : ℕ) : ℤ :=
  (a (n + 1) : ℤ) - (a n : ℤ)

/-- The number of $3$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count3 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 3 then 1 else 0

/-- The number of $2$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count2 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 2 then 1 else 0

private lemma a_1 : a 1 = 2 := by
  have h : ⌊Real.exp 1 - 1⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9] }
  have hsum : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
  unfold a
  rw [hsum, h]
  rfl

private lemma a_2 : a 2 = 5 := by
  have hexp : (4 : ℝ) < Real.exp (3 / 2) ∧ Real.exp (3 / 2) < 5 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (3 / 2) := Real.exp_pos _
    have hsq : (Real.exp (3 / 2)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · nlinarith [sq_nonneg (Real.exp 1 - 2.7182818283)]
    · nlinarith [sq_nonneg (2.7182818286 - Real.exp 1)]
  have h : ⌊Real.exp (3 / 2) - 1⌋ = 3 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 2 : ℝ) = 3 / 2 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

private lemma a_3 : a 3 = 8 := by
  have hexp : (6 : ℝ) < Real.exp (11 / 6) ∧ Real.exp (11 / 6) < 7 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (11 / 6) := Real.exp_pos _
    have hpow : (Real.exp (11 / 6)) ^ 6 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · have : (6 : ℝ) ^ 6 < (Real.exp (11 / 6)) ^ 6 := by
        rw [hpow]
        calc (6 : ℝ) ^ 6 < 2.7182818283 ^ 11 := by norm_num
          _ < (Real.exp 1) ^ 11 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 6 hpos.le this
    · have : (Real.exp (11 / 6)) ^ 6 < (7 : ℝ) ^ 6 := by
        rw [hpow]
        calc (Real.exp 1) ^ 11 < 2.7182818286 ^ 11 := by gcongr
          _ < (7 : ℝ) ^ 6 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) this
  have h : ⌊Real.exp (11 / 6) - 1⌋ = 5 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 3 : ℝ) = 11 / 6 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

private lemma a_4 : a 4 = 11 := by
  have hexp : (8 : ℝ) < Real.exp (25 / 12) ∧ Real.exp (25 / 12) < 9 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (25 / 12) := Real.exp_pos _
    have hpow : (Real.exp (25 / 12)) ^ 12 = (Real.exp 1) ^ 25 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · have : (8 : ℝ) ^ 12 < (Real.exp (25 / 12)) ^ 12 := by
        rw [hpow]
        calc (8 : ℝ) ^ 12 < 2.7182818283 ^ 25 := by norm_num
          _ < (Real.exp 1) ^ 25 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 12 hpos.le this
    · have : (Real.exp (25 / 12)) ^ 12 < (9 : ℝ) ^ 12 := by
        rw [hpow]
        calc (Real.exp 1) ^ 25 < 2.7182818286 ^ 25 := by gcongr
          _ < (9 : ℝ) ^ 12 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 12 (by norm_num) this
  have h : ⌊Real.exp (25 / 12) - 1⌋ = 7 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 4 : ℝ) = 25 / 12 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

private lemma a_5 : a 5 = 13 := by
  have hexp : (9 : ℝ) < Real.exp (137 / 60) ∧ Real.exp (137 / 60) < 10 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (137 / 60) := Real.exp_pos _
    have hpow : (Real.exp (137 / 60)) ^ 60 = (Real.exp 1) ^ 137 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · have : (9 : ℝ) ^ 60 < (Real.exp (137 / 60)) ^ 60 := by
        rw [hpow]
        calc (9 : ℝ) ^ 60 < 2.7182818283 ^ 137 := by norm_num
          _ < (Real.exp 1) ^ 137 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 60 hpos.le this
    · have : (Real.exp (137 / 60)) ^ 60 < (10 : ℝ) ^ 60 := by
        rw [hpow]
        calc (Real.exp 1) ^ 137 < 2.7182818286 ^ 137 := by gcongr
          _ < (10 : ℝ) ^ 60 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 60 (by norm_num) this
  have h : ⌊Real.exp (137 / 60) - 1⌋ = 8 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 5 : ℝ) = 137 / 60 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

private noncomputable def midUpper (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)

private noncomputable def midLower (n : ℕ) : ℝ :=
  midUpper n - 1 / (16 * (n : ℝ) ^ 2)

private lemma log_ratio_bounds {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 4) :
    2 * t < Real.log ((1 + t) / (1 - t)) ∧ Real.log ((1 + t) / (1 - t)) < 2 * t + t ^ 3 := by
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  constructor
  · rw [Real.lt_log_iff_exp_lt (div_pos h1pt h1mt), lt_div_iff₀ h1mt]
    have hexp := Real.exp_bound' (x := 2 * t) (by linarith) (by linarith) (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    have hexp' : Real.exp (2 * t) ≤ 1 + 2 * t + 2 * t ^ 2 + 16 / 9 * t ^ 3 := by
      linarith [hexp]
    have hmul : Real.exp (2 * t) * (1 - t) ≤
        (1 + 2 * t + 2 * t ^ 2 + 16 / 9 * t ^ 3) * (1 - t) :=
      mul_le_mul_of_nonneg_right hexp' h1mt.le
    have ht3 : 0 < t ^ 3 := by positivity
    have ht4 : 0 < t ^ 4 := by positivity
    nlinarith
  · rw [Real.log_lt_iff_lt_exp (div_pos h1pt h1mt), div_lt_iff₀ h1mt]
    have hexp := Real.sum_le_exp_of_nonneg (x := 2 * t + t ^ 3) (by positivity) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    have hpoly : 1 + 2 * t + 2 * t ^ 2 + 7 / 3 * t ^ 3 + 2 * t ^ 4 ≤
        Real.exp (2 * t + t ^ 3) := by
      have hrem : 0 ≤ 2 * t ^ 5 + 1 / 2 * t ^ 6 + t ^ 7 + 1 / 6 * t ^ 9 := by positivity
      linarith [hexp]
    have hmul : (1 + 2 * t + 2 * t ^ 2 + 7 / 3 * t ^ 3 + 2 * t ^ 4) * (1 - t) ≤
        Real.exp (2 * t + t ^ 3) * (1 - t) :=
      mul_le_mul_of_nonneg_right hpoly h1mt.le
    have hdiff : (1 + 2 * t + 2 * t ^ 2 + 7 / 3 * t ^ 3 + 2 * t ^ 4) * (1 - t) - (1 + t) =
        t ^ 3 * (1 / 3 - t / 3 - 2 * t ^ 2) := by ring
    have ht3 : 0 < t ^ 3 := by positivity
    have hfac : 0 < 1 / 3 - t / 3 - 2 * t ^ 2 := by nlinarith
    have hpos : 0 < t ^ 3 * (1 / 3 - t / 3 - 2 * t ^ 2) := mul_pos ht3 hfac
    linarith

private lemma midUpper_step_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 < midUpper n - midUpper (n + 1) ∧
      midUpper n - midUpper (n + 1) < 1 / (8 * ((n : ℝ) + 1) ^ 3) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) + 1 / 2 := by linarith
  have h2 : (0 : ℝ) < (n : ℝ) + 3 / 2 := by linarith
  have hstep : midUpper n - midUpper (n + 1) =
      Real.log (((n : ℝ) + 3 / 2) / ((n : ℝ) + 1 / 2)) - 1 / ((n : ℝ) + 1) := by
    unfold midUpper
    rw [harmonic_succ]
    push_cast
    rw [show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring, Real.log_div h2.ne' h1.ne', one_div]
    ring
  set t : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have ht0 : 0 < t := by positivity
  have ht4 : t ≤ 1 / 4 := by
    dsimp only [t]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hratio : (1 + t) / (1 - t) = ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1 / 2) := by
    rw [div_eq_div_iff (by linarith) h1.ne']
    dsimp only [t]
    field_simp
    ring
  have h2t : 2 * t = 1 / ((n : ℝ) + 1) := by
    dsimp only [t]
    field_simp
  have ht3 : t ^ 3 = 1 / (8 * ((n : ℝ) + 1) ^ 3) := by
    dsimp only [t]
    rw [one_div, inv_pow, one_div]
    congr 1
    ring
  have ⟨hlo, hhi⟩ := log_ratio_bounds ht0 ht4
  rw [hstep, ← hratio, ← h2t]
  exact ⟨by linarith, by linarith⟩

private lemma midUpper_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    midUpper n ≤ midUpper m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := (midUpper_step_bounds (m + d) (by omega)).1
    rw [← Nat.add_assoc]
    linarith [ih (by omega)]

private lemma midLower_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    midLower m ≤ midLower n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hk : 1 ≤ m + d := by omega
    have hkR : (1 : ℝ) ≤ (m + d : ℕ) := by exact_mod_cast hk
    have hstep := (midUpper_step_bounds (m + d) hk).2
    have hdiff : 1 / (8 * (((m + d : ℕ) : ℝ) + 1) ^ 3) <
        1 / (16 * ((m + d : ℕ) : ℝ) ^ 2) - 1 / (16 * (((m + d : ℕ) : ℝ) + 1) ^ 2) := by
      rw [sub_eq_add_neg, lt_add_neg_iff_add_lt]
      field_simp
      nlinarith
    have hml : midLower (m + d) < midLower (m + d + 1) := by
      unfold midLower
      rw [show ((m + d + 1 : ℕ) : ℝ) = ((m + d : ℕ) : ℝ) + 1 by push_cast; ring]
      linarith
    rw [← Nat.add_assoc]
    linarith [ih (by omega)]

private lemma tendsto_midUpper :
    Filter.Tendsto midUpper Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (1 + 1 / (2 * (n : ℝ))))
      Filter.atTop (nhds 0) := by
    have harg : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (2 * (n : ℝ)))
        Filter.atTop (nhds (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      exact tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    rw [add_zero] at harg
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    rw [Real.log_one] at hcomp
    exact hcomp
  have hsub := Real.tendsto_harmonic_sub_log.sub hlog
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  unfold midUpper
  have hmul : (n : ℝ) + 1 / 2 = (n : ℝ) * (1 + 1 / (2 * (n : ℝ))) := by field_simp
  rw [hmul, Real.log_mul hn0.ne' (by positivity)]
  ring

private lemma tendsto_midLower :
    Filter.Tendsto midLower Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (16 * (n : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine Filter.Tendsto.const_mul_atTop (by norm_num) ?_
    exact (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hsub := tendsto_midUpper.sub hinv
  rw [sub_zero] at hsub
  exact hsub

private lemma gamma_le_midUpper (n : ℕ) (hn : 1 ≤ n) :
    Real.eulerMascheroniConstant ≤ midUpper n := by
  refine le_of_tendsto tendsto_midUpper ?_
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact midUpper_anti hn hm

private lemma midLower_le_gamma (n : ℕ) (hn : 1 ≤ n) :
    midLower n ≤ Real.eulerMascheroniConstant := by
  refine ge_of_tendsto tendsto_midLower ?_
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact midLower_mono hn hm

private lemma midUpper_four_lt : midUpper 4 < 0.58 := by
  have h4 : (harmonic 4 : ℝ) = 25 / 12 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog : Real.log ((4 : ℝ) + 1 / 2) = 2 * Real.log 3 - Real.log 2 := by
    have : (4 : ℝ) + 1 / 2 = 3 ^ 2 / 2 := by norm_num
    rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  unfold midUpper
  rw [Nat.cast_ofNat, h4, hlog]
  linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]

private lemma gamma_bounds :
    (0.576 : ℝ) < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 0.5776 := by
  have h12 : (harmonic 12 : ℝ) = 86021 / 27720 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog : Real.log ((12 : ℝ) + 1 / 2) = 2 * Real.log 5 - Real.log 2 := by
    have : (12 : ℝ) + 1 / 2 = 5 ^ 2 / 2 := by norm_num
    rw [this, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hU12 : midUpper 12 = 86021 / 27720 - (2 * Real.log 5 - Real.log 2) := by
    unfold midUpper
    rw [Nat.cast_ofNat, h12, hlog]
  have hlo : (0.576 : ℝ) < midLower 12 := by
    unfold midLower
    rw [hU12]
    norm_num
    linarith [Real.log_five_lt_d9, Real.log_two_gt_d9]
  have hhi : midUpper 12 < 0.5776 := by
    rw [hU12]
    linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]
  exact ⟨lt_of_lt_of_le hlo (midLower_le_gamma 12 (by decide)),
    lt_of_le_of_lt (gamma_le_midUpper 12 (by decide)) hhi⟩

private lemma exp_gamma_bounds :
    (16 / 9 : ℝ) < Real.exp Real.eulerMascheroniConstant ∧
      Real.exp Real.eulerMascheroniConstant < 41 / 23 := by
  have ⟨hlo, hhi⟩ := gamma_bounds
  constructor
  · have hsum := Real.sum_le_exp_of_nonneg (x := (0.576 : ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have h1 : (16 / 9 : ℝ) < Real.exp 0.576 := by norm_num at hsum ⊢; linarith
    exact h1.trans (Real.exp_lt_exp.mpr hlo)
  · have hbd := Real.exp_bound' (x := (0.5776 : ℝ)) (by norm_num) (by norm_num) (n := 5)
      (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hbd
    have h2 : Real.exp 0.5776 < 41 / 23 := by norm_num at hbd ⊢; linarith
    exact (Real.exp_lt_exp.mpr hhi).trans h2

private lemma exp_058_lt : Real.exp 0.58 < 9 / 5 := by
  have hbd := Real.exp_bound' (x := (0.58 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hbd
  norm_num at hbd ⊢
  linarith

private lemma floor_exp_harmonic_nonneg (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ Int.floor (Real.exp (harmonic n : ℝ) - 1) := by
  have h1 : (1 : ℝ) ≤ (harmonic n : ℝ) := by
    have : (1 : ℚ) ≤ harmonic n := by
      have hmono : Monotone harmonic := monotone_nat_of_le_succ fun k => by
        rw [harmonic_succ]
        exact le_add_of_nonneg_right (by positivity)
      have hh1 : harmonic 1 = 1 := by norm_num [harmonic]
      simpa [hh1] using hmono hn
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ Real.exp (harmonic n : ℝ) := by
    calc (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      _ ≤ Real.exp (harmonic n : ℝ) := Real.exp_le_exp.mpr h1
  exact Int.floor_nonneg.mpr (by linarith)

private lemma a_cast_eq (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = (n : ℤ) + Int.floor (Real.exp (harmonic n : ℝ) - 1) := by
  unfold a
  rw [Nat.cast_add, Int.toNat_of_nonneg (floor_exp_harmonic_nonneg n hn)]

/--
"Conjecture: the difference sequence of A206911 consists of $2$s and $3$s."
- _Clark Kimberling_, Feb 13 2012
-/
theorem conjecture_1 (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3 := by
  rcases lt_or_ge n 5 with hlt | hge
  · interval_cases n
    · rw [diff, a_1, a_2]; decide
    · rw [diff, a_2, a_3]; decide
    · rw [diff, a_3, a_4]; decide
    · rw [diff, a_4, a_5]; decide
  · have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hge
    have hdiff : diff n = 1 + Int.floor (Real.exp (harmonic (n + 1) : ℝ) - 1) -
        Int.floor (Real.exp (harmonic n : ℝ) - 1) := by
      unfold diff
      rw [a_cast_eq (n + 1) (by omega), a_cast_eq n hn]
      push_cast
      ring
    have hexp_step : Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) =
        Real.exp (harmonic n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) := by
      rw [harmonic_succ]
      push_cast
      rw [← one_div, Real.exp_add]
      ring
    have hgt1 : 1 < Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) := by
      rw [hexp_step]
      have hH_lo : Real.log ((n : ℝ) + 1 / 2) + Real.eulerMascheroniConstant ≤
          (harmonic n : ℝ) := by
        have := gamma_le_midUpper n hn
        unfold midUpper at this
        linarith
      have hexp_lo : ((n : ℝ) + 1 / 2) * (16 / 9) < Real.exp (harmonic n : ℝ) := by
        calc ((n : ℝ) + 1 / 2) * (16 / 9)
            < ((n : ℝ) + 1 / 2) * Real.exp Real.eulerMascheroniConstant :=
              mul_lt_mul_of_pos_left exp_gamma_bounds.1 (by linarith)
          _ = Real.exp (Real.log ((n : ℝ) + 1 / 2) + Real.eulerMascheroniConstant) := by
              rw [Real.exp_add, Real.exp_log (by linarith)]
          _ ≤ Real.exp (harmonic n : ℝ) := Real.exp_le_exp.mpr hH_lo
      have hinc_lo : 1 / ((n : ℝ) + 1) < Real.exp (1 / ((n : ℝ) + 1)) - 1 := by
        have := Real.add_one_lt_exp (x := 1 / ((n : ℝ) + 1)) (by positivity)
        linarith
      have hprod : ((n : ℝ) + 1 / 2) * (16 / 9) * (1 / ((n : ℝ) + 1)) <
          Real.exp (harmonic n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) :=
        mul_lt_mul'' hexp_lo hinc_lo (by positivity) (by positivity)
      have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1 / 2) * (16 / 9) * (1 / ((n : ℝ) + 1)) := by
        rw [mul_one_div, le_div_iff₀ (by linarith)]
        linarith
      linarith
    have hlt2 : Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) < 2 := by
      rw [hexp_step]
      have hU_le : midUpper n < 0.58 :=
        lt_of_le_of_lt (midUpper_anti (by decide) (by omega : 4 ≤ n)) midUpper_four_lt
      have hH_hi : (harmonic n : ℝ) < Real.log ((n : ℝ) + 1 / 2) + 0.58 := by
        unfold midUpper at hU_le
        linarith
      have hexp_hi : Real.exp (harmonic n : ℝ) < ((n : ℝ) + 1 / 2) * (9 / 5) := by
        calc Real.exp (harmonic n : ℝ)
            < Real.exp (Real.log ((n : ℝ) + 1 / 2) + 0.58) := Real.exp_lt_exp.mpr hH_hi
          _ = ((n : ℝ) + 1 / 2) * Real.exp 0.58 := by
              rw [Real.exp_add, Real.exp_log (by linarith)]
          _ < ((n : ℝ) + 1 / 2) * (9 / 5) :=
              mul_lt_mul_of_pos_left exp_058_lt (by linarith)
      have hinc_hi : Real.exp (1 / ((n : ℝ) + 1)) - 1 ≤ 1 / (n : ℝ) := by
        have h1 := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))
        have hpos : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 1) := by
          rw [sub_pos, div_lt_one (by linarith)]
          linarith
        have h2 : Real.exp (1 / ((n : ℝ) + 1)) ≤ (1 - 1 / ((n : ℝ) + 1))⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hpos]
          have hmul : Real.exp (1 / ((n : ℝ) + 1)) * (1 - 1 / ((n : ℝ) + 1)) ≤
              Real.exp (1 / ((n : ℝ) + 1)) * Real.exp (-(1 / ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        have h3 : (1 - 1 / ((n : ℝ) + 1))⁻¹ - 1 = 1 / (n : ℝ) := by
          have hn0 : (n : ℝ) ≠ 0 := by linarith
          have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
          field_simp [hpos.ne', hn0, hn1]
          ring
        linarith
      have hprod : Real.exp (harmonic n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) <
          ((n : ℝ) + 1 / 2) * (9 / 5) * (1 / (n : ℝ)) :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hexp_hi hinc_hi (Real.exp_pos _).le
          (by positivity)
      have hle2 : ((n : ℝ) + 1 / 2) * (9 / 5) * (1 / (n : ℝ)) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith
      linarith
    set fx := Int.floor (Real.exp (harmonic n : ℝ) - 1)
    set fy := Int.floor (Real.exp (harmonic (n + 1) : ℝ) - 1)
    have hfx_le : (fx : ℝ) ≤ Real.exp (harmonic n : ℝ) - 1 := Int.floor_le _
    have hfx_gt : Real.exp (harmonic n : ℝ) - 1 < (fx : ℝ) + 1 := Int.lt_floor_add_one _
    have hfy_le : (fy : ℝ) ≤ Real.exp (harmonic (n + 1) : ℝ) - 1 := Int.floor_le _
    have hfy_gt : Real.exp (harmonic (n + 1) : ℝ) - 1 < (fy : ℝ) + 1 := Int.lt_floor_add_one _
    have hge1_int : fx + 1 ≤ fy := by
      have : ((fx + 1 : ℤ) : ℝ) < (fy : ℝ) + 1 := by push_cast; linarith
      exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast this : fx + 1 < fy + 1)
    have hle2_int : fy ≤ fx + 2 := by
      have : (fy : ℝ) < ((fx + 3 : ℤ) : ℝ) := by push_cast; linarith
      have hlt3 : fy < fx + 3 := by exact_mod_cast this
      omega
    rw [hdiff]
    omega

private lemma count2_add_count3 (N : ℕ) : count2 N + count3 N = N := by
  induction N with
  | zero => simp [count2, count3]
  | succ N ih =>
    have hc2 : count2 (N + 1) = count2 N + if diff (N + 1) = 2 then 1 else 0 :=
      Finset.sum_range_succ _ N
    have hc3 : count3 (N + 1) = count3 N + if diff (N + 1) = 3 then 1 else 0 :=
      Finset.sum_range_succ _ N
    rw [hc2, hc3]
    rcases conjecture_1 (N + 1) (by omega) with h | h <;>
      · rw [h]; norm_num; omega

private lemma linear_comb_counts (N : ℕ) :
    (2 : ℤ) * count2 N + 3 * count3 N = (a (N + 1) : ℤ) - 2 := by
  induction N with
  | zero => simp [count2, count3, a_1]
  | succ N ih =>
    have hstep : (a (N + 2) : ℤ) - (a (N + 1) : ℤ) = diff (N + 1) := rfl
    have hc2 : (count2 (N + 1) : ℤ) =
        (count2 N : ℤ) + if diff (N + 1) = 2 then 1 else 0 := by
      unfold count2
      rw [Finset.sum_range_succ, Nat.cast_add]
      split_ifs <;> norm_num
    have hc3 : (count3 (N + 1) : ℤ) =
        (count3 N : ℤ) + if diff (N + 1) = 3 then 1 else 0 := by
      unfold count3
      rw [Finset.sum_range_succ, Nat.cast_add]
      split_ifs <;> norm_num
    rw [hc2, hc3]
    rcases conjecture_1 (N + 1) (by omega) with h | h <;> simp [h] at hstep ⊢ <;> linarith

private lemma tendsto_a_succ_div :
    Filter.Tendsto (fun N : ℕ => (a (N + 1) : ℝ) / (N : ℝ)) Filter.atTop
      (nhds (1 + Real.exp Real.eulerMascheroniConstant)) := by
  have hexp_div : Filter.Tendsto (fun N : ℕ => Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant)) := by
    have h1 : Filter.Tendsto (fun N : ℕ => Real.exp ((harmonic (N + 1) : ℝ) - Real.log (N + 1 : ℝ)))
        Filter.atTop (nhds (Real.exp Real.eulerMascheroniConstant)) := by
      have hcomp := Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1)
      have hcomp' : Filter.Tendsto (fun N : ℕ => (harmonic (N + 1) : ℝ) - Real.log ((N : ℝ) + 1))
          Filter.atTop (nhds Real.eulerMascheroniConstant) := by
        convert hcomp using 1
        ext N
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      exact Real.continuous_exp.continuousAt.tendsto.comp hcomp'
    have h2 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (N : ℝ)) Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ))
          Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp
    have hmul := h1.mul h2
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    field_simp
  have h1_div : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo_lim : Filter.Tendsto
      (fun N : ℕ => (1 : ℝ) + Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ) - 1 / (N : ℝ))
      Filter.atTop (nhds (1 + Real.exp Real.eulerMascheroniConstant)) := by
    simpa using (tendsto_const_nhds.add hexp_div).sub h1_div
  have hhi_lim : Filter.Tendsto
      (fun N : ℕ => (1 : ℝ) + Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 + Real.exp Real.eulerMascheroniConstant)) :=
    tendsto_const_nhds.add hexp_div
  have ha_cast : ∀ N : ℕ, (a (N + 1) : ℝ) = ((N : ℝ) + 1) +
      (Int.floor (Real.exp (harmonic (N + 1) : ℝ) - 1) : ℝ) := fun N => by
    exact_mod_cast a_cast_eq (N + 1) (by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hfl := Int.lt_floor_add_one (Real.exp (harmonic (N + 1) : ℝ) - 1)
    rw [ha_cast N]
    have hnum : (N : ℝ) + Real.exp (harmonic (N + 1) : ℝ) - 1 ≤
        (N : ℝ) + 1 + (Int.floor (Real.exp (harmonic (N + 1) : ℝ) - 1) : ℝ) := by linarith
    have hlhs : (1 : ℝ) + Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ) - 1 / (N : ℝ) =
        ((N : ℝ) + Real.exp (harmonic (N + 1) : ℝ) - 1) / (N : ℝ) := by
      field_simp
    rw [hlhs]
    exact div_le_div_of_nonneg_right hnum hN0.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hfl := Int.floor_le (Real.exp (harmonic (N + 1) : ℝ) - 1)
    rw [ha_cast N]
    have hnum : (N : ℝ) + 1 + (Int.floor (Real.exp (harmonic (N + 1) : ℝ) - 1) : ℝ) ≤
        (N : ℝ) + Real.exp (harmonic (N + 1) : ℝ) := by linarith
    have hrhs : (1 : ℝ) + Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ) =
        ((N : ℝ) + Real.exp (harmonic (N + 1) : ℝ)) / (N : ℝ) := by
      field_simp
    rw [hrhs]
    exact div_le_div_of_nonneg_right hnum hN0.le

/--
"Conjecture: the ratio (number of $3$s)/(number of $2$s) tends to a number between $3.5$ and $3.6$."
- _Clark Kimberling_, Feb 13 2012
-/
theorem conjecture_2 :
    ∃ l : ℝ, 3.5 < l ∧ l < 3.6 ∧
      Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (count2 N : ℝ)) Filter.atTop (nhds l) := by
  set eg : ℝ := Real.exp Real.eulerMascheroniConstant
  have ⟨heg_lo, heg_hi⟩ := exp_gamma_bounds
  have hden_pos : 0 < 2 - eg := by linarith
  refine ⟨(eg - 1) / (2 - eg), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]
    linarith
  · rw [div_lt_iff₀ hden_pos]
    linarith
  · have h2_div : Filter.Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hc3 : Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (eg - 1)) := by
      have hlim : Filter.Tendsto
          (fun N : ℕ => (a (N + 1) : ℝ) / (N : ℝ) - 2 / (N : ℝ) - 2)
          Filter.atTop (nhds ((1 + eg) - 0 - 2)) :=
        (tendsto_a_succ_div.sub h2_div).sub tendsto_const_nhds
      rw [show (1 + eg) - 0 - 2 = eg - 1 by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hsum : (count2 N : ℝ) + (count3 N : ℝ) = (N : ℝ) := by
        exact_mod_cast count2_add_count3 N
      have hlin : (2 : ℝ) * (count2 N : ℝ) + 3 * (count3 N : ℝ) = (a (N + 1) : ℝ) - 2 := by
        exact_mod_cast linear_comb_counts N
      have hc3_eq : (count3 N : ℝ) = (a (N + 1) : ℝ) - 2 - 2 * (N : ℝ) := by linarith
      rw [hc3_eq]
      field_simp
    have hc2 : Filter.Tendsto (fun N : ℕ => (count2 N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (2 - eg)) := by
      have hlim : Filter.Tendsto (fun N : ℕ => (1 : ℝ) - (count3 N : ℝ) / (N : ℝ))
          Filter.atTop (nhds (1 - (eg - 1))) :=
        tendsto_const_nhds.sub hc3
      rw [show (1 : ℝ) - (eg - 1) = 2 - eg by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hsum : (count2 N : ℝ) + (count3 N : ℝ) = (N : ℝ) := by
        exact_mod_cast count2_add_count3 N
      have hc2_eq : (count2 N : ℝ) = (N : ℝ) - (count3 N : ℝ) := by linarith
      rw [hc2_eq]
      field_simp
    have hdiv := hc3.div hc2 hden_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    dsimp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hN0]

end OeisA206911
