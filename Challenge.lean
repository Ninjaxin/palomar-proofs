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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# OEIS A206911: Joint ranking of harmonic partial sums and $\{\log(k+1)\}$

Position of the $n$-th partial sum $H_n$ of the harmonic series when all partial sums are jointly
ranked with $\{\log(k+1) : k \ge 1\}$.

The definitions `a`, `diff`, `count3`, `count2` and the two theorem statements `conjecture_1` and
`conjecture_2` are copied verbatim from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache-2.0), file
`FormalConjectures/OEIS/206911.lean` at commit `2055e5adadae0b2e392365938faa82ef6f1464f0`.

*References:*
- [OEIS A206911](https://oeis.org/A206911), Clark Kimberling, Feb 13 2012.
- T. Adamczewski, "OEIS Open: How many conjectures can language models turn into theorems?",
  [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) [cs.AI], 2026.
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

/--
"Conjecture: the difference sequence of A206911 consists of $2$s and $3$s."
- _Clark Kimberling_, Feb 13 2012
-/
theorem conjecture_1 (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3 := by
  sorry

/--
"Conjecture: the ratio (number of $3$s)/(number of $2$s) tends to a number between $3.5$ and $3.6$."
- _Clark Kimberling_, Feb 13 2012
-/
theorem conjecture_2 :
    ∃ l : ℝ, 3.5 < l ∧ l < 3.6 ∧
      Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (count2 N : ℝ)) Filter.atTop (nhds l) := by
  sorry

end OeisA206911
