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

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic

/-!
# Proof of Conjecture 6.12 of Sarmah–Kalita (arXiv:2612.14686v1)

Challenge specification for **Conjecture 6.12** of Bipul Kumar Sarmah and Gitartha Kalita,
*Higher 2-adic Congruences for the parity bias of missing Integers in Overpartitions*,
[arXiv:2612.14686v1](https://arxiv.org/abs/2612.14686) [math.NT] (09 Dec 2026).

Let $d(m)$ denote the number of positive divisors of $m$, and define
$$c(N) = \sum_{k=1}^{\lfloor \sqrt{N - 1} \rfloor} (-1)^k \, d(N - k^2).$$
Conjecture 6.12 asserts that for every integer $n \ge 2$,
$$c(2^n) \equiv \begin{cases}
  0 \pmod 4 & \text{if } n \equiv 0 \pmod 4, \\
  1 \pmod 4 & \text{if } n \equiv 1 \pmod 4, \\
  2 \pmod 4 & \text{if } n \equiv 2 \pmod 4, \\
  1 \pmod 4 & \text{if } n \equiv 3 \pmod 4,
\end{cases}$$
equivalently $c(2^{n+4}) \equiv c(2^n) \pmod 4$. Combined with Theorems 6.8 and 6.9 of
`arXiv:2612.14686v1`, this completes the modulo-32 characterization of the missing-integer
parity bias $\overline{\mathcal{M}}(2^n)$ in overpartitions.
-/

@[expose] public section

namespace OverpartitionParityBias

/-- The number of positive divisors $d(m)$ of a natural number $m$. -/
def divisorCount (m : ℕ) : ℕ := (Nat.divisors m).card

/-- The auxiliary alternating divisor-square sum
$c(N) = \sum_{k=1}^{\lfloor\sqrt{N-1}\rfloor} (-1)^k d(N - k^2)$
from Sarmah–Kalita (arXiv:2612.14686v1, Section 6). -/
def c (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (Nat.sqrt (N - 1)), (-1 : ℤ) ^ k * (divisorCount (N - k ^ 2) : ℤ)

/-- The odd-index divisor-square sum
$S_{\mathrm{odd}}(N) = \sum_{\substack{1 \le k \le \lfloor\sqrt{N-1}\rfloor \\ k\text{ odd}}} d(N - k^2)$. -/
def S_odd (N : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 (Nat.sqrt (N - 1))).filter Odd, divisorCount (N - k ^ 2)

/-- **Key Lemma**: For every integer $t \ge 2$, $S_{\mathrm{odd}}(2^t) \equiv 2 \pmod 4$. -/
theorem S_odd_two_pow_mod_four (t : ℕ) (ht : 2 ≤ t) :
    S_odd (2 ^ t) % 4 = 2 := by
  sorry

/-- **Step-2 recurrence for `c (2 ^ n) mod 4`**: for every $n \ge 2$,
- if $n$ is even, $c(2^{n+2}) \equiv c(2^n) + 2 \pmod 4$;
- if $n$ is odd, $c(2^{n+2}) \equiv c(2^n) \pmod 4$. -/
theorem c_two_pow_add_two_mod_four (n : ℕ) (hn : 2 ≤ n) :
    c (2 ^ (n + 2)) ≡ c (2 ^ n) + (if Even n then 2 else 0) [ZMOD 4] := by
  sorry

/-- **Conjecture 6.12 of Sarmah–Kalita (arXiv:2612.14686v1)** in remainder form. -/
theorem conjecture_6_12_mod_four (n : ℕ) (hn : 2 ≤ n) :
    c (2 ^ n) % 4 = match n % 4 with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | _ => 1 := by
  sorry

/-- **Conjecture 6.12 of Sarmah–Kalita (arXiv:2612.14686v1)** in explicit congruence form. -/
theorem conjecture_6_12 (n : ℕ) (hn : 2 ≤ n) :
    (n % 4 = 0 → c (2 ^ n) ≡ 0 [ZMOD 4]) ∧
    (n % 4 = 1 → c (2 ^ n) ≡ 1 [ZMOD 4]) ∧
    (n % 4 = 2 → c (2 ^ n) ≡ 2 [ZMOD 4]) ∧
    (n % 4 = 3 → c (2 ^ n) ≡ 1 [ZMOD 4]) := by
  sorry

/-- **Periodicity of `c (2 ^ n) mod 4`** (Conjecture 6.12, second statement):
$c(2^{n+4}) \equiv c(2^n) \pmod 4$ for every $n \ge 2$. -/
theorem conjecture_6_12_periodic (n : ℕ) (hn : 2 ≤ n) :
    c (2 ^ (n + 4)) ≡ c (2 ^ n) [ZMOD 4] := by
  sorry

end OverpartitionParityBias
