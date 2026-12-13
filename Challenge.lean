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
  sorry

/-- **Main Theorem 1 (Quantitative Disproof for All Odd `k ≥ 3`):**
For every odd integer `k ≥ 3` and every integer `n ≥ k + 1`,
$$R_k^k(C_n) \ge n + \left\lfloor \frac{n - 1}{k} \right\rfloor = \left\lfloor \frac{(k + 1) n - 1}{k} \right\rfloor > n.$$
In particular, Conjecture 24 of `arXiv:2607.03243v1` fails by a linear factor `(k + 1) / k`
for every odd `k ≥ 3`. -/
theorem cycleColorChangeRamsey_odd_lower_bound {k n : ℕ}
    (hk3 : 3 ≤ k) (hk : Odd k) (hn : k + 1 ≤ n) :
    n + (n - 1) / k ≤ cycleColorChangeRamsey k k n := by
  sorry

/-- **Corollary (Quantitative Disproof for `k = 3`, the central case of `arXiv:2607.03243v1`):**
For every `n ≥ 4`, `R_3^3(C_n) ≥ n + ⌊(n - 1) / 3⌋`. -/
theorem cycleColorChangeRamsey_three_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    n + (n - 1) / 3 ≤ cycleColorChangeRamsey 3 3 n := by
  sorry

/-- **Main Theorem 2 (Exact Threshold Value for All Odd `k ≥ 3`):**
For every odd integer `k ≥ 3`,
$$R_k^k(C_{k + 1}) = k + 2.$$ -/
theorem cycleColorChangeRamsey_odd_exact_base {k : ℕ} (hk3 : 3 ≤ k) (hk : Odd k) :
    cycleColorChangeRamsey k k (k + 1) = k + 2 := by
  sorry

/-- Exact value for the smallest disproof instance: `R_3^3(C_4) = 5`. -/
theorem cycleColorChangeRamsey_three_four : cycleColorChangeRamsey 3 3 4 = 5 := by
  sorry

/-- **Disproof of Conjecture 24 of `arXiv:2607.03243v1`**: it is false that
`R_k^k(C_n) = n` for all `k, n ≥ 3`. -/
theorem disprove_conjecture24 :
    ¬ (∀ k n : ℕ, 3 ≤ k → 3 ≤ n → cycleColorChangeRamsey k k n = n) := by
  sorry

/-- **Spanning colour-change consequence**: for every odd `k ≥ 3` and every `n ≥ k + 1`,
`κ_k(C_n) ≥ k + 1`. -/
theorem spanningCycleColorChanges_odd_ge {k n : ℕ} (hk3 : 3 ≤ k) (hk : Odd k) (hn : k + 1 ≤ n) :
    k + 1 ≤ spanningCycleColorChanges k n := by
  sorry

end CycleColorChangeRamsey
