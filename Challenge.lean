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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic

/-!
# Exact Facility Advantage in the One-Round Discrete Voronoi Game on a Line

Challenge specification for the resolution of Conjecture 1 of Tamal Maharaj,
*The Facility Advantage in the One-Round Discrete Voronoi Game on a Line*,
[arXiv:2609.24936v1](https://arxiv.org/abs/2609.24936) [cs.DS] (21 Sep 2026).

In the one-round discrete Voronoi game on the line $\mathbb{R}$, given a finite multiset
$V \subset \mathbb{R}$ of $n$ voters and positive integers $k, \ell \ge 1$:
- Player $\mathcal{P}$ places a finite set $P \subset \mathbb{R}$ of $k$ facilities.
- Player $\mathcal{Q}$ responds with a finite set $Q \subset \mathbb{R}$ of $\ell$ facilities.
- Each voter $v \in V$ is won by $\mathcal{P}$ iff $\operatorname{dist}(v, P) \le \operatorname{dist}(v, Q)$
  (ties go to $\mathcal{P}$).
- The game value is $\Gamma_{k,\ell}(V) := \max_{|P|=k} \min_{|Q|=\ell} |V[P \succ Q]|$,
  and $\mathcal{P}$ wins iff $\Gamma_{k,\ell}(V) \ge n/2$.
- Definition 1 defines the facility advantage
  $$k^*(\ell) := \min \{ k \ge 1 : \Gamma_{k,\ell}(V) \ge |V|/2 \text{ for every finite multiset } V \subset \mathbb{R} \}.$$

Conjecture 1 of `arXiv:2609.24936v1` conjectured $k^*(\ell) = \ell + 1$ for every $\ell \ge 2$.
We refute Conjecture 1 for every $\ell \ge 3$ and establish the exact formula $k^*(\ell) = 2\ell - 1$
for all $\ell \ge 1$ (under both the paper's multiset/unrestricted model and the distinct-voter,
disjoint-placement variant).
-/

@[expose] public section

namespace DiscreteVoronoiLine

/-- Distance from a voter `v ∈ ℝ` to a nonempty finite set of facilities `X ⊂ ℝ`:
`dist(v, X) := min_{x ∈ X} |v - x|`. -/
def pointDist (v : ℝ) (X : Finset ℝ) (hX : X.Nonempty) : ℝ :=
  X.inf' hX (fun x => |v - x|)

/-- The submultiset `V[P ≻ Q]` of voters won by player `P` (ties go to `P`):
all `v ∈ V` with `dist(v, P) ≤ dist(v, Q)`. -/
noncomputable def votersWonByP (V : Multiset ℝ) (P Q : Finset ℝ)
    (hP : P.Nonempty) (hQ : Q.Nonempty) : Multiset ℝ :=
  open scoped Classical in
  V.filter (fun v => pointDist v P hP ≤ pointDist v Q hQ)

/-- The submultiset `V \ V[P ≻ Q]` of voters strictly won by player `Q`:
all `v ∈ V` with `dist(v, Q) < dist(v, P)`. -/
noncomputable def votersWonByQ (V : Multiset ℝ) (P Q : Finset ℝ)
    (hP : P.Nonempty) (hQ : Q.Nonempty) : Multiset ℝ :=
  open scoped Classical in
  V.filter (fun v => pointDist v Q hQ < pointDist v P hP)

/-- Player `P` wins the `(k, ℓ)` one-round discrete Voronoi game on voter multiset `V`
if there exists a `k`-point placement `P ⊂ ℝ` such that for every `ℓ`-point response
`Q ⊂ ℝ`, `P` keeps at least `|V| / 2` voters. -/
def PlayerPWins (k ℓ : ℕ) (V : Multiset ℝ) : Prop :=
  ∃ P : Finset ℝ, ∃ hP : P.Nonempty, P.card = k ∧
    ∀ Q : Finset ℝ, ∀ hQ : Q.Nonempty, Q.card = ℓ →
      (V.card : ℝ) / 2 ≤ ((votersWonByP V P Q hP hQ).card : ℝ)

/-- Disjoint-placement variant where `Q` must be disjoint from `P` (`Disjoint P Q`). -/
def PlayerPWinsDisjoint (k ℓ : ℕ) (V : Multiset ℝ) : Prop :=
  ∃ P : Finset ℝ, ∃ hP : P.Nonempty, P.card = k ∧
    ∀ Q : Finset ℝ, ∀ hQ : Q.Nonempty, Q.card = ℓ → Disjoint P Q →
      (V.card : ℝ) / 2 ≤ ((votersWonByP V P Q hP hQ).card : ℝ)

/-- The game value `Γ_{k,ℓ}(V) := max_{|P|=k} min_{|Q|=ℓ} |V[P ≻ Q]|`
from Section 1 of arXiv:2609.24936v1. -/
noncomputable def gameValue (k ℓ : ℕ) (V : Multiset ℝ) : ℕ :=
  sSup {m : ℕ | ∃ P : Finset ℝ, ∃ hP : P.Nonempty, P.card = k ∧
    m = sInf {c : ℕ | ∃ Q : Finset ℝ, ∃ hQ : Q.Nonempty, Q.card = ℓ ∧
      c = (votersWonByP V P Q hP hQ).card}}

/-- `UniversalWin k ℓ` holds when `P` wins every finite multiset `V ⊂ ℝ` with `k`
facilities against `ℓ` facilities. -/
def UniversalWin (k ℓ : ℕ) : Prop :=
  ∀ V : Multiset ℝ, PlayerPWins k ℓ V

/-- The facility advantage `k*(ℓ)` (Definition 1 of arXiv:2609.24936v1):
the least `k ≥ 1` such that `P` wins every finite multiset `V ⊂ ℝ` against `ℓ`. -/
noncomputable def facilityAdvantage (ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ UniversalWin k ℓ}

/-- The facility advantage restricted to sets of distinct voters (multiplicity 1)
and disjoint responder placements `P ∩ Q = ∅`. -/
noncomputable def facilityAdvantageDistinctDisjoint (ℓ : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∀ S : Finset ℝ, PlayerPWinsDisjoint k ℓ S.val}

/-- Our unweighted counterexample family `expV m = {2^0, 2^1, ..., 2^(m-1)} ⊂ ℝ`. -/
noncomputable def expV (m : ℕ) : Finset ℝ :=
  (Finset.range m).image (fun r => (2 : ℝ) ^ r)

/-- Exact equivalence between `PlayerPWins k ℓ V` and `Γ_{k,ℓ}(V) ≥ |V| / 2`. -/
theorem playerPWins_iff_gameValue {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (V : Multiset ℝ) :
    PlayerPWins k ℓ V ↔ (V.card : ℝ) / 2 ≤ (gameValue k ℓ V : ℝ) := by sorry

/-- Exact value of the facility advantage on the line for every `ℓ ≥ 1`:
`k*(ℓ) = 2ℓ - 1`. -/
theorem facilityAdvantage_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    facilityAdvantage ℓ = 2 * ℓ - 1 := by sorry

/-- The exact same threshold `2ℓ - 1` holds even when voters are required to be
distinct (all multiplicity 1) and `Q` must be disjoint from `P`. -/
theorem facilityAdvantageDistinctDisjoint_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    facilityAdvantageDistinctDisjoint ℓ = 2 * ℓ - 1 := by sorry

/-- Complete refutation of Conjecture 1 of arXiv:2609.24936v1 (`k*(ℓ) = ℓ + 1` for all `ℓ ≥ 2`):
it fails for every `ℓ ≥ 3`. -/
theorem disproof_maharaj_conjecture1_pointwise (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    facilityAdvantage ℓ ≠ ℓ + 1 := by sorry

/-- Global negation of Conjecture 1 of arXiv:2609.24936v1. -/
theorem disproof_maharaj_conjecture1 :
    ¬ (∀ ℓ : ℕ, 2 ≤ ℓ → facilityAdvantage ℓ = ℓ + 1) := by sorry

/-- Explicit concrete counterexample for `ℓ = 3, k = 4`: on the 43-point unweighted set
`{2^0, 2^1, ..., 2^42}`, player `P` with 4 facilities loses to player `Q` with 3 facilities
(`Γ_{4,3}(V_43) < 43 / 2`, hence `k*(3) = 5 ≠ 4`). -/
theorem concrete_counterexample_ell3 :
    ¬ PlayerPWins 4 3 (expV 43).val ∧
      (gameValue 4 3 (expV 43).val : ℝ) < ((expV 43).val.card : ℝ) / 2 := by sorry

end DiscreteVoronoiLine
