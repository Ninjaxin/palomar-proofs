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

public import Mathlib.Algebra.Module.Opposite
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Jacobson Conjecture for Right Noetherian Rings (Herstein's 1965 Counterexample)

Statement file (`Challenge.lean`) copied verbatim from `google-deepmind/formal-conjectures`,
`FormalConjectures/Wikipedia/Jacobson.lean` and `FormalConjecturesForMathlib/RingTheory/Noetherian/Defs.lean`.

*References:*
- [He1965]: Herstein, I. N. (1965), "A counterexample in Noetherian rings",
  Proc. Natl. Acad. Sci. U.S.A. 54 (4): 1036–1037.
- [Ja1956]: Jacobson, N. (1956), *Structure of Rings*, AMS Colloquium Publications Vol. 37, p. 200.
-/

@[expose] public section

open Ring

universe u

/-- A semiring is right Noetherian if it is Noetherian as a right module over itself. -/
abbrev IsRightNoetherianRing (R : Type u) [Semiring R] : Prop :=
  IsNoetherian Rᵐᵒᵖ R

namespace Jacobson

/-- The Jacobson conjecture for a ring $R$: the infimum of the powers of the Jacobson radical
$J$ is the zero ideal. -/
def JacobsonConjectureFor (R : Type u) [Ring R] : Prop :=
  ⨅ n : ℕ, jacobson R ^ n = 0

/-- Originally, on page 200 of [Ja1956], Jacobson asked if the Jacobson conjecture holds for all right
Noetherian rings. However in [He1965] Herstein constructs a right Noetherian ring for which the
Jacobson conjecture does not hold. -/
theorem jacobson_conjecture_of_right_noetherian :
    ¬ ∀ (R : Type) [Ring R] [IsRightNoetherianRing R], JacobsonConjectureFor R := by
  sorry

end Jacobson
