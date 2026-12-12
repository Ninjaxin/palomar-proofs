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
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic

/-!
# Jacobson Conjecture for Right Noetherian Rings (Herstein's 1965 Counterexample)

Complete Lean 4 proof of `Jacobson.jacobson_conjecture_of_right_noetherian`, formalizing
I. N. Herstein's 1965 PNAS counterexample.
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

private lemma odd_den_div_int (n d : ℤ) (hd : Odd d.natAbs) :
    Odd (((n : ℚ) / (d : ℚ)).den) := by
  have hd0 : d ≠ 0 := by
    intro h
    rw [h] at hd
    exact (by decide : ¬ Odd 0) hd
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
  set q : ℚ := (n : ℚ) / (d : ℚ)
  have hmul : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) := by
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (d : ℚ) := hq.symm
    field_simp [hden0, hdq] at h1
    linarith
  have hmul_int : q.num * d = n * (q.den : ℤ) := by exact_mod_cast hmul
  have hdvd : q.den ∣ q.num.natAbs * d.natAbs := by
    rw [← Int.natAbs_mul, hmul_int, Int.natAbs_mul, Int.natAbs_natCast]
    exact dvd_mul_left q.den n.natAbs
  have hdvd_d : q.den ∣ d.natAbs := q.reduced.symm.dvd_of_dvd_mul_left hdvd
  exact hd.of_dvd_nat hdvd_d

/-- The localization $\mathbb{Z}_{(2)}$ realized as the subring of $\mathbb{Q}$ consisting of
rationals with odd reduced denominator. -/
private def Z2 : Subring ℚ where
  carrier := {q : ℚ | Odd q.den}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' {x} hx := by simpa using hx
  add_mem' {x y} hx hy := by
    have hxden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hyden : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    have heq : x + y = (((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
        (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ)) := by
      conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      push_cast
      field_simp [hxden, hyden]
    change Odd (x + y).den
    rw [heq]
    refine odd_den_div_int _ _ ?_
    simpa [Int.natAbs_mul] using hx.mul hy
  mul_mem' {x y} hx hy := by
    have heq : x * y = (((x.num * y.num : ℤ) : ℚ) /
        (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ)) := by
      conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      push_cast
      ring
    change Odd (x * y).den
    rw [heq]
    refine odd_den_div_int _ _ ?_
    simpa [Int.natAbs_mul] using hx.mul hy

private lemma Z2_inv_one_sub_two_mul (a : Z2) :
    ∃ w : Z2, w * (1 - 2 * a) = 1 := by
  set q : ℚ := a.val
  have hden_odd : Odd q.den := a.property
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  set N : ℤ := (q.den : ℤ) - 2 * q.num
  have hN_odd : Odd N.natAbs := by
    rcases hden_odd with ⟨k, hk⟩
    have hmod : N % 2 = 1 := by omega
    have hnat : N.natAbs % 2 = 1 := by omega
    exact Nat.odd_iff.mpr hnat
  have hN0 : (N : ℚ) ≠ 0 := by
    intro h
    have hN' : N = 0 := Int.cast_eq_zero.mp h
    rw [hN'] at hN_odd
    exact (by decide : ¬ Odd 0) hN_odd
  have h1 : (1 - 2 * q) = (N : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    dsimp only [N]
    push_cast
    field_simp [hden0]
  have hw_mem : ((q.den : ℤ) : ℚ) / (N : ℚ) ∈ Z2 := odd_den_div_int (q.den : ℤ) N hN_odd
  refine ⟨⟨((q.den : ℤ) : ℚ) / (N : ℚ), hw_mem⟩, ?_⟩
  apply Subtype.ext
  change (((q.den : ℤ) : ℚ) / (N : ℚ)) * (1 - 2 * q) = 1
  rw [h1]
  push_cast
  field_simp [hden0, hN0]

private lemma Z2_div_of_v2_le {x y : Z2} (hx : x ≠ 0)
    (hle : x.val.num.natAbs.factorization 2 ≤ y.val.num.natAbs.factorization 2) :
    ∃ q : Z2, x * q = y := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  have hxval : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hxnum0 : x.val.num ≠ 0 := fun h => hxval (Rat.num_eq_zero.mp h)
  have hxabs0 : x.val.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hxnum0
  set vx := x.val.num.natAbs.factorization 2
  set vy := y.val.num.natAbs.factorization 2
  set mx := x.val.num.natAbs / 2 ^ vx
  set my := y.val.num.natAbs / 2 ^ vy
  have hmx_eq : 2 ^ vx * mx = x.val.num.natAbs :=
    Nat.ordProj_mul_ordCompl_eq_self x.val.num.natAbs 2
  have hmy_eq : 2 ^ vy * my = y.val.num.natAbs :=
    Nat.ordProj_mul_ordCompl_eq_self y.val.num.natAbs 2
  have h2x_dvd_abs : 2 ^ vx ∣ x.val.num.natAbs := ⟨mx, hmx_eq.symm⟩
  have h2y_dvd_abs : 2 ^ vx ∣ y.val.num.natAbs :=
    dvd_trans (Nat.pow_dvd_pow 2 hle) ⟨my, hmy_eq.symm⟩
  have h2x_dvd_x : ((2 ^ vx : ℕ) : ℤ) ∣ x.val.num := Int.natCast_dvd.mpr h2x_dvd_abs
  have h2x_dvd_y : ((2 ^ vx : ℕ) : ℤ) ∣ y.val.num := Int.natCast_dvd.mpr h2y_dvd_abs
  rcases h2x_dvd_x with ⟨ax, hax⟩
  rcases h2x_dvd_y with ⟨ay, hay⟩
  have hax_abs : ax.natAbs = mx := by
    have h1 : 2 ^ vx * ax.natAbs = 2 ^ vx * mx := by
      calc 2 ^ vx * ax.natAbs
          = (((2 ^ vx : ℕ) : ℤ) * ax).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ = x.val.num.natAbs := by rw [← hax]
        _ = 2 ^ vx * mx := hmx_eq.symm
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  have hax_odd : Odd ax.natAbs := by
    rw [hax_abs]
    have hnot : ¬ 2 ∣ mx := Nat.not_dvd_ordCompl Nat.prime_two hxabs0
    exact Nat.odd_iff.mpr (by omega)
  set dx : ℕ := x.val.den
  set dy : ℕ := y.val.den
  have hq_mem : ((ay * (dx : ℤ) : ℤ) : ℚ) / ((ax * (dy : ℤ) : ℤ) : ℚ) ∈ Z2 := by
    refine odd_den_div_int _ _ ?_
    simpa [Int.natAbs_mul] using hax_odd.mul y.property
  refine ⟨⟨_, hq_mem⟩, ?_⟩
  apply Subtype.ext
  change x.val * (((ay * (dx : ℤ) : ℤ) : ℚ) / ((ax * (dy : ℤ) : ℤ) : ℚ)) = y.val
  have hxden0 : (dx : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.val.den_nz
  have hyden0 : (dy : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.val.den_nz
  have hax0 : (ax : ℚ) ≠ 0 := by
    intro h
    have : ax = 0 := Int.cast_eq_zero.mp h
    rw [this] at hax_odd
    exact (by decide : ¬ Odd 0) hax_odd
  have hx_eq : x.val = (((2 ^ vx : ℕ) : ℚ) * (ax : ℚ)) / (dx : ℚ) := by
    have h := (Rat.num_div_den x.val).symm
    rw [hax] at h
    simpa [dx] using h
  have hy_eq : y.val = (((2 ^ vx : ℕ) : ℚ) * (ay : ℚ)) / (dy : ℚ) := by
    have h := (Rat.num_div_den y.val).symm
    rw [hay] at h
    simpa [dy] using h
  rw [hx_eq, hy_eq]
  push_cast
  field_simp [hxden0, hyden0, hax0]

/-- Herstein's 1965 counterexample ring
$\begin{pmatrix} \mathbb{Z}_{(2)} & \mathbb{Q} \\ 0 & \mathbb{Q} \end{pmatrix}$. -/
private structure HersteinRing where
  a : Z2
  b : ℚ
  c : ℚ

private lemma HersteinRing.mk_eq {x y : HersteinRing}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; congr

private instance : Ring HersteinRing where
  zero := ⟨0, 0, 0⟩
  one := ⟨1, 0, 1⟩
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
  neg x := ⟨-x.a, -x.b, -x.c⟩
  sub x y := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
  mul x y := ⟨x.a * y.a, x.a.val * y.b + x.b * y.c, x.c * y.c⟩
  nsmul n x := ⟨n • x.a, n • x.b, n • x.c⟩
  zsmul n x := ⟨n • x.a, n • x.b, n • x.c⟩
  add_assoc x y z := HersteinRing.mk_eq (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := HersteinRing.mk_eq (zero_add _) (zero_add _) (zero_add _)
  add_zero x := HersteinRing.mk_eq (add_zero _) (add_zero _) (add_zero _)
  add_comm x y := HersteinRing.mk_eq (add_comm _ _) (add_comm _ _) (add_comm _ _)
  nsmul_zero x := HersteinRing.mk_eq (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := HersteinRing.mk_eq (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := HersteinRing.mk_eq (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := HersteinRing.mk_eq (SubNegMonoid.zsmul_succ' n x.a)
    (SubNegMonoid.zsmul_succ' n x.b) (SubNegMonoid.zsmul_succ' n x.c)
  zsmul_neg' n x := HersteinRing.mk_eq (SubNegMonoid.zsmul_neg' n x.a)
    (SubNegMonoid.zsmul_neg' n x.b) (SubNegMonoid.zsmul_neg' n x.c)
  neg_add_cancel x :=
    HersteinRing.mk_eq (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y :=
    HersteinRing.mk_eq (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc x y z := HersteinRing.mk_eq (mul_assoc _ _ _)
    (show (x.a.val * y.a.val) * z.b + (x.a.val * y.b + x.b * y.c) * z.c =
      x.a.val * (y.a.val * z.b + y.b * z.c) + x.b * (y.c * z.c) by ring)
    (mul_assoc _ _ _)
  one_mul x := HersteinRing.mk_eq (one_mul _)
    (show (1 : ℚ) * x.b + 0 * x.c = x.b by ring) (one_mul _)
  mul_one x := HersteinRing.mk_eq (mul_one _)
    (show x.a.val * 0 + x.b * 1 = x.b by ring) (mul_one _)
  left_distrib x y z := HersteinRing.mk_eq (left_distrib _ _ _)
    (show x.a.val * (y.b + z.b) + x.b * (y.c + z.c) =
      (x.a.val * y.b + x.b * y.c) + (x.a.val * z.b + x.b * z.c) by ring)
    (left_distrib _ _ _)
  right_distrib x y z := HersteinRing.mk_eq (right_distrib _ _ _)
    (show (x.a.val + y.a.val) * z.b + (x.b + y.b) * z.c =
      (x.a.val * z.b + x.b * z.c) + (y.a.val * z.b + y.b * z.c) by ring)
    (right_distrib _ _ _)
  zero_mul x := HersteinRing.mk_eq (zero_mul _)
    (show (0 : ℚ) * x.b + 0 * x.c = 0 by ring) (zero_mul _)
  mul_zero x := HersteinRing.mk_eq (mul_zero _)
    (show x.a.val * 0 + x.b * 0 = 0 by ring) (mul_zero _)

private instance : IsRightNoetherianRing HersteinRing := by
  open scoped Classical in
  refine IsNoetherian.mk fun I => ?_
  have hxc_ex : ∃ xc ∈ I, ∀ y ∈ I, ∃ r : HersteinRing, (y - xc * r).c = 0 := by
    by_cases h : ∃ x ∈ I, x.c ≠ 0
    · rcases h with ⟨xc, hxcI, hxc0⟩
      refine ⟨xc, hxcI, fun y _ => ⟨⟨0, 0, y.c / xc.c⟩, ?_⟩⟩
      change y.c - xc.c * (y.c / xc.c) = 0
      field_simp [hxc0]
      ring
    · push Not at h
      refine ⟨0, I.zero_mem, fun y hy => ⟨0, ?_⟩⟩
      rw [mul_zero, sub_zero]
      exact h y hy
  rcases hxc_ex with ⟨xc, hxcI, hxc⟩
  have hxa_ex : ∃ xa ∈ I, xa.c = 0 ∧
      ∀ y ∈ I, y.c = 0 → ∃ r : HersteinRing, (y - xa * r).a = 0 ∧ (y - xa * r).c = 0 := by
    by_cases h : ∃ v : ℕ, ∃ x ∈ I, x.c = 0 ∧ x.a ≠ 0 ∧ x.a.val.num.natAbs.factorization 2 = v
    · obtain ⟨xa, hxaI, hxac, hxa0, hxav⟩ := Nat.find_spec h
      refine ⟨xa, hxaI, hxac, fun y hyI hyc => ?_⟩
      by_cases hya : y.a = 0
      · exact ⟨0, by rw [mul_zero, sub_zero]; exact hya, by rw [mul_zero, sub_zero]; exact hyc⟩
      · have hle : xa.a.val.num.natAbs.factorization 2 ≤ y.a.val.num.natAbs.factorization 2 := by
          rw [hxav]
          exact Nat.find_min' h ⟨y, hyI, hyc, hya, rfl⟩
        obtain ⟨q, hq⟩ := Z2_div_of_v2_le hxa0 hle
        refine ⟨⟨q, 0, 0⟩, ?_, ?_⟩
        · change y.a - xa.a * q = 0
          rw [hq, sub_self]
        · change y.c - xa.c * 0 = 0
          rw [hyc, mul_zero, sub_zero]
    · refine ⟨0, I.zero_mem, rfl, fun y hyI hyc => ⟨0, ?_, ?_⟩⟩
      · rw [mul_zero, sub_zero]
        by_contra hya
        exact h ⟨y.a.val.num.natAbs.factorization 2, y, hyI, hyc, hya, rfl⟩
      · rw [mul_zero, sub_zero]; exact hyc
  rcases hxa_ex with ⟨xa, hxaI, _, hxa⟩
  have hxb_ex : ∃ xb ∈ I, xb.a = 0 ∧ xb.c = 0 ∧
      ∀ y ∈ I, y.a = 0 → y.c = 0 → ∃ r : HersteinRing, xb * r = y := by
    by_cases h : ∃ x ∈ I, x.a = 0 ∧ x.c = 0 ∧ x.b ≠ 0
    · rcases h with ⟨xb, hxbI, hxba, hxbc, hxbb⟩
      refine ⟨xb, hxbI, hxba, hxbc, fun y _ hya hyc => ⟨⟨0, 0, y.b / xb.b⟩, ?_⟩⟩
      refine HersteinRing.mk_eq ?_ ?_ ?_
      · change xb.a * 0 = y.a; rw [hxba, hya, mul_zero]
      · change xb.a.val * 0 + xb.b * (y.b / xb.b) = y.b
        have hxba0 : xb.a.val = 0 := congrArg Subtype.val hxba
        rw [hxba0]
        field_simp [hxbb]
        ring
      · change xb.c * (y.b / xb.b) = y.c; rw [hxbc, hyc, zero_mul]
    · push Not at h
      refine ⟨0, I.zero_mem, rfl, rfl, fun y hyI hya hyc => ⟨0, ?_⟩⟩
      rw [mul_zero]
      exact HersteinRing.mk_eq hya.symm (h y hyI hya hyc).symm hyc.symm
  rcases hxb_ex with ⟨xb, hxbI, _, _, hxb⟩
  refine ⟨{xc, xa, xb}, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro y hy
    obtain ⟨rc, hrc⟩ := hxc y hy
    have hxc_rc_mem : xc * rc ∈ I := I.smul_mem (MulOpposite.op rc) hxcI
    set y1 := y - xc * rc
    have hy1I : y1 ∈ I := I.sub_mem hy hxc_rc_mem
    obtain ⟨ra, hra_a, hra_c⟩ := hxa y1 hy1I hrc
    have hxa_ra_mem : xa * ra ∈ I := I.smul_mem (MulOpposite.op ra) hxaI
    set y2 := y1 - xa * ra
    have hy2I : y2 ∈ I := I.sub_mem hy1I hxa_ra_mem
    obtain ⟨rb, hrb⟩ := hxb y2 hy2I hra_a hra_c
    have hdecomp : y = MulOpposite.op rc • xc + MulOpposite.op ra • xa + MulOpposite.op rb • xb := by
      change y = xc * rc + xa * ra + xb * rb
      rw [hrb]
      dsimp only [y2, y1]
      abel
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private lemma mem_jacobson_herstein {x : HersteinRing} (ha : ∃ z : Z2, x.a = 2 * z)
    (hc : x.c = 0) : x ∈ Ring.jacobson HersteinRing := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro M hM
  by_contra hxM
  have h1 : (1 : HersteinRing) ∈ M ⊔ Ideal.span {x} :=
    (Ideal.isMaximal_iff.mp hM).2 (M ⊔ Ideal.span {x}) x le_sup_left hxM
      (Submodule.mem_sup_right (Ideal.subset_span rfl))
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨m, hmM, s, hs, hms⟩
  rw [Ideal.mem_span_singleton'] at hs
  rcases hs with ⟨r, rfl⟩
  have hm_eq : m = 1 - r * x := by
    calc m = (m + r * x) - r * x := by abel
      _ = 1 - r * x := by rw [hms]
  rcases ha with ⟨z, hz⟩
  have hma : m.a = 1 - 2 * (r.a * z) := by
    have : m.a = 1 - r.a * x.a := congrArg HersteinRing.a hm_eq
    rw [this, hz]; ring
  have hmc : m.c = 1 := by
    have : m.c = 1 - r.c * x.c := congrArg HersteinRing.c hm_eq
    rw [this, hc]; ring
  obtain ⟨w, hw⟩ := Z2_inv_one_sub_two_mul (r.a * z)
  set v : HersteinRing := ⟨w, -(w.val * m.b), 1⟩
  have hvm : v * m = 1 := by
    refine HersteinRing.mk_eq ?_ ?_ ?_
    · change w * m.a = 1; rw [hma]; exact hw
    · change w.val * m.b + (-(w.val * m.b)) * m.c = 0; rw [hmc]; ring
    · change 1 * m.c = 1; rw [hmc]; ring
  have h1M : (1 : HersteinRing) ∈ M := by
    rw [← hvm]
    exact Ideal.mul_mem_left M v hmM
  exact (Ideal.isMaximal_iff.mp hM).1 h1M

/-- Originally, on page 200 of [Ja1956], Jacobson asked if the Jacobson conjecture holds for all right
Noetherian rings. However in [He1965] Herstein constructs a right Noetherian ring for which the
Jacobson conjecture does not hold. -/
theorem jacobson_conjecture_of_right_noetherian :
    ¬ ∀ (R : Type) [Ring R] [IsRightNoetherianRing R], JacobsonConjectureFor R := by
  intro hall
  have hH : JacobsonConjectureFor HersteinRing := hall HersteinRing
  unfold JacobsonConjectureFor at hH
  set e2 : HersteinRing := ⟨2, 0, 0⟩
  have he2_mem : e2 ∈ Ring.jacobson HersteinRing :=
    mem_jacobson_herstein ⟨1, by simp [e2]⟩ rfl
  have he2_pow : ∀ k : ℕ, e2 ^ k = ⟨2 ^ k, 0, if k = 0 then 1 else 0⟩ := by
    intro k
    induction k with
    | zero =>
      exact HersteinRing.mk_eq (by simp; rfl) rfl rfl
    | succ k ih =>
      rw [pow_succ, ih]
      refine HersteinRing.mk_eq ?_ ?_ ?_
      · change (2 : Z2) ^ k * 2 = 2 ^ (k + 1); ring
      · change ((2 : Z2) ^ k).val * 0 + 0 * 0 = 0; ring
      · change (if k = 0 then (1 : ℚ) else 0) * 0 = if k + 1 = 0 then 1 else 0; simp
  set x : HersteinRing := ⟨0, 1, 0⟩
  have hx_mem : x ∈ ⨅ n : ℕ, Ring.jacobson HersteinRing ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    cases n with
    | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ k =>
      set bk : HersteinRing := ⟨0, ((2 : ℚ) ^ k)⁻¹, 0⟩
      have hbk_mem : bk ∈ Ring.jacobson HersteinRing :=
        mem_jacobson_herstein ⟨0, by simp [bk]⟩ rfl
      have hprod : e2 ^ k * bk = x := by
        rw [he2_pow k]
        refine HersteinRing.mk_eq ?_ ?_ ?_
        · change (2 : Z2) ^ k * 0 = 0; ring
        · change ((2 : Z2) ^ k).val * ((2 : ℚ) ^ k)⁻¹ + 0 * 0 = 1
          have h2k : ((2 : Z2) ^ k).val = (2 : ℚ) ^ k := by
            rw [Subring.coe_pow]; rfl
          rw [h2k, mul_inv_cancel₀ (by positivity)]
          ring
        · change (if k = 0 then (1 : ℚ) else 0) * 0 = 0; ring
      rw [Submodule.pow_succ, ← hprod]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow he2_mem k) hbk_mem
  rw [hH] at hx_mem
  have hx0 : x = 0 := Ideal.mem_bot.mp hx_mem
  have h10 : (1 : ℚ) = 0 := congrArg HersteinRing.b hx0
  norm_num at h10

end Jacobson
