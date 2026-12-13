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

Let $d(m)$ denote the number of positive divisors of $m$, and for $N \ge 1$ define the
auxiliary counting function
$$c(N) = \sum_{k=1}^{\lfloor \sqrt{N - 1} \rfloor} (-1)^k \, d(N - k^2)$$
from Section 6 of B. K. Sarmah and G. Kalita,
*Higher 2-adic Congruences for the parity bias of missing Integers in Overpartitions*,
[arXiv:2612.14686v1](https://arxiv.org/abs/2612.14686) (Dec 2026).

We prove Conjecture 6.12 unconditionally for all $n \ge 2$:
$$c(2^n) \equiv \begin{cases}
  0 \pmod 4 & \text{if } n \equiv 0 \pmod 4, \\
  1 \pmod 4 & \text{if } n \equiv 1 \pmod 4, \\
  2 \pmod 4 & \text{if } n \equiv 2 \pmod 4, \\
  1 \pmod 4 & \text{if } n \equiv 3 \pmod 4,
\end{cases}$$
and in particular $c(2^{n+4}) \equiv c(2^n) \pmod 4$ for every $n \ge 2$.

## Proof overview

1. **Exact combinatorial identity for $S_{\text{odd}}(4M)$.**
   Let $S_{\text{odd}}(N) = \sum_{\substack{1 \le k \le \lfloor\sqrt{N-1}\rfloor \\ k \text{ odd}}} d(N - k^2)$.
   For $N = 4M$, pairing divisors $(a, b) \leftrightarrow (b, a)$ has no fixed points (since
   $w^2 + a^2 \equiv 4M$ with $w$ odd is impossible modulo $4$), giving $S_{\text{odd}}(4M) = 2 |\mathcal{Y}(M)|$,
   where $\mathcal{Y}(M) = \{(w, a, b) \in \mathbb{Z}_{>0}^3 : w \text{ odd},\ a < b,\ w^2 + ab = 4M\}$.
   Writing $a = 2U - v$, $b = 2U + v$ with $v$ odd and $v < 2U$, the equation becomes
   $w^2 + 4U^2 = 4M + v^2$. Splitting by $w = v$, $w > v$, and $w < v$, and applying explicit
   piecewise linear bijections on the $w > v$ and $w < v$ pieces, we establish the exact identity
   $$|\mathcal{Y}(M)| = |\mathcal{W}_{\mathrm{eq}}(M)| + |\mathcal{F}(M)| + 2|\mathcal{A}_1(M)| + 2|\mathcal{A}_2(M)|,$$
   where $\mathcal{W}_{\mathrm{eq}}(M)$ has cardinality $\sqrt{M}$ when $M$ is a square and $0$
   otherwise, and $\mathcal{F}(M) = \{(e, f) : e \text{ odd},\ f \text{ even},\ 1 \le e < f,\ ef = M\}$.
2. **Specialization to $M = 2^{t-2}$ ($t \ge 2$).**
   For $t = 2$ ($M = 1$), $|\mathcal{W}_{\mathrm{eq}}(1)| = 1$ and $|\mathcal{F}(1)| = 0$.
   For $t \ge 3$ ($M = 2^{t-2}$ even), $|\mathcal{W}_{\mathrm{eq}}(M)|$ is even and
   $\mathcal{F}(M) = \{(1, 2^{t-2})\}$ has cardinality $1$. Hence $|\mathcal{Y}(2^{t-2})|$ is odd
   and $S_{\text{odd}}(2^t) \equiv 2 \pmod 4$ for every $t \ge 2$.
3. **Step-2 recurrence for $c(2^n) \pmod 4$.**
   Splitting $c(2^{n+2})$ into odd and even $k$ and using $d(4m) = d(m) + 2\,d(m_{\mathrm{odd}})$
   shows that for $n \ge 2$:
   - if $n$ is even, $c(2^{n+2}) \equiv c(2^n) + 2 \pmod 4$;
   - if $n$ is odd, $c(2^{n+2}) \equiv c(2^n) \pmod 4$.
   Induction from $c(4) = -2$ and $c(8) = 1$ completes the proof of Conjecture 6.12.
-/

@[expose] public section

namespace OverpartitionParityBias

/-! ### Basic definitions -/

/-- The number of positive divisors $d(m)$ of a natural number $m$. -/
def divisorCount (m : ℕ) : ℕ := (Nat.divisors m).card

/-- The auxiliary alternating divisor-square sum $c(N) = \sum_{k=1}^{\lfloor\sqrt{N-1}\rfloor} (-1)^k d(N - k^2)$
from Sarmah–Kalita (arXiv:2612.14686v1, Section 6). -/
def c (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 (Nat.sqrt (N - 1)), (-1 : ℤ) ^ k * (divisorCount (N - k ^ 2) : ℤ)

/-- The odd-index divisor-square sum $S_{\mathrm{odd}}(N) = \sum_{\substack{1 \le k \le \lfloor\sqrt{N-1}\rfloor \\ k\text{ odd}}} d(N - k^2)$. -/
def S_odd (N : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 (Nat.sqrt (N - 1))).filter Odd, divisorCount (N - k ^ 2)

/-! ### Part 1: Combinatorial sets and the exact identity for `S_odd (4 * M)` -/

/-- Triples $(w, a, b)$ of positive integers with $w$ odd and $w^2 + ab = 4M$. -/
def XSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 (4 * M)) ×ˢ (Finset.Icc 1 (4 * M)) ×ˢ (Finset.Icc 1 (4 * M))).filter
    fun p => Odd p.1 ∧ p.1 ^ 2 + p.2.1 * p.2.2 = 4 * M

/-- Triples $(w, a, b) \in \mathcal{X}(M)$ with $a < b$. -/
def YSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (XSet M).filter fun p => p.2.1 < p.2.2

/-- Triples $(w, U, v)$ with $w, v$ odd, $v < 2U$, and $w^2 + 4U^2 = 4M + v^2$. -/
def WSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 (2 * M)) ×ˢ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 (2 * M))).filter
    fun p => Odd p.1 ∧ Odd p.2.2 ∧ p.2.2 < 2 * p.2.1 ∧
      p.1 ^ 2 + 4 * p.2.1 ^ 2 = 4 * M + p.2.2 ^ 2

/-- Elements of $\mathcal{W}(M)$ with $w = v$. -/
def WeqSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) := (WSet M).filter fun p => p.1 = p.2.2

/-- Elements of $\mathcal{W}(M)$ with $v < w$. -/
def WgtSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) := (WSet M).filter fun p => p.2.2 < p.1

/-- Elements of $\mathcal{W}(M)$ with $w < v$. -/
def WltSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) := (WSet M).filter fun p => p.1 < p.2.2

/-- Triples $(U, E, O)$ of positive integers with $E$ even, $O$ odd, and $U^2 + EO = M$. -/
def ASet (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
    fun p => Even p.2.1 ∧ Odd p.2.2 ∧ p.1 ^ 2 + p.2.1 * p.2.2 = M

/-- Elements $(U, E, O) \in \mathcal{A}(M)$ with $O < 2U + E$ and $E < 2U + O$. -/
def A1Set (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ASet M).filter fun p => p.2.2 < 2 * p.1 + p.2.1 ∧ p.2.1 < 2 * p.1 + p.2.2

/-- Elements $(U, E, O) \in \mathcal{A}(M)$ with $2U + O < E$. -/
def A2Set (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ASet M).filter fun p => 2 * p.1 + p.2.2 < p.2.1

/-- Elements $(U, E, O) \in \mathcal{A}(M)$ with $O < 2U + E$. -/
def BSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ASet M).filter fun p => p.2.2 < 2 * p.1 + p.2.1

/-- Triples $(V, E, P)$ of positive integers with $E$ even, $P$ odd, $V^2 = M + EP$, and $E + P < 2V$. -/
def CSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 (2 * M)) ×ˢ (Finset.Icc 1 (2 * M))).filter
    fun p => Even p.2.1 ∧ Odd p.2.2 ∧ p.1 ^ 2 = M + p.2.1 * p.2.2 ∧ p.2.1 + p.2.2 < 2 * p.1

/-- Elements of $\mathcal{C}(M)$ with $E < V$. -/
def CgtSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) := (CSet M).filter fun p => p.2.1 < p.1

/-- Elements of $\mathcal{C}(M)$ with $V = E$. -/
def CeqSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) := (CSet M).filter fun p => p.1 = p.2.1

/-- Elements of $\mathcal{C}(M)$ with $V < E$. -/
def CltSet (M : ℕ) : Finset (ℕ × ℕ × ℕ) := (CSet M).filter fun p => p.1 < p.2.1

/-- Pairs $(e, f)$ with $e$ odd, $f$ even, $1 \le e < f$, and $ef = M$. -/
def FSet (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
    fun p => Odd p.1 ∧ Even p.2 ∧ p.1 < p.2 ∧ p.1 * p.2 = M

/-! ### Helper arithmetic lemmas -/

private lemma mem_Icc_sqrt_iff {N k : ℕ} (hN : 1 ≤ N) :
    k ∈ Finset.Icc 1 (Nat.sqrt (N - 1)) ↔ 1 ≤ k ∧ k ^ 2 < N := by
  simp only [Finset.mem_Icc, Nat.le_sqrt, sq]
  omega

private lemma sq_mod_four_of_odd {w : ℕ} (hw : Odd w) : w ^ 2 % 4 = 1 := by
  rcases hw with ⟨m, rfl⟩
  have h : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
  omega

private lemma ne_of_odd_sq_add_mul {M w a b : ℕ} (hw : Odd w)
    (heq : w ^ 2 + a * b = 4 * M) : a ≠ b := by
  intro hab
  subst hab
  have h1 : w ^ 2 % 4 = 1 := sq_mod_four_of_odd hw
  have h2 : (a * a) % 4 = 0 ∨ (a * a) % 4 = 1 := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      have : (k + k) * (k + k) = 4 * (k * k) := by ring
      omega
    · right
      have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by ring
      omega
  omega

private lemma odd_and_sum_dvd_four_of_XSet {M w a b : ℕ} (hw : Odd w)
    (heq : w ^ 2 + a * b = 4 * M) :
    Odd a ∧ Odd b ∧ 4 ∣ (a + b) ∧ (a + b) % 4 = 0 ∧ (b - a) % 2 = 0 := by
  have h1 : w ^ 2 % 4 = 1 := sq_mod_four_of_odd hw
  have hab : (a * b) % 4 = 3 := by omega
  have ha_mod : a % 4 = 1 ∨ a % 4 = 3 := by
    have : a * b % 4 = (a % 4 * (b % 4)) % 4 := Nat.mul_mod a b 4
    have h4a : a % 4 < 4 := Nat.mod_lt a (by decide)
    have h4b : b % 4 < 4 := Nat.mod_lt b (by decide)
    interval_cases (a % 4) <;> interval_cases (b % 4) <;> omega
  have hb_mod : (a % 4 = 1 ∧ b % 4 = 3) ∨ (a % 4 = 3 ∧ b % 4 = 1) := by
    have : a * b % 4 = (a % 4 * (b % 4)) % 4 := Nat.mul_mod a b 4
    have h4b : b % 4 < 4 := Nat.mod_lt b (by decide)
    rcases ha_mod with h | h <;> interval_cases (b % 4) <;> omega
  rcases hb_mod with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩, ⟨(a + b) / 4, by omega⟩, by omega, by omega⟩
  · refine ⟨⟨a / 2, by omega⟩, ⟨b / 2, by omega⟩, ⟨(a + b) / 4, by omega⟩, by omega, by omega⟩

private lemma odd_diff_div_two_of_XSet {M w a b : ℕ} (hw : Odd w)
    (heq : w ^ 2 + a * b = 4 * M) (hab : a < b) :
    Odd ((b - a) / 2) := by
  have h1 : w ^ 2 % 4 = 1 := sq_mod_four_of_odd hw
  have hm : (a * b) % 4 = 3 := by omega
  have hmul : (a % 4 * (b % 4)) % 4 = 3 := by rw [← Nat.mul_mod]; exact hm
  have h4a : a % 4 < 4 := Nat.mod_lt a (by decide)
  have h4b : b % 4 < 4 := Nat.mod_lt b (by decide)
  have hcases : (a % 4 = 1 ∧ b % 4 = 3) ∨ (a % 4 = 3 ∧ b % 4 = 1) := by
    rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with ha | ha | ha | ha <;>
    rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with hb | hb | hb | hb <;>
    rw [ha, hb] at hmul <;> omega
  have hdiff : (b - a) % 4 = 2 := by
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  exact ⟨(b - a) / 4, by omega⟩

private lemma bounds_of_C_eq {M V E P : ℕ} (hV : 1 ≤ V) (hE : 1 ≤ E) (hP : 1 ≤ P)
    (heq : V ^ 2 = M + E * P) (hlt : E + P < 2 * V) :
    V ≤ M ∧ E ≤ 2 * M ∧ P ≤ 2 * M := by
  have h1 : 4 * E * P ≤ (E + P) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((E : ℤ) - P)]
  have h2 : (E + P) ^ 2 ≤ (2 * V - 1) ^ 2 := by
    have : E + P ≤ 2 * V - 1 := by omega
    nlinarith
  have h3 : (2 * V - 1) ^ 2 + 4 * V = 4 * V ^ 2 + 1 := by
    zify [show 1 ≤ 2 * V by omega]
    ring
  have hVM : V ≤ M := by nlinarith
  refine ⟨hVM, by omega, by omega⟩

/-! ### Step 1: `S_odd (4 * M) = (XSet M).card` and `(XSet M).card = 2 * (YSet M).card` -/

lemma S_odd_four_mul_eq_card_XSet (M : ℕ) (hM : 1 ≤ M) :
    S_odd (4 * M) = (XSet M).card := by
  unfold S_odd divisorCount
  have hcard :
      (XSet M).card =
        ∑ w ∈ (Finset.Icc 1 (Nat.sqrt (4 * M - 1))).filter Odd,
          ((XSet M).filter fun p => p.1 = w).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨w, a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, XSet, Finset.mem_product,
        Finset.mem_Icc, mem_Icc_sqrt_iff (show 1 ≤ 4 * M by omega)]
      constructor
      · rintro ⟨⟨⟨hw1, _⟩, ⟨ha1, _⟩, ⟨hb1, _⟩⟩, hwodd, heq⟩
        refine ⟨w, ⟨⟨hw1, by nlinarith⟩, hwodd⟩, ⟨⟨⟨hw1, by nlinarith⟩, ⟨ha1, by nlinarith⟩,
          ⟨hb1, by nlinarith⟩⟩, hwodd, heq⟩, rfl⟩
      · rintro ⟨w', _, hmem, rfl⟩
        exact hmem
    · intro x _ y _ hxy
      exact Finset.disjoint_left.2 fun p hp1 hp2 =>
        hxy ((Finset.mem_filter.1 hp1).2.symm.trans (Finset.mem_filter.1 hp2).2)
  rw [hcard]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' := Finset.mem_filter.1 hw
  have hw_bounds := (mem_Icc_sqrt_iff (show 1 ≤ 4 * M by omega)).1 hw'.1
  have hpos : 0 < 4 * M - w ^ 2 := by omega
  refine Finset.card_bij (fun a _ => (w, a, (4 * M - w ^ 2) / a)) ?_ ?_ ?_
  · intro a ha
    have ha_dvd : a ∣ 4 * M - w ^ 2 := (Nat.mem_divisors.1 ha).1
    have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd hpos
    have hmul : a * ((4 * M - w ^ 2) / a) = 4 * M - w ^ 2 := Nat.mul_div_cancel' ha_dvd
    have hb_pos : 1 ≤ (4 * M - w ^ 2) / a := by nlinarith
    have hprod_le : a * ((4 * M - w ^ 2) / a) ≤ 4 * M := by omega
    simp only [Finset.mem_filter, XSet, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨⟨hw_bounds.1, by nlinarith⟩, ⟨ha_pos, by nlinarith⟩, ⟨hb_pos, by nlinarith⟩⟩,
      hw'.2, by omega⟩, trivial⟩
  · intro a₁ _ a₂ _ h
    exact (Prod.mk.inj (Prod.mk.inj h).2).1
  · intro ⟨w', a, b⟩ h
    simp only [Finset.mem_filter, XSet, Finset.mem_product, Finset.mem_Icc] at h
    rcases h with ⟨⟨⟨_, ⟨ha1, _⟩, ⟨hb1, _⟩⟩, _, heq⟩, rfl⟩
    refine ⟨a, Nat.mem_divisors.2 ⟨⟨b, by omega⟩, by omega⟩, ?_⟩
    have hb_eq : (4 * M - w' ^ 2) / a = b := by
      have : 4 * M - w' ^ 2 = a * b := by omega
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    simp [hb_eq]

lemma card_XSet_eq_two_mul_card_YSet (M : ℕ) :
    (XSet M).card = 2 * (YSet M).card := by
  let Ygt : Finset (ℕ × ℕ × ℕ) := (XSet M).filter fun p => p.2.2 < p.2.1
  have hdisj : Disjoint (YSet M) Ygt := by
    refine Finset.disjoint_left.2 fun p hp1 hp2 => ?_
    have h1 := (Finset.mem_filter.1 hp1).2
    have h2 := (Finset.mem_filter.1 hp2).2
    omega
  have hunion : YSet M ∪ Ygt = XSet M := by
    ext ⟨w, a, b⟩
    simp only [YSet, Ygt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hx := (Finset.mem_filter.1 h).2
      have hne : a ≠ b := ne_of_odd_sq_add_mul hx.1 hx.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hbij : (YSet M).card = Ygt.card := by
    refine Finset.card_bij (fun p _ => (p.1, p.2.2, p.2.1)) ?_ ?_ ?_
    · intro ⟨w, a, b⟩ h
      simp only [YSet, Ygt, XSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
      rcases h with ⟨⟨⟨hw, ha, hb⟩, hwodd, heq⟩, hab⟩
      exact ⟨⟨⟨hw, hb, ha⟩, hwodd, by rw [mul_comm]; exact heq⟩, hab⟩
    · intro ⟨w₁, a₁, b₁⟩ _ ⟨w₂, a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    · intro ⟨w, a, b⟩ h
      simp only [YSet, Ygt, XSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
      rcases h with ⟨⟨⟨hw, ha, hb⟩, hwodd, heq⟩, hba⟩
      exact ⟨(w, b, a), ⟨⟨⟨hw, hb, ha⟩, hwodd, by rw [mul_comm]; exact heq⟩, hba⟩, rfl⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hbij, two_mul]

/-! ### Step 2: Bijection `YSet M ≃ WSet M` and 3-way split of `WSet M` -/

lemma card_YSet_eq_card_WSet (M : ℕ) : (YSet M).card = (WSet M).card := by
  refine Finset.card_bij (fun p _ => (p.1, (p.2.1 + p.2.2) / 4, (p.2.2 - p.2.1) / 2)) ?_ ?_ ?_
  · intro ⟨w, a, b⟩ h
    simp only [YSet, XSet, WSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨⟨hw1, _⟩, ⟨ha1, _⟩, ⟨hb1, _⟩⟩, hwodd, heq⟩, hab⟩
    have hpar := odd_and_sum_dvd_four_of_XSet hwodd heq
    have hvodd := odd_diff_div_two_of_XSet hwodd heq hab
    set U := (a + b) / 4
    set v := (b - a) / 2
    have h4U : 4 * U = a + b := by omega
    have h2v : 2 * v = b - a := by omega
    have ha_eq : a = 2 * U - v := by omega
    have hb_eq : b = 2 * U + v := by omega
    have hU1 : 1 ≤ U := by omega
    have hv1 : 1 ≤ v := by omega
    have hvlt : v < 2 * U := by omega
    have hWeq : w ^ 2 + 4 * U ^ 2 = 4 * M + v ^ 2 := by
      have hab_id : a * b + v ^ 2 = 4 * U ^ 2 := by
        zify [ha_eq, hb_eq, show v ≤ 2 * U by omega]
        ring
      omega
    have hUM : U ≤ M := by
      have : 4 * U = a + b := h4U
      have hab_le : a + b ≤ a * b + 1 := by nlinarith
      omega
    refine ⟨⟨⟨hw1, by nlinarith⟩, ⟨hU1, hUM⟩, ⟨hv1, by omega⟩⟩, hwodd, hvodd, hvlt, hWeq⟩
  · intro ⟨w₁, a₁, b₁⟩ h₁ ⟨w₂, a₂, b₂⟩ h₂ heq
    simp only [YSet, XSet, Finset.mem_filter] at h₁ h₂
    have hp₁ := odd_and_sum_dvd_four_of_XSet h₁.1.2.1 h₁.1.2.2
    have hp₂ := odd_and_sum_dvd_four_of_XSet h₂.1.2.1 h₂.1.2.2
    simp only [Prod.mk.injEq] at heq
    have hw_eq : w₁ = w₂ := heq.1
    have hU_eq : (a₁ + b₁) / 4 = (a₂ + b₂) / 4 := heq.2.1
    have hv_eq : (b₁ - a₁) / 2 = (b₂ - a₂) / 2 := heq.2.2
    have h1 : a₁ < b₁ := h₁.2
    have h2 : a₂ < b₂ := h₂.2
    have ha_eq : a₁ = a₂ := by omega
    have hb_eq : b₁ = b₂ := by omega
    rw [hw_eq, ha_eq, hb_eq]
  · intro ⟨w, U, v⟩ h
    simp only [YSet, XSet, WSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨hw1, _⟩, ⟨hU1, hUM⟩, ⟨hv1, _⟩⟩, hwodd, hvodd, hvlt, hWeq⟩
    refine ⟨(w, 2 * U - v, 2 * U + v), ?_, ?_⟩
    · have ha1 : 1 ≤ 2 * U - v := by omega
      have hb1 : 1 ≤ 2 * U + v := by omega
      have hab_eq : w ^ 2 + (2 * U - v) * (2 * U + v) = 4 * M := by
        have hmul : (2 * U - v) * (2 * U + v) + v ^ 2 = 4 * U ^ 2 := by
          zify [show v ≤ 2 * U by omega]
          ring
        omega
      dsimp only
      exact ⟨⟨⟨⟨hw1, by nlinarith⟩, ⟨ha1, by nlinarith⟩, ⟨hb1, by nlinarith⟩⟩,
        hwodd, hab_eq⟩, by omega⟩
    · simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega⟩

lemma card_WSet_split (M : ℕ) :
    (WSet M).card = (WeqSet M).card + (WgtSet M).card + (WltSet M).card := by
  have hd1 : Disjoint (WeqSet M) (WgtSet M) := by
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    have := (Finset.mem_filter.1 h1).2
    have := (Finset.mem_filter.1 h2).2
    omega
  have hd2 : Disjoint (WeqSet M ∪ WgtSet M) (WltSet M) := by
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    have hlt := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with h | h
    · have := (Finset.mem_filter.1 h).2; omega
    · have := (Finset.mem_filter.1 h).2; omega
  have hunion : (WeqSet M ∪ WgtSet M) ∪ WltSet M = WSet M := by
    ext ⟨w, U, v⟩
    simp only [WeqSet, WgtSet, WltSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy w v with hlt | heq | hgt
      · exact Or.inr ⟨h, hlt⟩
      · exact Or.inl (Or.inl ⟨h, heq⟩)
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
  rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-! ### Step 3: Bijection `WgtSet M ≃ A1Set M` -/

lemma card_WgtSet_eq_card_A1Set (M : ℕ) : (WgtSet M).card = (A1Set M).card := by
  refine Finset.card_bij
    (fun p _ =>
      let x := (p.1 - p.2.2) / 2
      let y := (p.1 + p.2.2) / 2
      if Even x then (p.2.1, x, y) else (p.2.1, y, x)) ?_ ?_ ?_
  · intro ⟨w, U, v⟩ h
    simp only [WgtSet, WSet, A1Set, ASet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨⟨hw1, _⟩, ⟨hU1, hUM⟩, ⟨hv1, _⟩⟩, hwodd, hvodd, hvlt, hWeq⟩, hvw⟩
    rcases hwodd with ⟨kw, rfl⟩
    rcases hvodd with ⟨kv, rfl⟩
    set x := (2 * kw + 1 - (2 * kv + 1)) / 2
    set y := (2 * kw + 1 + (2 * kv + 1)) / 2
    have hx_eq : x = kw - kv := by omega
    have hy_eq : y = kw + kv + 1 := by omega
    have hx1 : 1 ≤ x := by omega
    have hy1 : 1 ≤ y := by omega
    have hxy_add : x + y = 2 * kw + 1 := by omega
    have hxy_sub : y - x = 2 * kv + 1 := by omega
    have hUxy : U ^ 2 + x * y = M := by
      have h4 : 4 * (x * y) = (2 * kw + 1) ^ 2 - (2 * kv + 1) ^ 2 := by
        zify [show (2 * kv + 1) ^ 2 ≤ (2 * kw + 1) ^ 2 by nlinarith, hx_eq, hy_eq,
          show kv ≤ kw by omega]
        ring
      have hsq : (2 * kv + 1) ^ 2 ≤ (2 * kw + 1) ^ 2 := by nlinarith
      omega
    by_cases hxE : Even x
    · simp only [hxE, ↓reduceIte]
      have hyO : Odd y := by
        rcases hxE with ⟨t, ht⟩
        exact ⟨kw - t, by omega⟩
      exact ⟨⟨⟨⟨hU1, by nlinarith⟩, ⟨hx1, by nlinarith⟩, ⟨hy1, by nlinarith⟩⟩,
        trivial, hyO, hUxy⟩, by omega, by omega⟩
    · simp only [hxE, ↓reduceIte]
      have hxO : Odd x := Nat.not_even_iff_odd.1 hxE
      have hyE : Even y := by
        rcases hxO with ⟨t, ht⟩
        exact ⟨kw - t, by omega⟩
      exact ⟨⟨⟨⟨hU1, by nlinarith⟩, ⟨hy1, by nlinarith⟩, ⟨hx1, by nlinarith⟩⟩,
        hyE, hxO, by rw [mul_comm]; exact hUxy⟩, by omega, by omega⟩
  · intro ⟨w₁, U₁, v₁⟩ h₁ ⟨w₂, U₂, v₂⟩ h₂ heq
    simp only [WgtSet, WSet, Finset.mem_filter] at h₁ h₂
    rcases h₁ with ⟨⟨_, hw₁, hv₁, _, _⟩, hvw₁⟩
    rcases h₂ with ⟨⟨_, hw₂, hv₂, _, _⟩, hvw₂⟩
    rcases hw₁ with ⟨kw₁, rfl⟩; rcases hv₁ with ⟨kv₁, rfl⟩
    rcases hw₂ with ⟨kw₂, rfl⟩; rcases hv₂ with ⟨kv₂, rfl⟩
    dsimp only at heq
    split_ifs at heq with he₁ he₂ he₂
    · simp only [Prod.mk.injEq] at heq
      have hU : U₁ = U₂ := heq.1
      have hkw : kw₁ = kw₂ := by omega
      have hkv : kv₁ = kv₂ := by omega
      rw [hU, hkw, hkv]
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq
      have hU : U₁ = U₂ := heq.1
      have hkw : kw₁ = kw₂ := by omega
      have hkv : kv₁ = kv₂ := by omega
      rw [hU, hkw, hkv]
  · intro ⟨U, E, O⟩ h
    simp only [A1Set, ASet, WgtSet, WSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨⟨hU1, hUM⟩, ⟨hE1, _⟩, ⟨hO1, _⟩⟩, hEeven, hOodd, hUeq⟩, hOlt, hElt⟩
    set w := E + O
    set v := if E < O then O - E else E - O
    have hEneO : E ≠ O := by
      intro he; subst he
      exact (Nat.not_even_iff_odd.2 hOodd) hEeven
    have hwodd : Odd w := by
      rcases hEeven with ⟨e, rfl⟩; rcases hOodd with ⟨o, rfl⟩
      exact ⟨e + o, by omega⟩
    have hvodd : Odd v := by
      rcases hEeven with ⟨e, rfl⟩; rcases hOodd with ⟨o, rfl⟩
      dsimp only [v]
      split_ifs with hlt
      · exact ⟨o - e, by omega⟩
      · exact ⟨e - o - 1, by omega⟩
    have hv1 : 1 ≤ v := by dsimp only [v]; split_ifs <;> omega
    have hvw : v < w := by dsimp only [v]; split_ifs <;> omega
    have hvlt : v < 2 * U := by dsimp only [v]; split_ifs <;> omega
    have hWeq : w ^ 2 + 4 * U ^ 2 = 4 * M + v ^ 2 := by
      have hU : (U : ℤ) ^ 2 + (E : ℤ) * (O : ℤ) = (M : ℤ) := by exact_mod_cast hUeq
      dsimp only [w, v]
      split_ifs with hlt
      · zify [show E ≤ O by omega]
        linarith [show ((E : ℤ) + O) ^ 2 - ((O : ℤ) - E) ^ 2 = 4 * E * O by ring]
      · zify [show O ≤ E by omega]
        linarith [show ((E : ℤ) + O) ^ 2 - ((E : ℤ) - O) ^ 2 = 4 * E * O by ring]
    have hw_le : w ≤ 2 * M := by
      have h1 : E + O ≤ E * O + 1 := by nlinarith only [hE1, hO1]
      have h2 : 1 ≤ U ^ 2 := by nlinarith only [hU1]
      omega
    have hv_le : v ≤ 2 * M := by omega
    refine ⟨(w, U, v), ?_, ?_⟩
    · dsimp only
      exact ⟨⟨⟨⟨by omega, hw_le⟩, ⟨hU1, hUM⟩, ⟨hv1, hv_le⟩⟩,
        hwodd, hvodd, hvlt, hWeq⟩, hvw⟩
    · dsimp only [w, v]
      by_cases hlt : E < O
      · simp only [hlt, ↓reduceIte]
        have hx : (E + O - (O - E)) / 2 = E := by omega
        have hy : (E + O + (O - E)) / 2 = O := by omega
        rw [hx, hy]
        simp only [hEeven, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hx : (E + O - (E - O)) / 2 = O := by omega
        have hy : (E + O + (E - O)) / 2 = E := by omega
        have hOnotE : ¬ Even O := Nat.not_even_iff_odd.2 hOodd
        rw [hx, hy]
        simp only [hOnotE, ↓reduceIte]

/-! ### Step 4: Bijection `WltSet M ≃ CSet M` and 3-way split of `CSet M` -/

lemma card_WltSet_eq_card_CSet (M : ℕ) : (WltSet M).card = (CSet M).card := by
  refine Finset.card_bij
    (fun p _ =>
      let x := (p.2.2 - p.1) / 2
      let y := (p.2.2 + p.1) / 2
      if Even x then (p.2.1, x, y) else (p.2.1, y, x)) ?_ ?_ ?_
  · intro ⟨w, U, v⟩ h
    simp only [WltSet, WSet, CSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨⟨hw1, _⟩, ⟨hU1, hUM⟩, ⟨hv1, _⟩⟩, hwodd, hvodd, hvlt, hWeq⟩, hwv⟩
    rcases hwodd with ⟨kw, rfl⟩
    rcases hvodd with ⟨kv, rfl⟩
    set x := (2 * kv + 1 - (2 * kw + 1)) / 2
    set y := (2 * kv + 1 + (2 * kw + 1)) / 2
    have hx_eq : x = kv - kw := by omega
    have hy_eq : y = kv + kw + 1 := by omega
    have hx1 : 1 ≤ x := by omega
    have hy1 : 1 ≤ y := by omega
    have hxy_add : x + y = 2 * kv + 1 := by omega
    have hUxy : U ^ 2 = M + x * y := by
      have h4 : 4 * (x * y) = (2 * kv + 1) ^ 2 - (2 * kw + 1) ^ 2 := by
        zify [show (2 * kw + 1) ^ 2 ≤ (2 * kv + 1) ^ 2 by nlinarith, hx_eq, hy_eq,
          show kw ≤ kv by omega]
        ring
      have hsq : (2 * kw + 1) ^ 2 ≤ (2 * kv + 1) ^ 2 := by nlinarith
      omega
    have hbnd := bounds_of_C_eq hU1 hx1 hy1 hUxy (by omega)
    by_cases hxE : Even x
    · simp only [hxE, ↓reduceIte]
      have hyO : Odd y := by
        rcases hxE with ⟨t, ht⟩
        exact ⟨kv - t, by omega⟩
      exact ⟨⟨⟨hU1, hbnd.1⟩, ⟨hx1, hbnd.2.1⟩, ⟨hy1, hbnd.2.2⟩⟩, trivial, hyO, hUxy, by omega⟩
    · simp only [hxE, ↓reduceIte]
      have hxO : Odd x := Nat.not_even_iff_odd.1 hxE
      have hyE : Even y := by
        rcases hxO with ⟨t, ht⟩
        exact ⟨kv - t, by omega⟩
      exact ⟨⟨⟨hU1, hbnd.1⟩, ⟨hy1, hbnd.2.2⟩, ⟨hx1, hbnd.2.1⟩⟩,
        hyE, hxO, by rw [mul_comm]; exact hUxy, by omega⟩
  · intro ⟨w₁, U₁, v₁⟩ h₁ ⟨w₂, U₂, v₂⟩ h₂ heq
    simp only [WltSet, WSet, Finset.mem_filter] at h₁ h₂
    rcases h₁ with ⟨⟨_, hw₁, hv₁, _, _⟩, hwv₁⟩
    rcases h₂ with ⟨⟨_, hw₂, hv₂, _, _⟩, hwv₂⟩
    rcases hw₁ with ⟨kw₁, rfl⟩; rcases hv₁ with ⟨kv₁, rfl⟩
    rcases hw₂ with ⟨kw₂, rfl⟩; rcases hv₂ with ⟨kv₂, rfl⟩
    dsimp only at heq
    split_ifs at heq with he₁ he₂ he₂
    · simp only [Prod.mk.injEq] at heq
      have hU : U₁ = U₂ := heq.1
      have hkw : kw₁ = kw₂ := by omega
      have hkv : kv₁ = kv₂ := by omega
      rw [hU, hkw, hkv]
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq; omega
    · simp only [Prod.mk.injEq] at heq
      have hU : U₁ = U₂ := heq.1
      have hkw : kw₁ = kw₂ := by omega
      have hkv : kv₁ = kv₂ := by omega
      rw [hU, hkw, hkv]
  · intro ⟨V, E, P⟩ h
    simp only [CSet, WltSet, WSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨hV1, hVM⟩, ⟨hE1, _⟩, ⟨hP1, _⟩⟩, hEeven, hPodd, hVeq, hEP⟩
    set v := E + P
    set w := if E < P then P - E else E - P
    have hEneP : E ≠ P := by
      intro he; subst he
      exact (Nat.not_even_iff_odd.2 hPodd) hEeven
    have hvodd : Odd v := by
      rcases hEeven with ⟨e, rfl⟩; rcases hPodd with ⟨p, rfl⟩
      exact ⟨e + p, by omega⟩
    have hwodd : Odd w := by
      rcases hEeven with ⟨e, rfl⟩; rcases hPodd with ⟨p, rfl⟩
      dsimp only [w]
      split_ifs with hlt
      · exact ⟨p - e, by omega⟩
      · exact ⟨e - p - 1, by omega⟩
    have hw1 : 1 ≤ w := by dsimp only [w]; split_ifs <;> omega
    have hwv : w < v := by dsimp only [w]; split_ifs <;> omega
    have hv_le : v ≤ 2 * M := by omega
    have hw_le : w ≤ 2 * M := by omega
    have hWeq : w ^ 2 + 4 * V ^ 2 = 4 * M + v ^ 2 := by
      have hV : (V : ℤ) ^ 2 = (M : ℤ) + (E : ℤ) * (P : ℤ) := by exact_mod_cast hVeq
      dsimp only [w, v]
      split_ifs with hlt
      · zify [show E ≤ P by omega]
        linarith [show ((E : ℤ) + P) ^ 2 - ((P : ℤ) - E) ^ 2 = 4 * E * P by ring]
      · zify [show P ≤ E by omega]
        linarith [show ((E : ℤ) + P) ^ 2 - ((E : ℤ) - P) ^ 2 = 4 * E * P by ring]
    refine ⟨(w, V, v), ?_, ?_⟩
    · dsimp only
      exact ⟨⟨⟨⟨hw1, hw_le⟩, ⟨hV1, hVM⟩, ⟨by omega, hv_le⟩⟩,
        hwodd, hvodd, hEP, hWeq⟩, hwv⟩
    · dsimp only [w, v]
      by_cases hlt : E < P
      · simp only [hlt, ↓reduceIte]
        have hx : (E + P - (P - E)) / 2 = E := by omega
        have hy : (E + P + (P - E)) / 2 = P := by omega
        rw [hx, hy]
        simp only [hEeven, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hx : (E + P - (E - P)) / 2 = P := by omega
        have hy : (E + P + (E - P)) / 2 = E := by omega
        have hPnotE : ¬ Even P := Nat.not_even_iff_odd.2 hPodd
        rw [hx, hy]
        simp only [hPnotE, ↓reduceIte]

lemma card_CSet_split (M : ℕ) :
    (CSet M).card = (CgtSet M).card + (CeqSet M).card + (CltSet M).card := by
  have hd1 : Disjoint (CgtSet M) (CeqSet M) := by
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    have := (Finset.mem_filter.1 h1).2
    have := (Finset.mem_filter.1 h2).2
    omega
  have hd2 : Disjoint (CgtSet M ∪ CeqSet M) (CltSet M) := by
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    have hlt := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with h | h
    · have := (Finset.mem_filter.1 h).2; omega
    · have := (Finset.mem_filter.1 h).2; omega
  have hunion : (CgtSet M ∪ CeqSet M) ∪ CltSet M = CSet M := by
    ext ⟨V, E, P⟩
    simp only [CgtSet, CeqSet, CltSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy V E with hlt | heq | hgt
      · exact Or.inr ⟨h, hlt⟩
      · exact Or.inl (Or.inr ⟨h, heq⟩)
      · exact Or.inl (Or.inl ⟨h, hgt⟩)
  rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]

/-! ### Step 5: The three bijections on `CgtSet`, `CltSet`, `CeqSet` -/

lemma card_BSet_eq (M : ℕ) : (BSet M).card = (A1Set M).card + (A2Set M).card := by
  have hd : Disjoint (A1Set M) (A2Set M) := by
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    have := (Finset.mem_filter.1 h1).2
    have := (Finset.mem_filter.1 h2).2
    omega
  have hu : A1Set M ∪ A2Set M = BSet M := by
    ext ⟨U, E, O⟩
    simp only [A1Set, A2Set, BSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, h1, _⟩ | ⟨h, h2⟩)
      · exact ⟨h, h1⟩
      · exact ⟨h, by omega⟩
    · rintro ⟨h, hOlt⟩
      have hA := (Finset.mem_filter.1 h).2
      dsimp only at hA
      have hne : 2 * U + O ≠ E := by
        intro he
        rcases hA.1 with ⟨e, heE⟩
        rcases hA.2.1 with ⟨o, hoO⟩
        omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨h, hlt⟩
      · exact Or.inl ⟨h, hOlt, hgt⟩
  rw [← hu, Finset.card_union_of_disjoint hd]

lemma card_BSet_eq_card_CgtSet (M : ℕ) : (BSet M).card = (CgtSet M).card := by
  refine Finset.card_bij (fun p _ => (p.1 + p.2.1, p.2.1, 2 * p.1 + p.2.1 - p.2.2)) ?_ ?_ ?_
  · intro ⟨U, E, O⟩ h
    simp only [BSet, ASet, CgtSet, CSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨⟨hU1, _⟩, ⟨hE1, _⟩, ⟨hO1, _⟩⟩, hEeven, hOodd, hUeq⟩, hOlt⟩
    have hP1 : 1 ≤ 2 * U + E - O := by omega
    have hPodd : Odd (2 * U + E - O) := by
      rcases hEeven with ⟨e, rfl⟩; rcases hOodd with ⟨o, rfl⟩
      exact ⟨U + e - o - 1, by omega⟩
    have hVeq : (U + E) ^ 2 = M + E * (2 * U + E - O) := by
      zify [show O ≤ 2 * U + E by omega]
      have : (U : ℤ) ^ 2 + (E : ℤ) * (O : ℤ) = (M : ℤ) := by exact_mod_cast hUeq
      nlinarith
    have hEP : E + (2 * U + E - O) < 2 * (U + E) := by omega
    have hbnd := bounds_of_C_eq (by omega) hE1 hP1 hVeq hEP
    exact ⟨⟨⟨⟨by omega, hbnd.1⟩, ⟨hE1, hbnd.2.1⟩, ⟨hP1, hbnd.2.2⟩⟩,
      hEeven, hPodd, hVeq, hEP⟩, by omega⟩
  · intro ⟨U₁, E₁, O₁⟩ h₁ ⟨U₂, E₂, O₂⟩ h₂ heq
    simp only [BSet, Finset.mem_filter] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    have hE : E₁ = E₂ := heq.2.1
    have hU : U₁ = U₂ := by omega
    have hO : O₁ = O₂ := by omega
    rw [hU, hE, hO]
  · intro ⟨V, E, P⟩ h
    simp only [CgtSet, CSet, BSet, ASet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨⟨hV1, _⟩, ⟨hE1, _⟩, ⟨hP1, _⟩⟩, hEeven, hPodd, hVeq, hEP⟩, hEV⟩
    set U := V - E
    set O := 2 * V - E - P
    have hU1 : 1 ≤ U := by omega
    have hO1 : 1 ≤ O := by omega
    have hOodd : Odd O := by
      rcases hEeven with ⟨e, rfl⟩; rcases hPodd with ⟨p, rfl⟩
      exact ⟨V - e - p - 1, by omega⟩
    have hUeq : U ^ 2 + E * O = M := by
      zify [show E ≤ V by omega, show E + P ≤ 2 * V by omega]
      have h1 : (U : ℤ) = (V : ℤ) - (E : ℤ) := by omega
      have h2 : (O : ℤ) = 2 * (V : ℤ) - (E : ℤ) - (P : ℤ) := by omega
      have h3 : (V : ℤ) ^ 2 = (M : ℤ) + (E : ℤ) * (P : ℤ) := by exact_mod_cast hVeq
      nlinarith
    refine ⟨(U, E, O), ?_, ?_⟩
    · dsimp only
      exact ⟨⟨⟨⟨hU1, by nlinarith⟩, ⟨hE1, by nlinarith⟩, ⟨hO1, by nlinarith⟩⟩,
        hEeven, hOodd, hUeq⟩, by omega⟩
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, by omega⟩

lemma card_CltSet_eq_card_A2Set (M : ℕ) : (CltSet M).card = (A2Set M).card := by
  refine Finset.card_bij (fun p _ => (p.2.1 - p.1, p.2.1, 2 * p.1 - p.2.1 - p.2.2)) ?_ ?_ ?_
  · intro ⟨V, E, P⟩ h
    simp only [CltSet, CSet, A2Set, ASet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨⟨hV1, _⟩, ⟨hE1, _⟩, ⟨hP1, _⟩⟩, hEeven, hPodd, hVeq, hEP⟩, hVE⟩
    set U := E - V
    set O := 2 * V - E - P
    have hU1 : 1 ≤ U := by omega
    have hO1 : 1 ≤ O := by omega
    have hOodd : Odd O := by
      rcases hEeven with ⟨e, rfl⟩; rcases hPodd with ⟨p, rfl⟩
      exact ⟨V - e - p - 1, by omega⟩
    have hUeq : U ^ 2 + E * O = M := by
      have h1 : (U : ℤ) = (E : ℤ) - (V : ℤ) := by omega
      have h2 : (O : ℤ) = 2 * (V : ℤ) - (E : ℤ) - (P : ℤ) := by omega
      have h3 : (V : ℤ) ^ 2 = (M : ℤ) + (E : ℤ) * (P : ℤ) := by exact_mod_cast hVeq
      zify
      nlinarith
    exact ⟨⟨⟨⟨hU1, by nlinarith⟩, ⟨hE1, by nlinarith⟩, ⟨hO1, by nlinarith⟩⟩,
      hEeven, hOodd, hUeq⟩, by omega⟩
  · intro ⟨V₁, E₁, P₁⟩ h₁ ⟨V₂, E₂, P₂⟩ h₂ heq
    simp only [CltSet, CSet, Finset.mem_filter] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    have hE : E₁ = E₂ := heq.2.1
    have hV : V₁ = V₂ := by omega
    have hP : P₁ = P₂ := by omega
    rw [hV, hE, hP]
  · intro ⟨U, E, O⟩ h
    simp only [A2Set, ASet, CltSet, CSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨⟨hU1, _⟩, ⟨hE1, _⟩, ⟨hO1, _⟩⟩, hEeven, hOodd, hUeq⟩, hlt⟩
    set V := E - U
    set P := E - 2 * U - O
    have hV1 : 1 ≤ V := by omega
    have hP1 : 1 ≤ P := by omega
    have hPodd : Odd P := by
      rcases hEeven with ⟨e, rfl⟩; rcases hOodd with ⟨o, rfl⟩
      exact ⟨e - U - o - 1, by omega⟩
    have hVeq : V ^ 2 = M + E * P := by
      have h1 : (V : ℤ) = (E : ℤ) - (U : ℤ) := by omega
      have h2 : (P : ℤ) = (E : ℤ) - 2 * (U : ℤ) - (O : ℤ) := by omega
      have h3 : (U : ℤ) ^ 2 + (E : ℤ) * (O : ℤ) = (M : ℤ) := by exact_mod_cast hUeq
      zify
      nlinarith
    have hEP : E + P < 2 * V := by omega
    have hbnd := bounds_of_C_eq hV1 hE1 hP1 hVeq hEP
    refine ⟨(V, E, P), ?_, ?_⟩
    · dsimp only
      exact ⟨⟨⟨⟨hV1, hbnd.1⟩, ⟨hE1, hbnd.2.1⟩, ⟨hP1, hbnd.2.2⟩⟩,
        hEeven, hPodd, hVeq, hEP⟩, by omega⟩
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, by omega⟩

lemma card_CeqSet_eq_card_FSet (M : ℕ) : (CeqSet M).card = (FSet M).card := by
  refine Finset.card_bij (fun p _ => (p.2.1 - p.2.2, p.2.1)) ?_ ?_ ?_
  · intro ⟨V, E, P⟩ h
    simp only [CeqSet, CSet, FSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨⟨_, _⟩, ⟨hE1, _⟩, ⟨hP1, _⟩⟩, hEeven, hPodd, hVeq, hEP⟩, rfl⟩
    have he1 : 1 ≤ V - P := by omega
    have heodd : Odd (V - P) := by
      rcases hEeven with ⟨e, rfl⟩; rcases hPodd with ⟨p, rfl⟩
      exact ⟨e - p - 1, by omega⟩
    have hmul : (V - P) * V = M := by
      zify [show P ≤ V by omega]
      have : (V : ℤ) ^ 2 = (M : ℤ) + (V : ℤ) * (P : ℤ) := by exact_mod_cast hVeq
      nlinarith
    exact ⟨⟨⟨he1, by nlinarith⟩, ⟨hE1, by nlinarith⟩⟩, heodd, hEeven, by omega, hmul⟩
  · intro ⟨V₁, E₁, P₁⟩ h₁ ⟨V₂, E₂, P₂⟩ h₂ heq
    simp only [CeqSet, CSet, Finset.mem_filter] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    rcases h₁ with ⟨⟨_, _, _, _, hEP₁⟩, rfl⟩
    rcases h₂ with ⟨⟨_, _, _, _, hEP₂⟩, rfl⟩
    have hV : V₁ = V₂ := heq.2
    have hP : P₁ = P₂ := by omega
    rw [hV, hP]
  · intro ⟨e, f⟩ h
    simp only [FSet, CeqSet, CSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h ⊢
    rcases h with ⟨⟨⟨he1, _⟩, ⟨hf1, hfM⟩⟩, heodd, hfeven, hef, hmul⟩
    set P := f - e
    have hP1 : 1 ≤ P := by omega
    have hPodd : Odd P := by
      rcases hfeven with ⟨k, rfl⟩; rcases heodd with ⟨j, rfl⟩
      exact ⟨k - j - 1, by omega⟩
    have hVeq : f ^ 2 = M + f * P := by
      dsimp only [P]
      zify [show e ≤ f by omega]
      have : (e : ℤ) * (f : ℤ) = (M : ℤ) := by exact_mod_cast hmul
      linarith [show (f : ℤ) ^ 2 = (e : ℤ) * f + f * ((f : ℤ) - e) by ring]
    refine ⟨(f, f, P), ?_, ?_⟩
    · dsimp only
      exact ⟨⟨⟨⟨hf1, hfM⟩, ⟨hf1, by omega⟩, ⟨hP1, by omega⟩⟩,
        hfeven, hPodd, hVeq, by omega⟩, rfl⟩
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial⟩

/-- **Exact combinatorial identity**: for every $M \ge 1$,
$$|\mathcal{Y}(M)| = |\mathcal{W}_{\mathrm{eq}}(M)| + |\mathcal{F}(M)| + 2|\mathcal{A}_1(M)| + 2|\mathcal{A}_2(M)|.$$ -/
theorem card_YSet_exact (M : ℕ) :
    (YSet M).card =
      (WeqSet M).card + (FSet M).card + 2 * (A1Set M).card + 2 * (A2Set M).card := by
  have h1 := card_YSet_eq_card_WSet M
  have h2 := card_WSet_split M
  have h3 := card_WgtSet_eq_card_A1Set M
  have h4 := card_WltSet_eq_card_CSet M
  have h5 := card_CSet_split M
  have h6 := card_BSet_eq_card_CgtSet M
  have h7 := card_BSet_eq M
  have h8 := card_CltSet_eq_card_A2Set M
  have h9 := card_CeqSet_eq_card_FSet M
  omega

/-! ### Step 6: Evaluation of `WeqSet M`, `FSet M`, and `S_odd (2^t) % 4 = 2` -/

lemma card_WeqSet_eq (M : ℕ) :
    (WeqSet M).card = if (Nat.sqrt M) ^ 2 = M then Nat.sqrt M else 0 := by
  split_ifs with hsq
  · rw [← Finset.card_range (Nat.sqrt M)]
    refine Finset.card_bij (fun p _ => (p.1 - 1) / 2) ?_ ?_ ?_
    · intro ⟨w, U, v⟩ h
      simp only [WeqSet, WSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
      rcases h with ⟨⟨⟨_, ⟨hU1, _⟩, _⟩, hwodd, _, hvlt, hWeq⟩, rfl⟩
      have hUeq : U ^ 2 = M := by omega
      have hU : U = Nat.sqrt M := by
        rw [← hUeq, Nat.sqrt_eq']
      rw [Finset.mem_range]
      omega
    · intro ⟨w₁, U₁, v₁⟩ h₁ ⟨w₂, U₂, v₂⟩ h₂ heq
      simp only [WeqSet, WSet, Finset.mem_filter] at h₁ h₂
      rcases h₁ with ⟨⟨_, hw₁, _, _, hW₁⟩, rfl⟩
      rcases h₂ with ⟨⟨_, hw₂, _, _, hW₂⟩, rfl⟩
      have hU₁ : U₁ = Nat.sqrt M := by
        have : U₁ ^ 2 = M := by omega
        rw [← this, Nat.sqrt_eq']
      have hU₂ : U₂ = Nat.sqrt M := by
        have : U₂ ^ 2 = M := by omega
        rw [← this, Nat.sqrt_eq']
      rcases hw₁ with ⟨k₁, rfl⟩
      rcases hw₂ with ⟨k₂, rfl⟩
      have hk : k₁ = k₂ := by omega
      subst hk; rw [hU₁, hU₂]
    · intro j hj
      rw [Finset.mem_range] at hj
      set s := Nat.sqrt M
      have hs1 : 1 ≤ s := by omega
      have hsM : s ≤ M := by nlinarith
      refine ⟨(2 * j + 1, s, 2 * j + 1), ?_, by omega⟩
      simp only [WeqSet, WSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨hs1, hsM⟩, ⟨by omega, by omega⟩⟩,
        ⟨j, rfl⟩, ⟨j, rfl⟩, by omega, by omega⟩, trivial⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨w, U, v⟩ h
    simp only [WeqSet, WSet, Finset.mem_filter] at h
    rcases h with ⟨⟨_, _, _, _, hWeq⟩, rfl⟩
    have hUeq : U ^ 2 = M := by omega
    apply hsq
    have : Nat.sqrt M = U := by rw [← hUeq, Nat.sqrt_eq']
    rw [this, hUeq]

lemma card_FSet_one : (FSet 1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ⟨e, f⟩ h
  simp only [FSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  omega

lemma card_FSet_two_pow (k : ℕ) (hk : 1 ≤ k) : (FSet (2 ^ k)).card = 1 := by
  have heq : FSet (2 ^ k) = {(1, 2 ^ k)} := by
    ext ⟨e, f⟩
    simp only [FSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨he1, _⟩, ⟨hf1, _⟩⟩, heodd, _, _, hmul⟩
      have hcop : Nat.Coprime e (2 ^ k) :=
        (Nat.coprime_two_right.2 heodd).pow_right k
      have hdvd : e ∣ 2 ^ k := ⟨f, hmul.symm⟩
      have he_eq : e = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
      subst he_eq
      exact ⟨rfl, by simpa using hmul⟩
    · rintro ⟨rfl, rfl⟩
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have heven : Even (2 ^ k) := by
        rw [show 2 ^ k = 2 * 2 ^ (k - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hk]]
        exact even_two_mul _
      exact ⟨⟨⟨le_rfl, by omega⟩, ⟨by omega, le_rfl⟩⟩, ⟨0, rfl⟩, heven, by omega, one_mul _⟩
  rw [heq, Finset.card_singleton]

lemma card_WeqSet_two_pow_mod_two (k : ℕ) (hk : 1 ≤ k) :
    (WeqSet (2 ^ k)).card % 2 = 0 := by
  rw [card_WeqSet_eq]
  split_ifs with hsq
  · have h2 : 2 ∣ (Nat.sqrt (2 ^ k)) ^ 2 := by
      rw [hsq]
      exact dvd_pow_self 2 (by omega)
    have hd : 2 ∣ Nat.sqrt (2 ^ k) := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    exact Nat.mod_eq_zero_of_dvd hd
  · rfl

/-- **Key Lemma**: For every integer $t \ge 2$, $S_{\mathrm{odd}}(2^t) \equiv 2 \pmod 4$. -/
theorem S_odd_two_pow_mod_four (t : ℕ) (ht : 2 ≤ t) :
    S_odd (2 ^ t) % 4 = 2 := by
  have h4 : 2 ^ t = 4 * 2 ^ (t - 2) := by
    have : t = (t - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hM : 1 ≤ 2 ^ (t - 2) := Nat.one_le_pow _ _ (by decide)
  rw [h4, S_odd_four_mul_eq_card_XSet _ hM, card_XSet_eq_two_mul_card_YSet, card_YSet_exact]
  by_cases ht2 : t = 2
  · subst ht2
    have h1 : 2 ^ (2 - 2) = 1 := rfl
    have hW : (WeqSet 1).card = 1 := by
      rw [card_WeqSet_eq]
      decide
    have hF : (FSet 1).card = 0 := card_FSet_one
    rw [h1, hW, hF]
    omega
  · have hk : 1 ≤ t - 2 := by omega
    have hW : (WeqSet (2 ^ (t - 2))).card % 2 = 0 := card_WeqSet_two_pow_mod_two (t - 2) hk
    have hF : (FSet (2 ^ (t - 2))).card = 1 := card_FSet_two_pow (t - 2) hk
    omega

/-! ### Part 2: Divisor count of `4 * m` modulo `4` and the step-2 recurrence -/

private lemma one_le_sq_of_odd {k : ℕ} (hk : Odd k) : 1 ≤ k ^ 2 := by
  rcases hk with ⟨t, rfl⟩
  have : 1 ≤ 2 * t + 1 := by omega
  nlinarith

private lemma odd_divisorCount_iff_isSquare {u : ℕ} (hu : 1 ≤ u) :
    Odd (divisorCount u) ↔ IsSquare u := by
  unfold divisorCount
  let D := Nat.divisors u
  let Dlt := D.filter fun d => d < u / d
  let Dgt := D.filter fun d => u / d < d
  let Deq := D.filter fun d => d = u / d
  have hbij : Dlt.card = Dgt.card := by
    refine Finset.card_bij (fun d _ => u / d) ?_ ?_ ?_
    · intro d hd
      simp only [Dlt, Dgt, D, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, hne⟩, hlt⟩
      have hdiv : u / (u / d) = d := Nat.div_div_self hdvd hne
      exact ⟨⟨Nat.div_dvd_of_dvd hdvd, hne⟩, by rw [hdiv]; exact hlt⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Dlt, D, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 : u / (u / d₁) = d₁ := Nat.div_div_self hd₁.1.1 hd₁.1.2
      have h2 : u / (u / d₂) = d₂ := Nat.div_div_self hd₂.1.1 hd₂.1.2
      rw [← h1, heq, h2]
    · intro d hd
      simp only [Dlt, Dgt, D, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      rcases hd with ⟨⟨hdvd, hne⟩, hgt⟩
      have hdiv : u / (u / d) = d := Nat.div_div_self hdvd hne
      exact ⟨u / d, ⟨⟨Nat.div_dvd_of_dvd hdvd, hne⟩, by rw [hdiv]; exact hgt⟩, hdiv⟩
  have hdisj1 : Disjoint Deq Dlt := Finset.disjoint_left.2 fun d h1 h2 => by
    have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
  have hdisj2 : Disjoint (Deq ∪ Dlt) Dgt := Finset.disjoint_left.2 fun d h1 h2 => by
    have hgt := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with h | h
    · have := (Finset.mem_filter.1 h).2; omega
    · have := (Finset.mem_filter.1 h).2; omega
  have hunion : (Deq ∪ Dlt) ∪ Dgt = D := by
    ext d
    simp only [Deq, Dlt, Dgt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy d (u / d) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨h, hlt⟩)
      · exact Or.inl (Or.inl ⟨h, heq⟩)
      · exact Or.inr ⟨h, hgt⟩
  have hcard : D.card = Deq.card + 2 * Dlt.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      ← hbij]
    omega
  have hDeq : Deq.card = if IsSquare u then 1 else 0 := by
    split_ifs with hsq
    · rcases hsq with ⟨r, hr⟩
      have hset : Deq = {r} := by
        ext d
        simp only [Deq, D, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hdvd, _⟩, heq⟩
          have hmul : d * d = u := by
            calc d * d = d * (u / d) := by rw [← heq]
              _ = u := Nat.mul_div_cancel' hdvd
          nlinarith
        · rintro rfl
          have hdpos : 0 < d := by nlinarith
          exact ⟨⟨⟨d, hr⟩, by omega⟩, by rw [hr, Nat.mul_div_cancel_left _ hdpos]⟩
      rw [hset, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro d hd
      simp only [Deq, D, Finset.mem_filter, Nat.mem_divisors] at hd
      apply hsq
      refine ⟨d, ?_⟩
      have : d * (u / d) = u := Nat.mul_div_cancel' hd.1.1
      rw [← hd.2] at this
      exact this.symm
  rw [show (Nat.divisors u).card = D.card from rfl, hcard, hDeq]
  split_ifs with hsq
  · simp [hsq]
  · simp [hsq]

private lemma exists_two_pow_mul_odd {m : ℕ} (hm : 1 ≤ m) :
    ∃ a u, Odd u ∧ m = 2 ^ a * u := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
    · have hk1 : 1 ≤ k := by omega
      have hkm : k < k + k := by omega
      rcases ih k hkm hk1 with ⟨a, u, hu, hku⟩
      refine ⟨a + 1, u, hu, ?_⟩
      rw [pow_succ', mul_assoc, ← hku]
      omega
    · exact ⟨0, m, hodd, by simp⟩

private lemma eq_of_two_pow_mul_odd_eq {a b u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 : 2 ∣ 2 ^ (b - a) * v :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have hcancel : u = 2 ^ (b - a) * v := by
        have : 2 ^ a * u = 2 ^ a * (2 ^ (b - a) * v) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]; exact h
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) this
      rw [← hcancel] at h2
      exact (Nat.not_even_iff_odd.2 hu) (even_iff_two_dvd.2 h2)
    · have h2 : 2 ∣ 2 ^ (a - b) * u :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have hcancel : v = 2 ^ (a - b) * u := by
        have : 2 ^ b * v = 2 ^ b * (2 ^ (a - b) * u) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]; exact h.symm
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) this
      rw [← hcancel] at h2
      exact (Nat.not_even_iff_odd.2 hv) (even_iff_two_dvd.2 h2)
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) h⟩

private lemma divisorCount_two_pow_mul_odd (a : ℕ) {u : ℕ} (hu : Odd u) :
    divisorCount (2 ^ a * u) = (a + 1) * divisorCount u := by
  unfold divisorCount
  rw [← Finset.card_range (a + 1), ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => 2 ^ p.1 * p.2) ?_ ?_ ?_
  · intro ⟨k, d⟩ h
    simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at h ⊢
    rcases h with ⟨hk, hdvd, hune⟩
    exact ⟨mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hdvd, mul_ne_zero (by positivity) hune⟩
  · intro ⟨k₁, d₁⟩ h₁ ⟨k₂, d₂⟩ h₂ heq
    simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at h₁ h₂
    have hd1 : Odd d₁ := by
      rcases h₁.2.1 with ⟨c, hc⟩
      by_contra hnot
      rcases Nat.not_odd_iff_even.1 hnot with ⟨t, rfl⟩
      exact (Nat.not_even_iff_odd.2 hu) ⟨t * c, by rw [hc]; ring⟩
    have hd2 : Odd d₂ := by
      rcases h₂.2.1 with ⟨c, hc⟩
      by_contra hnot
      rcases Nat.not_odd_iff_even.1 hnot with ⟨t, rfl⟩
      exact (Nat.not_even_iff_odd.2 hu) ⟨t * c, by rw [hc]; ring⟩
    rcases eq_of_two_pow_mul_odd_eq hd1 hd2 heq with ⟨rfl, rfl⟩
    rfl
  · intro x hx
    rw [Nat.mem_divisors] at hx
    rcases hx with ⟨hdvd, hne⟩
    have hx1 : 1 ≤ x := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hne)
    rcases exists_two_pow_mul_odd hx1 with ⟨k, d, hd_odd, rfl⟩
    have hcop1 : Nat.Coprime (2 ^ k) u := (Nat.coprime_two_left.2 hu).pow_left k
    have h2k_dvd : 2 ^ k ∣ 2 ^ a :=
      hcop1.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hdvd)
    have hka : k ≤ a :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (Nat.le_of_dvd (by positivity) h2k_dvd)
    have hcop2 : Nat.Coprime d (2 ^ a) := (Nat.coprime_two_right.2 hd_odd).pow_right a
    have hd_dvd : d ∣ u :=
      hcop2.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left _ _) hdvd)
    refine ⟨(k, d), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors]
    exact ⟨by omega, hd_dvd, right_ne_zero_of_mul hne⟩

private lemma divisorCount_four_mul_mod_four {m : ℕ} (hm : 1 ≤ m) (P : Prop) [Decidable P]
    (hP : P ↔ ∃ a s, Odd s ∧ m = 2 ^ a * s ^ 2) :
    (divisorCount (4 * m) : ℤ) ≡
      (divisorCount m : ℤ) + (if P then 2 else 0) [ZMOD 4] := by
  rcases exists_two_pow_mul_odd hm with ⟨a, u, hu_odd, rfl⟩
  have hu1 : 1 ≤ u := by
    rcases hu_odd with ⟨k, rfl⟩; omega
  have h4 : 4 * (2 ^ a * u) = 2 ^ (a + 2) * u := by
    rw [pow_add]; ring
  have hd1 : divisorCount (4 * (2 ^ a * u)) = (a + 3) * divisorCount u := by
    rw [h4, divisorCount_two_pow_mul_odd (a + 2) hu_odd]
  have hd2 : divisorCount (2 ^ a * u) = (a + 1) * divisorCount u :=
    divisorCount_two_pow_mul_odd a hu_odd
  have hdiff : divisorCount (4 * (2 ^ a * u)) = divisorCount (2 ^ a * u) + 2 * divisorCount u := by
    rw [hd1, hd2]; ring
  have hiff : (∃ b s, Odd s ∧ 2 ^ a * u = 2 ^ b * s ^ 2) ↔ IsSquare u := by
    constructor
    · rintro ⟨b, s, hs_odd, heq⟩
      rcases eq_of_two_pow_mul_odd_eq hu_odd hs_odd.pow heq with ⟨_, hu_eq⟩
      exact ⟨s, by rw [hu_eq, sq]⟩
    · rintro ⟨s, hs⟩
      have hs_odd : Odd s := by
        by_contra hnot
        have hs_even : Even s := Nat.not_odd_iff_even.1 hnot
        rcases hs_even with ⟨t, rfl⟩
        have : Even u := ⟨2 * t * t, by rw [hs]; ring⟩
        exact (Nat.not_even_iff_odd.2 hu_odd) this
      exact ⟨a, s, hs_odd, by rw [hs, sq]⟩
  rw [hdiff]
  push_cast
  rw [Int.ModEq]
  split_ifs with hp
  · have hsq : IsSquare u := hiff.1 (hP.1 hp)
    have hodd : Odd (divisorCount u) := (odd_divisorCount_iff_isSquare hu1).2 hsq
    rcases hodd with ⟨t, ht⟩
    rw [ht]; push_cast; omega
  · have hnsq : ¬ IsSquare u := fun h => hp (hP.2 (hiff.2 h))
    have heven : Even (divisorCount u) :=
      Nat.not_odd_iff_even.1 fun h => hnsq ((odd_divisorCount_iff_isSquare hu1).1 h)
    rcases heven with ⟨t, ht⟩
    rw [ht]; push_cast; omega

/-- The equation $j^2 + 2^a s^2 = 2^n$ with $j \ge 1$ and $s$ odd has no solution when $n$ is
even, and has the unique solution $j = 2^{(n-1)/2}$ when $n$ is odd. -/
private lemma two_pow_sub_sq_eq_two_pow_mul_odd_sq {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ^ 2 < 2 ^ n) :
    (∃ a s, Odd s ∧ 2 ^ n - j ^ 2 = 2 ^ a * s ^ 2) ↔ Odd n ∧ j = 2 ^ (n / 2) := by
  constructor
  · rintro ⟨a, s, hs_odd, heq⟩
    rcases exists_two_pow_mul_odd hj1 with ⟨r, w, hw_odd, rfl⟩
    have hsum : 2 ^ (2 * r) * w ^ 2 + 2 ^ a * s ^ 2 = 2 ^ n := by
      have : (2 ^ r * w) ^ 2 = 2 ^ (2 * r) * w ^ 2 := by rw [mul_pow, ← pow_mul]; ring
      omega
    have hw1_sq : 1 ≤ w ^ 2 := one_le_sq_of_odd hw_odd
    have hs1_sq : 1 ≤ s ^ 2 := one_le_sq_of_odd hs_odd
    have h2r_lt : 2 * r < n := by
      have h1 : 2 ^ (2 * r) < 2 ^ n := by
        have hle1 : 2 ^ (2 * r) * 1 ≤ 2 ^ (2 * r) * w ^ 2 := Nat.mul_le_mul_left _ hw1_sq
        have hpos : 1 ≤ 2 ^ a * s ^ 2 := by
          have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
          nlinarith
        omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h1
    have ha_lt : a < n := by
      have h1 : 2 ^ a < 2 ^ n := by
        have hle1 : 2 ^ a * 1 ≤ 2 ^ a * s ^ 2 := Nat.mul_le_mul_left _ hs1_sq
        have hpos : 1 ≤ 2 ^ (2 * r) * w ^ 2 := by
          have : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow _ _ (by decide)
          nlinarith
        omega
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h1
    have ha_eq : a = 2 * r := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd1 : 2 ∣ 2 ^ (2 * r - a) * w ^ 2 :=
          dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
        have hd2 : 2 ∣ 2 ^ (n - a) := dvd_pow_self 2 (by omega)
        have hcancel : 2 ^ (2 * r - a) * w ^ 2 + s ^ 2 = 2 ^ (n - a) := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity : 2 ^ a ≠ 0))
          rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt),
            ← pow_add, Nat.add_sub_cancel' (le_of_lt ha_lt)]
          exact hsum
        have hs_even : 2 ∣ s ^ 2 := by
          have := Nat.dvd_sub hd2 hd1
          rwa [show 2 ^ (n - a) - 2 ^ (2 * r - a) * w ^ 2 = s ^ 2 by omega] at this
        exact (Nat.not_even_iff_odd.2 hs_odd.pow) (even_iff_two_dvd.2 hs_even)
      · have hd1 : 2 ∣ 2 ^ (a - 2 * r) * s ^ 2 :=
          dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
        have hd2 : 2 ∣ 2 ^ (n - 2 * r) := dvd_pow_self 2 (by omega)
        have hcancel : w ^ 2 + 2 ^ (a - 2 * r) * s ^ 2 = 2 ^ (n - 2 * r) := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity : 2 ^ (2 * r) ≠ 0))
          rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt),
            ← pow_add, Nat.add_sub_cancel' (le_of_lt h2r_lt)]
          exact hsum
        have hw_even : 2 ∣ w ^ 2 := by
          have := Nat.dvd_sub hd2 hd1
          rwa [show 2 ^ (n - 2 * r) - 2 ^ (a - 2 * r) * s ^ 2 = w ^ 2 by omega] at this
        exact (Nat.not_even_iff_odd.2 hw_odd.pow) (even_iff_two_dvd.2 hw_even)
    subst ha_eq
    have hws : w ^ 2 + s ^ 2 = 2 ^ (n - 2 * r) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity : 2 ^ (2 * r) ≠ 0))
      rw [mul_add, ← pow_add, Nat.add_sub_cancel' (le_of_lt h2r_lt)]
      exact hsum
    have hmod4 : (w ^ 2 + s ^ 2) % 4 = 2 := by
      have h1 := sq_mod_four_of_odd hw_odd
      have h2 := sq_mod_four_of_odd hs_odd
      omega
    have hdiff : n - 2 * r = 1 := by
      by_contra hne
      have hge2 : 2 ≤ n - 2 * r := by omega
      have h4dvd : 4 ∣ 2 ^ (n - 2 * r) := by
        rw [show n - 2 * r = (n - 2 * r - 2) + 2 by omega, pow_add]
        exact dvd_mul_left 4 _
      rw [← hws] at h4dvd
      omega
    have hw1 : w = 1 := by
      rw [hdiff] at hws
      have hw_pos : 1 ≤ w := by rcases hw_odd with ⟨k, rfl⟩; omega
      nlinarith
    subst hw1
    refine ⟨⟨r, by omega⟩, ?_⟩
    rw [mul_one, show n / 2 = r by omega]
  · rintro ⟨⟨r, rfl⟩, rfl⟩
    refine ⟨2 * r, 1, ⟨0, rfl⟩, ?_⟩
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv, one_pow, mul_one, ← pow_mul, mul_comm r 2, pow_succ]
    omega

lemma sum_modEq_of_forall {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Step-2 recurrence for `c (2 ^ n) mod 4`**: for every $n \ge 2$,
- if $n$ is even, $c(2^{n+2}) \equiv c(2^n) + 2 \pmod 4$;
- if $n$ is odd, $c(2^{n+2}) \equiv c(2^n) \pmod 4$. -/
theorem c_two_pow_add_two_mod_four (n : ℕ) (hn : 2 ≤ n) :
    c (2 ^ (n + 2)) ≡ c (2 ^ n) + (if Even n then 2 else 0) [ZMOD 4] := by
  have hN2 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_pow _ _ (by decide)
  have hN : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  -- Split c(2^(n+2)) into odd and even k
  unfold c
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (Nat.sqrt (2 ^ (n + 2) - 1))) Odd]
  -- Odd part equals -S_odd(2^(n+2))
  have hodd_part :
      ∑ k ∈ (Finset.Icc 1 (Nat.sqrt (2 ^ (n + 2) - 1))).filter Odd,
          (-1 : ℤ) ^ k * (divisorCount (2 ^ (n + 2) - k ^ 2) : ℤ)
      = -(S_odd (2 ^ (n + 2)) : ℤ) := by
    unfold S_odd
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2.neg_one_pow]
    ring
  -- Even part via k = 2 * j
  have heven_part :
      ∑ k ∈ (Finset.Icc 1 (Nat.sqrt (2 ^ (n + 2) - 1))).filter (fun k => ¬ Odd k),
          (-1 : ℤ) ^ k * (divisorCount (2 ^ (n + 2) - k ^ 2) : ℤ)
      = ∑ j ∈ Finset.Icc 1 (Nat.sqrt (2 ^ n - 1)),
          (divisorCount (4 * (2 ^ n - j ^ 2)) : ℤ) := by
    refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, mem_Icc_sqrt_iff hN2, mem_Icc_sqrt_iff hN] at hk ⊢
      have hev : Even k := Nat.not_odd_iff_even.1 hk.2
      rcases hev with ⟨j, rfl⟩
      have hj : (j + j) / 2 = j := by omega
      rw [hj]
      have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
      refine ⟨by omega, ?_⟩
      nlinarith
    · intro k₁ hk₁ k₂ hk₂ heq
      have he₁ := Nat.not_odd_iff_even.1 (Finset.mem_filter.1 hk₁).2
      have he₂ := Nat.not_odd_iff_even.1 (Finset.mem_filter.1 hk₂).2
      rcases he₁ with ⟨j₁, rfl⟩; rcases he₂ with ⟨j₂, rfl⟩
      omega
    · intro j hj
      rw [mem_Icc_sqrt_iff hN] at hj
      refine ⟨2 * j, ?_, by omega⟩
      simp only [Finset.mem_filter, mem_Icc_sqrt_iff hN2]
      have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
      refine ⟨⟨by omega, by nlinarith⟩, Nat.not_odd_iff_even.2 (even_two_mul j)⟩
    · intro k hk
      have hev : Even k := Nat.not_odd_iff_even.1 (Finset.mem_filter.1 hk).2
      rw [hev.neg_one_pow, one_mul]
      rcases hev with ⟨j, rfl⟩
      have hj : (j + j) / 2 = j := by omega
      rw [hj]
      have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
      have hsub : 2 ^ (n + 2) - (j + j) ^ 2 = 4 * (2 ^ n - j ^ 2) := by
        rw [hpow, show (j + j) ^ 2 = 4 * j ^ 2 by ring, ← Nat.mul_sub]
      rw [hsub]
  rw [hodd_part, heven_part]
  -- Compare each term divisorCount(4 * (2^n - j^2)) with (-1)^j * divisorCount(2^n - j^2) mod 4
  have hterm : ∀ j ∈ Finset.Icc 1 (Nat.sqrt (2 ^ n - 1)),
      (divisorCount (4 * (2 ^ n - j ^ 2)) : ℤ) ≡
        (-1 : ℤ) ^ j * (divisorCount (2 ^ n - j ^ 2) : ℤ) +
          (if Odd n ∧ j = 2 ^ (n / 2) then 2 else 0) [ZMOD 4] := by
    intro j hj
    have hjb := (mem_Icc_sqrt_iff hN).1 hj
    have hm1 : 1 ≤ 2 ^ n - j ^ 2 := by omega
    have h4m := divisorCount_four_mul_mod_four hm1 (Odd n ∧ j = 2 ^ (n / 2))
      (two_pow_sub_sq_eq_two_pow_mul_odd_sq hjb.1 hjb.2).symm
    rcases Nat.even_or_odd j with hj_even | hj_odd
    · rw [hj_even.neg_one_pow, one_mul]
      exact h4m
    · rw [hj_odd.neg_one_pow]
      -- When j is odd, 2^n - j^2 ≡ 3 (mod 4), so it is not a square; hence divisorCount is even,
      -- so +d ≡ -d (mod 4).
      have hmod4 : (2 ^ n - j ^ 2) % 4 = 3 := by
        have h4dvd : 4 ∣ 2 ^ n := by
          rw [show n = (n - 2) + 2 by omega, pow_add]
          exact dvd_mul_left 4 _
        have hj4 := sq_mod_four_of_odd hj_odd
        omega
      have hnsq : ¬ IsSquare (2 ^ n - j ^ 2) := by
        rintro ⟨r, hr⟩
        have hr4 : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
          rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · left
            have : (t + t) * (t + t) = 4 * (t * t) := by ring
            omega
          · right
            have : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
            omega
        omega
      have hd_even : Even (divisorCount (2 ^ n - j ^ 2)) :=
        Nat.not_odd_iff_even.1 fun h => hnsq ((odd_divisorCount_iff_isSquare hm1).1 h)
      have hneg : (divisorCount (2 ^ n - j ^ 2) : ℤ) ≡
          (-1 : ℤ) * (divisorCount (2 ^ n - j ^ 2) : ℤ) [ZMOD 4] := by
        rcases hd_even with ⟨t, ht⟩
        rw [Int.ModEq, ht]; push_cast; omega
      exact h4m.trans (hneg.add_right _)
  -- Sum the termwise congruence over j
  have hsum_even :
      ∑ j ∈ Finset.Icc 1 (Nat.sqrt (2 ^ n - 1)), (divisorCount (4 * (2 ^ n - j ^ 2)) : ℤ) ≡
      ∑ j ∈ Finset.Icc 1 (Nat.sqrt (2 ^ n - 1)),
        ((-1 : ℤ) ^ j * (divisorCount (2 ^ n - j ^ 2) : ℤ) +
          (if Odd n ∧ j = 2 ^ (n / 2) then 2 else 0)) [ZMOD 4] :=
    sum_modEq_of_forall _ _ _ 4 hterm
  rw [Finset.sum_add_distrib] at hsum_even
  -- Evaluate the correction sum ∑ j, if Odd n ∧ j = 2^(n/2) then 2 else 0
  have hcorr :
      ∑ j ∈ Finset.Icc 1 (Nat.sqrt (2 ^ n - 1)),
          (if Odd n ∧ j = 2 ^ (n / 2) then (2 : ℤ) else 0)
      = if Odd n then 2 else 0 := by
    by_cases hodd : Odd n
    · simp only [hodd, true_and, ↓reduceIte, Finset.sum_ite_eq']
      have hmem : 2 ^ (n / 2) ∈ Finset.Icc 1 (Nat.sqrt (2 ^ n - 1)) := by
        rw [mem_Icc_sqrt_iff hN]
        refine ⟨Nat.one_le_pow _ _ (by decide), ?_⟩
        rcases hodd with ⟨r, rfl⟩
        have hdiv : (2 * r + 1) / 2 = r := by omega
        rw [hdiv, ← pow_mul, mul_comm r 2, pow_succ]
        have : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow _ _ (by decide)
        omega
      simp only [hmem, ↓reduceIte]
    · simp only [hodd, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hcorr] at hsum_even
  -- Combine odd part (-S_odd(2^(n+2)) ≡ 2 mod 4) and even part
  have hSodd : (-(S_odd (2 ^ (n + 2)) : ℤ)) ≡ 2 [ZMOD 4] := by
    have hS := S_odd_two_pow_mod_four (n + 2) (by omega)
    rw [Int.ModEq]
    omega
  have hcomb := hSodd.add hsum_even
  refine hcomb.trans ?_
  by_cases heven : Even n
  · have hnotodd : ¬ Odd n := Nat.not_odd_iff_even.2 heven
    simp only [heven, hnotodd, ↓reduceIte]
    rw [Int.ModEq]
    omega
  · have hodd : Odd n := Nat.not_even_iff_odd.1 heven
    simp only [heven, hodd, ↓reduceIte]
    rw [Int.ModEq]
    omega

/-! ### Part 3: Base cases and proof of Conjecture 6.12 -/

private lemma nat_sqrt_eq {m k : ℕ} (h1 : k * k ≤ m) (h2 : m < (k + 1) * (k + 1)) :
    Nat.sqrt m = k :=
  le_antisymm (Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 h2)) (Nat.le_sqrt.2 h1)

lemma c_four : c 4 = -2 := by
  unfold c divisorCount
  have hsqrt : Nat.sqrt (4 - 1) = 1 := nat_sqrt_eq (by decide) (by decide)
  rw [hsqrt, Finset.Icc_self, Finset.sum_singleton]
  have hd3 : (Nat.divisors 3).card = 2 := by
    rw [Nat.Prime.divisors (by decide : Nat.Prime 3)]
    decide
  norm_num [hd3]

lemma c_eight : c 8 = 1 := by
  unfold c divisorCount
  have hsqrt : Nat.sqrt (8 - 1) = 2 := nat_sqrt_eq (by decide) (by decide)
  have hIcc : Finset.Icc 1 2 = {1, 2} := by ext x; simp; omega
  rw [hsqrt, hIcc, Finset.sum_pair (by decide)]
  have hd7 : (Nat.divisors 7).card = 2 := by
    rw [Nat.Prime.divisors (by decide : Nat.Prime 7)]
    decide
  have hd4 : (Nat.divisors 4).card = 3 := by
    have h := divisorCount_two_pow_mul_odd 2 (by decide : Odd 1)
    simpa [divisorCount] using h
  norm_num [hd7, hd4]

/-- **Main Theorem (Conjecture 6.12 of Sarmah–Kalita, arXiv:2612.14686v1)** in remainder form:
for every $n \ge 2$,
$$c(2^n) \bmod 4 = \begin{cases}
  0 & \text{if } n \equiv 0 \pmod 4, \\
  1 & \text{if } n \equiv 1 \pmod 4, \\
  2 & \text{if } n \equiv 2 \pmod 4, \\
  1 & \text{if } n \equiv 3 \pmod 4.
\end{cases}$$ -/
theorem conjecture_6_12_mod_four (n : ℕ) (hn : 2 ≤ n) :
    c (2 ^ n) % 4 = match n % 4 with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | _ => 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · subst h2
      have : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [this, c_four]
      decide
    · by_cases h3 : n = 3
      · subst h3
        have : (2 : ℕ) ^ 3 = 8 := by norm_num
        rw [this, c_eight]
        decide
      · have hm : 2 ≤ n - 2 := by omega
        have hstep := c_two_pow_add_two_mod_four (n - 2) hm
        rw [show n - 2 + 2 = n by omega, Int.ModEq] at hstep
        have hprev := ih (n - 2) (by omega) hm
        have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hmod with h0 | h1 | h2' | h3'
        · have hev : Even (n - 2) := Nat.even_iff.2 (by omega)
          have hpm : (n - 2) % 4 = 2 := by omega
          rw [hpm] at hprev
          simp only [hev, ↓reduceIte] at hstep
          rw [h0]
          change c (2 ^ (n - 2)) % 4 = 2 at hprev
          change c (2 ^ n) % 4 = 0
          omega
        · have hnot : ¬ Even (n - 2) := by rw [Nat.even_iff]; omega
          have hpm : (n - 2) % 4 = 3 := by omega
          rw [hpm] at hprev
          simp only [hnot, ↓reduceIte] at hstep
          rw [h1]
          change c (2 ^ (n - 2)) % 4 = 1 at hprev
          change c (2 ^ n) % 4 = 1
          omega
        · have hev : Even (n - 2) := Nat.even_iff.2 (by omega)
          have hpm : (n - 2) % 4 = 0 := by omega
          rw [hpm] at hprev
          simp only [hev, ↓reduceIte] at hstep
          rw [h2']
          change c (2 ^ (n - 2)) % 4 = 0 at hprev
          change c (2 ^ n) % 4 = 2
          omega
        · have hnot : ¬ Even (n - 2) := by rw [Nat.even_iff]; omega
          have hpm : (n - 2) % 4 = 1 := by omega
          rw [hpm] at hprev
          simp only [hnot, ↓reduceIte] at hstep
          rw [h3']
          change c (2 ^ (n - 2)) % 4 = 1 at hprev
          change c (2 ^ n) % 4 = 1
          omega

/-- **Conjecture 6.12 of Sarmah–Kalita (arXiv:2612.14686v1)** in explicit congruence form. -/
theorem conjecture_6_12 (n : ℕ) (hn : 2 ≤ n) :
    (n % 4 = 0 → c (2 ^ n) ≡ 0 [ZMOD 4]) ∧
    (n % 4 = 1 → c (2 ^ n) ≡ 1 [ZMOD 4]) ∧
    (n % 4 = 2 → c (2 ^ n) ≡ 2 [ZMOD 4]) ∧
    (n % 4 = 3 → c (2 ^ n) ≡ 1 [ZMOD 4]) := by
  have h := conjecture_6_12_mod_four n hn
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · rw [Int.ModEq, h, h0]; rfl
  · rw [Int.ModEq, h, h1]; rfl
  · rw [Int.ModEq, h, h2]; rfl
  · rw [Int.ModEq, h, h3]; rfl

/-- **Periodicity of `c (2 ^ n) mod 4`** (Conjecture 6.12, second statement):
$c(2^{n+4}) \equiv c(2^n) \pmod 4$ for every $n \ge 2$. -/
theorem conjecture_6_12_periodic (n : ℕ) (hn : 2 ≤ n) :
    c (2 ^ (n + 4)) ≡ c (2 ^ n) [ZMOD 4] := by
  rw [Int.ModEq, conjecture_6_12_mod_four (n + 4) (by omega),
    conjecture_6_12_mod_four n hn, show (n + 4) % 4 = n % 4 by omega]

/-! ### Sanity checks on small values -/

example : c 4 = -2 := c_four
example : c 8 = 1 := c_eight
example : c 16 = 0 := by
  unfold c divisorCount
  have hsqrt : Nat.sqrt (16 - 1) = 3 := nat_sqrt_eq (by decide) (by decide)
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by ext x; simp; omega
  rw [hsqrt, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hd15 : (Nat.divisors 15).card = 4 := by
    have hset : Nat.divisors 15 = {1, 3, 5, 15} := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        have hle : d ≤ 15 := Nat.le_of_dvd (by decide) h.1
        have hpos : 1 ≤ d := Nat.pos_of_dvd_of_pos h.1 (by decide)
        interval_cases d <;> simp_all
      · rintro (rfl | rfl | rfl | rfl) <;> decide
    rw [hset]; decide
  have hd12 : (Nat.divisors 12).card = 6 := by
    have h := divisorCount_two_pow_mul_odd 2 (by decide : Odd 3)
    have hd3 : (Nat.divisors 3).card = 2 := by
      rw [Nat.Prime.divisors (by decide : Nat.Prime 3)]
      decide
    simpa [divisorCount, hd3] using h
  have hd7 : (Nat.divisors 7).card = 2 := by
    rw [Nat.Prime.divisors (by decide : Nat.Prime 7)]
    decide
  norm_num [hd15, hd12, hd7]

end OverpartitionParityBias


