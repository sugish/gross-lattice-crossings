import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Common divisors and the removed prime column

E₁ and E₃ contain all entries of the two dilates, including
cofactor w = 1. The cofactor bound is built into those sets.
An anchor has a positive cofactor n. The finite identities count
ordered pairs and do not impose independence on the two entries.
-/

namespace GrossCrossings.Directional.CrossDilates

open Finset ArithmeticFunction

noncomputable section

variable {ι κ : Type*}

/-- Möbius over divisors of one anchor, keeping the other
divisibility test inside the sum. -/
theorem common_divisors (w n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, if d ∣ w then (moebius d : ℝ) else 0) =
      if w.Coprime n then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hs : n.divisors.filter (fun d => d ∣ w) = (w.gcd n).divisors := by
    ext d
    simp [Nat.mem_divisors, hn.ne', (Nat.gcd_pos_of_pos_right w hn).ne',
      Nat.dvd_gcd_iff, and_comm]
  rw [hs]
  have hm : (∑ d ∈ (w.gcd n).divisors, moebius d) =
      if w.gcd n = 1 then (1 : ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [← Int.cast_sum, hm]
  simp [Nat.Coprime]

def column (E : Finset ι) (w : ι → ℕ) (t : ι → ℝ) (d : ℕ) : ℝ :=
  ∑ e ∈ E, if d ∣ w e then t e else 0

def partners (E : Finset ι) (w : ι → ℕ) (t : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ e ∈ E, if (w e).Coprime n then t e else 0

def primeMass (E : Finset ι) (w : ι → ℕ) (t : ι → ℝ) : ℝ :=
  ∑ e ∈ E, if w e = 1 then t e else 0

def trim (E : Finset ι) (w : ι → ℕ) : Finset ι := E.filter (fun e => w e ≠ 1)

theorem expand_coprime (E : Finset ι) (w : ι → ℕ) (t : ι → ℝ)
    {n : ℕ} (hn : 0 < n) :
    partners E w t n =
      ∑ d ∈ n.divisors, (moebius d : ℝ) * column E w t d := by
  unfold partners column
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h := congrArg (fun x : ℝ => x * t e) (common_divisors (w e) n hn)
  simpa only [sum_mul, ite_mul, mul_ite, zero_mul, mul_zero, one_mul] using h.symm

/-- The contribution at w = 1 changes only column d = 1. -/
theorem remove_one (E : Finset ι) (w : ι → ℕ) (t : ι → ℝ) (d : ℕ) :
    column (trim E w) w t d =
      column E w t d - if d = 1 then primeMass E w t else 0 := by
  unfold column trim primeMass
  rw [sum_filter]
  by_cases hd : d = 1
  · rw [if_pos hd, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : w e = 1 <;> simp [hd, h]
  · rw [if_neg hd, sub_zero]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : w e = 1 <;> simp [hd, h]

theorem anchor_identity (E₁ E₃ : Finset ι) (w : ι → ℕ) (t : ι → ℝ)
    {n : ℕ} (hn : 0 < n) :
    partners E₃ w t n - partners (trim E₁ w) w t n =
      primeMass E₁ w t + ∑ d ∈ n.divisors, (moebius d : ℝ) *
        (column E₃ w t d - column E₁ w t d) := by
  rw [expand_coprime _ _ _ hn, expand_coprime _ _ _ hn, ← sum_sub_distrib]
  have ha : primeMass E₁ w t =
      ∑ d ∈ n.divisors, if d = 1 then (moebius d : ℝ) * primeMass E₁ w t else 0 := by
    simp [Nat.mem_divisors, hn.ne']
  rw [ha, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [remove_one]
  split <;> ring

theorem anchor_error (E₁ E₃ : Finset ι) (w : ι → ℕ) (t : ι → ℝ)
    {n : ℕ} (hn : 0 < n) :
    |partners E₃ w t n - partners (trim E₁ w) w t n - primeMass E₁ w t| ≤
      ∑ d ∈ n.divisors, |column E₃ w t d - column E₁ w t d| := by
  rw [anchor_identity E₁ E₃ w t hn, add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun d _ => ?_
  have h : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

/-- Divisibility and normalization after dilation use the full lcm.
No coprimality between a and the three divisors is required. -/
theorem dilate (a d l j w : ℕ) (ha : a ≠ 0) :
    (a * (d.lcm (l.lcm j)) ∣ a * w ↔ d ∣ w ∧ l ∣ w ∧ j ∣ w) ∧
    (2 : ℝ) * a / ((a * w : ℕ) : ℝ) = 2 / (w : ℝ) := by
  constructor
  · rw [Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero ha),
      Nat.lcm_dvd_iff, Nat.lcm_dvd_iff]
  · have h : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    rw [Nat.cast_mul]
    field_simp

/-- After dropping further partners, keep their errors distinct
from the errors in the sums over multiples. -/
theorem good_anchor (E₁ E₃ : Finset ι) (w : ι → ℕ) (t : ι → ℝ)
    {n : ℕ} (hn : 0 < n) {p₃ p₁ ε₃ ε₁ : ℝ}
    (h₃ : |p₃ - partners E₃ w t n| ≤ ε₃)
    (h₁ : |p₁ - partners (trim E₁ w) w t n| ≤ ε₁) :
    |p₃ - p₁ - primeMass E₁ w t| ≤
      (∑ d ∈ n.divisors, |column E₃ w t d - column E₁ w t d|) + ε₃ + ε₁ := by
  have h := abs_le.mp (anchor_error E₁ E₃ w t hn)
  obtain ⟨h3l, h3r⟩ := abs_le.mp h₃
  obtain ⟨h1l, h1r⟩ := abs_le.mp h₁
  apply abs_le.mpr
  constructor <;> linarith only [h.1, h.2, h3l, h3r, h1l, h1r]

def pairTotal (S : Finset κ) (A : κ → Finset ι) (N : ℝ)
    (t : ι → ℝ) (p : κ → ι → ℝ) : ℝ :=
  N * ∑ i ∈ S, ∑ a ∈ A i, t a * p i a

/-- If P₃ and P₁ are good partner masses, then T₃ − T₁ is C times
the prime mass, up to the conditional and normalization errors. -/
theorem bilinear (S : Finset κ) (A : κ → Finset ι) (t : ι → ℝ)
    (P₃ P₁ : κ → ι → ℝ) (b : κ → ℝ) {N C ε ε₅ : ℝ}
    (ht : ∀ i ∈ S, ∀ a ∈ A i, 0 ≤ t a) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hgap : ∀ i ∈ S, ∀ a ∈ A i, |N * (P₃ i a - P₁ i a - b i)| ≤ ε)
    (h₅ : ∀ i ∈ S, |N * (∑ a ∈ A i, t a) - C| ≤ ε₅) :
    |pairTotal S A N t P₃ - pairTotal S A N t P₁ - C * (∑ i ∈ S, b i)| ≤
      ε * (∑ i ∈ S, ∑ a ∈ A i, t a) + ε₅ * (∑ i ∈ S, b i) := by
  unfold pairTotal
  rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib,
    mul_sum, mul_sum, ← sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  have hid :
      N * (∑ a ∈ A i, t a * P₃ i a) - N * (∑ a ∈ A i, t a * P₁ i a) - C * b i =
        (∑ a ∈ A i, t a * (N * (P₃ i a - P₁ i a - b i))) +
          (N * (∑ a ∈ A i, t a) - C) * b i := by
    rw [sub_mul, mul_assoc N (∑ a ∈ A i, t a), sum_mul,
      ← add_sub_assoc, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun a _ => by ring
  rw [hid]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [abs_mul, abs_of_nonneg (ht i hi a ha), mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hgap i hi a ha) (ht i hi a ha)
  · rw [abs_mul, abs_of_nonneg (hb i hi)]
    exact mul_le_mul_of_nonneg_right (h₅ i hi) (hb i hi)

end
end GrossCrossings.Directional.CrossDilates
