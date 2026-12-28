import GrossCrossings.Directional.PartnerScaleBox
import GrossCrossings.Directional.PartnerScaleMean
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp

/-!
# Elementary uniform lower bounds for the unit density of a partner

Ordering the distinct prime factors gives a telescoping bound. The
same argument applies to all positive denominators and gives a constant
bound when the least prime factor exceeds the number of distinct primes.
-/

open Filter Finset
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale

theorem product_bound (s : Finset ℕ) (k : ℕ) (hs : ∀ p ∈ s, k < p) :
    k * (∏ p ∈ s, p) ≤ (k + s.card) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha := hs a (mem_insert_self ..)
    have hn : a ∉ s := fun h => (hmax a h).false
    have hu : ∀ p ∈ s, k < p := fun p hp => hs p (mem_insert_of_mem hp)
    have hsub : s ⊆ Ico (k + 1) a := fun p hp => mem_Ico.mpr ⟨hu p hp, hmax p hp⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hlo : k + s.card ≤ a - 1 := by omega
    have he : a * (k + s.card) ≤ (k + (s.card + 1)) * (a - 1) := by
      calc
        a * (k + s.card) = (a - 1) * (k + s.card) + (k + s.card) := by
          rw [← Nat.succ_mul, show (a - 1).succ = a by omega]
        _ ≤ (a - 1) * (k + s.card) + (a - 1) := Nat.add_le_add_left hlo _
        _ = _ := by ring
    rw [prod_insert hn, prod_insert hn, card_insert_of_notMem hn]
    calc
      _ = a * (k * ∏ p ∈ s, p) := by ring
      _ ≤ a * ((k + s.card) * ∏ p ∈ s, (p - 1)) := Nat.mul_le_mul_left _ (ih hu)
      _ = a * (k + s.card) * ∏ p ∈ s, (p - 1) := by ring
      _ ≤ _ := by rw [← mul_assoc (k + (s.card + 1))]; exact Nat.mul_le_mul_right _ he

/-- Includes repeated prime factors and E = 1. -/
theorem totient_bound (E k : ℕ) (hk : ∀ p ∈ E.primeFactors, k < p) :
    k * E ≤ (k + E.primeFactors.card) * E.totient := by
  let s := E.primeFactors
  have hpos : 0 < ∏ p ∈ s, (p - 1) := Finset.prod_pos fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  apply le_of_mul_le_mul_right _ hpos
  change k * E * (∏ p ∈ E.primeFactors, (p - 1)) ≤
    (k + E.primeFactors.card) * E.totient * ∏ p ∈ E.primeFactors, (p - 1)
  rw [mul_assoc k E, ← Nat.totient_mul_prod_primeFactors E]
  convert Nat.mul_le_mul_left E.totient (product_bound E.primeFactors k hk) using 1 <;> ring

theorem totient_half (E : ℕ)
    (hrough : ∀ p ∈ E.primeFactors, E.primeFactors.card < p) :
    E ≤ 2 * E.totient := by
  have hk : 0 < E.primeFactors.card ∨ E.primeFactors.card = 0 := by omega
  rcases hk with hk | hk
  · apply le_of_mul_le_mul_left _ hk
    rw [← mul_assoc, Nat.mul_two]
    exact totient_bound E E.primeFactors.card hrough
  · have h := totient_bound E 1 fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [hk] at h
    omega

/-- This coarse prime-factor count is enough to absorb all loss in
one logarithm. -/
theorem card_log {E : ℕ} (hE : 0 < E) :
    (E.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log E := by
  have ht : 2 ^ E.primeFactors.card ≤ E := by
    calc
      _ = ∏ _ ∈ E.primeFactors, (2 : ℕ) := by rw [prod_const]
      _ ≤ ∏ p ∈ E.primeFactors, p := prod_le_prod (fun _ _ => Nat.zero_le _)
        fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ E := Nat.le_of_dvd hE (Nat.prod_primeFactors_dvd E)
  have hr : (2 : ℝ) ^ E.primeFactors.card ≤ E := by exact_mod_cast ht
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hr

theorem totient_log {E : ℕ} (hE : 0 < E) :
    Real.log 2 * E ≤ (Real.log 2 + Real.log E) * E.totient := by
  have h := totient_bound E 1 fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt
  have h' : (E : ℝ) ≤ (1 + E.primeFactors.card) * (E.totient : ℝ) := by
    rw [one_mul] at h
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left h' (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le).trans ?_
  rw [← mul_assoc, mul_add, mul_one, mul_comm _ (E.primeFactors.card : ℝ)]
  exact mul_le_mul_of_nonneg_right (add_le_add_right (card_log hE) _) (Nat.cast_nonneg _)

theorem totient_box {E : ℕ} {R : ℝ} (hR : 2 ≤ R) (hE : 0 < E)
    (hu : (E : ℝ) ≤ 2 * R ^ 2) :
    Real.log 2 * E ≤ 4 * Real.log R * E.totient := by
  have hr : 0 < R := by linarith
  have ht := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at ht
  push_cast at ht
  have h₂ := Real.log_le_log (by norm_num) hR
  exact (totient_log hE).trans (mul_le_mul_of_nonneg_right (by linarith only [ht, h₂])
    (Nat.cast_nonneg _))

end GrossCrossings.Directional.PartnerScale
