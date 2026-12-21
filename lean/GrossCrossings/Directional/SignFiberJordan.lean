import GrossCrossings.Directional.FrobeniusProduct
import Mathlib.Data.Nat.Totient

/-!
# Jordan's second totient counts primitive residue pairs

Sieve by one prime at a time, retaining the requirement that both
coordinates are divisible by d. A prime meeting this partial sieve
removes exactly the pairs with the extra common factor.
-/

namespace GrossCrossings.Directional.SignFiberJordan

open Finset

variable {N d : ℕ}

private def sift (N d : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun x =>
    d ∣ x.1 ∧ d ∣ x.2 ∧ ∀ p ∈ S, ¬(p ∣ x.1 ∧ p ∣ x.2)

private theorem sift_card (hN : 0 < N) (S : Finset ℕ) (hS : S ⊆ N.primeFactors)
    (hd : d ∣ N) (hc : ∀ p ∈ S, ¬p ∣ d) :
    ((sift N d S).card : ℝ) =
      ((N : ℝ) / d) ^ 2 * ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    have h : sift N d ∅ =
        ((range N).filter fun a => d ∣ a) ×ˢ ((range N).filter fun b => d ∣ b) := by
      ext x
      simp only [sift, mem_product, mem_filter, notMem_empty, IsEmpty.forall_iff,
        forall_const, and_true]
      tauto
    rw [h, card_product, Nat.cast_mul, FrobeniusProduct.count_dvd hN hd, prod_empty,
      mul_one, sq]
  | @insert p S hp ih =>
    obtain ⟨hpN, hs⟩ := insert_subset_iff.mp hS
    have pp := Nat.prime_of_mem_primeFactors hpN
    have hpd := hc p (mem_insert_self p S)
    have hcop := (pp.coprime_iff_not_dvd.mpr hpd).symm
    have hc' : ∀ q ∈ S, ¬q ∣ d := fun q hq => hc q (mem_insert_of_mem hq)
    have hdp := hcop.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_of_mem_primeFactors hpN)
    have hcp : ∀ q ∈ S, ¬q ∣ d * p := by
      intro q hq h
      have pq := Nat.prime_of_mem_primeFactors (hs hq)
      rcases pq.dvd_mul.mp h with h | h
      · exact hc' q hq h
      · exact hp ((Nat.prime_dvd_prime_iff_eq pq pp).mp h ▸ hq)
    have he (x : ℕ) : d * p ∣ x ↔ d ∣ x ∧ p ∣ x :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    let P (x : ℕ × ℕ) := p ∣ x.1 ∧ p ∣ x.2
    have h₁ : (sift N d S).filter P = sift N (d * p) S := by
      ext x
      simp only [sift, mem_filter, P, he]
      tauto
    have h₂ : ((sift N d S).filter fun x => ¬P x) = sift N d (insert p S) := by
      ext x
      simp only [sift, mem_filter, P, forall_mem_insert]
      tauto
    have hpart := card_filter_add_card_filter_not (s := sift N d S) P
    rw [h₁, h₂] at hpart
    have hreal : ((sift N (d * p) S).card : ℝ) + (sift N d (insert p S)).card =
        (sift N d S).card := by exact_mod_cast hpart
    rw [ih hs hdp hcp, ih hs hd hc'] at hreal
    rw [eq_sub_of_add_eq' hreal, Nat.cast_mul, prod_insert hp]
    simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring

/-- The residue classes in the square [0,N)² with no common prime divisor of N. -/
def primitivePairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (range N ×ˢ range N).filter fun x => Nat.gcd x.1 (Nat.gcd x.2 N) = 1

private theorem sift_full (hN : 0 < N) : sift N 1 N.primeFactors = primitivePairs N := by
  ext x
  simp only [sift, primitivePairs, mem_filter, one_dvd, true_and]
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨ha, hbN⟩ := Nat.dvd_gcd_iff.mp hd
    obtain ⟨hb, hn⟩ := Nat.dvd_gcd_iff.mp hbN
    exact h p (hp.mem_primeFactors hn hN.ne') ⟨ha, hb⟩
  · intro h p hp hab
    have pd := Nat.dvd_gcd hab.1 (Nat.dvd_gcd hab.2 (Nat.dvd_of_mem_primeFactors hp))
    rw [h] at pd
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one pd

/-- The Jordan product for all positive moduli, including N = 1. -/
theorem card_primitivePairs (hN : 0 < N) :
    ((primitivePairs N).card : ℝ) =
      (N : ℝ) ^ 2 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  have h := sift_card hN N.primeFactors (by rfl) (one_dvd N)
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).not_dvd_one)
  simpa only [sift_full hN, Nat.cast_one, div_one] using h

/-- Factoring the Jordan product separates the choices at second coordinate zero. -/
theorem card_eq_totient_mul (hN : 0 < N) :
    ((primitivePairs N).card : ℝ) = (N.totient : ℝ) *
      ((N : ℝ) * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℝ))) := by
  have hφ : (N.totient : ℝ) =
      (N : ℝ) * ∏ p ∈ N.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have e := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors N)
    push_cast at e
    exact e
  rw [card_primitivePairs hN, hφ, mul_mul_mul_comm (N : ℝ), ← sq, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl ?_
  intro p _
  simp only [one_div, ← inv_pow]
  ring

theorem card_pos (hN : 0 < N) : 0 < (primitivePairs N).card := by
  suffices (0 : ℝ) < ((primitivePairs N).card : ℝ) by exact_mod_cast this
  rw [card_eq_totient_mul hN]
  have ht := Nat.totient_pos.mpr hN
  exact mul_pos (by positivity) (mul_pos (by positivity) (prod_pos fun p _ => by positivity))

end GrossCrossings.Directional.SignFiberJordan
