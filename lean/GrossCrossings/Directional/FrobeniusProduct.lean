import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Products of local weights at a fixed modulus

Sum the local factors over complete residue systems. In the induction
we may already require divisibility by d, a divisor of q coprime to
the primes still to be processed. Each new power multiplies that
divisor and removes the corresponding factor from the product.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusProduct

variable {q d : ℕ}

/-- Count the multiples of d in a complete residue system, including zero. -/
theorem count_dvd (hq : 0 < q) (hd : d ∣ q) :
    ((#((range q).filter (fun t => d ∣ t))) : ℝ) = (q : ℝ) / d := by
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  have hc : #(range (q / d)) = #((range q).filter (fun t => d ∣ t)) := by
    refine card_bij (fun a _ => d * a) ?_ ?_ ?_
    · intro a ha
      refine mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
      exact ((Nat.mul_lt_mul_left hd₀).mpr (mem_range.mp ha)).trans_eq (Nat.mul_div_cancel' hd)
    · intro a _ b _ he
      exact Nat.eq_of_mul_eq_mul_left hd₀ he
    · intro t ht
      obtain ⟨htq, a, rfl⟩ := mem_filter.mp ht
      refine ⟨a, mem_range.mpr ?_, rfl⟩
      apply (Nat.mul_lt_mul_left hd₀).mp
      rw [Nat.mul_div_cancel' hd]
      exact mem_range.mp htq
  rw [← hc, card_range]
  apply (eq_div_iff (by positivity : (d : ℝ) ≠ 0)).mpr
  exact_mod_cast Nat.div_mul_cancel hd

private noncomputable def weight (q : ℕ) (b : ℕ → ℕ → ℝ) (t p : ℕ) : ℝ :=
  1 + ∑ j ∈ range (q.factorization p), if p ^ (j + 1) ∣ t then b p j else 0

private noncomputable def localMean (q : ℕ) (b : ℕ → ℕ → ℝ) (p : ℕ) : ℝ :=
  1 + ∑ j ∈ range (q.factorization p), b p j / (p : ℝ) ^ (j + 1)

private lemma expand_one {p : ℕ} (hp : p.Prime) (hpd : ¬p ∣ d)
    (q : ℕ) (b : ℕ → ℕ → ℝ) (t : ℕ) (z : ℝ) :
    (if d ∣ t then weight q b t p * z else 0) =
      (if d ∣ t then z else 0) + ∑ j ∈ range (q.factorization p),
        b p j * (if d * p ^ (j + 1) ∣ t then z else 0) := by
  unfold weight
  rw [add_mul, one_mul, Finset.sum_mul]
  by_cases hd : d ∣ t
  · rw [if_pos hd, if_pos hd]
    congr 1
    apply sum_congr rfl
    intro j _
    have he : d * p ^ (j + 1) ∣ t ↔ p ^ (j + 1) ∣ t :=
      ⟨fun h => dvd_trans (dvd_mul_left _ _) h, fun h =>
        ((hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right _).mul_dvd_of_dvd_of_dvd hd h⟩
    simp only [he, ite_mul, zero_mul, mul_ite, mul_zero]
  · rw [if_neg hd, if_neg hd, zero_add]
    symm
    apply sum_eq_zero
    intro j _
    have h : ¬ d * p ^ (j + 1) ∣ t := fun h => hd (dvd_trans (dvd_mul_right _ _) h)
    rw [if_neg h, mul_zero]

private lemma weighted (hq : 0 < q) (b : ℕ → ℕ → ℝ)
    (S : Finset ℕ) (hS : S ⊆ q.primeFactors) (hd : d ∣ q) (hc : ∀ p ∈ S, ¬p ∣ d) :
    (∑ t ∈ range q, if d ∣ t then ∏ p ∈ S, weight q b t p else 0) =
      (q : ℝ) / d * ∏ p ∈ S, localMean q b p := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty, mul_one]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact count_dvd hq hd
  | @insert p S hp ih =>
    obtain ⟨hpq, hs⟩ := insert_subset_iff.mp hS
    have hprime := Nat.prime_of_mem_primeFactors hpq
    have hpd := hc p (mem_insert_self p S)
    have hc' : ∀ l ∈ S, ¬l ∣ d := fun l hl => hc l (mem_insert_of_mem hl)
    have hstep (j : ℕ) (hj : j ∈ range (q.factorization p)) :
        (∑ t ∈ range q, if d * p ^ (j + 1) ∣ t then ∏ l ∈ S, weight q b t l else 0) =
          (q : ℝ) / (d * p ^ (j + 1) : ℕ) * ∏ l ∈ S, localMean q b l := by
      apply ih hs
      · have hdiv := (hprime.pow_dvd_iff_le_factorization hq.ne').mpr
          (Nat.succ_le_of_lt (mem_range.mp hj))
        exact ((hprime.coprime_iff_not_dvd.mpr hpd).symm.pow_right _).mul_dvd_of_dvd_of_dvd hd hdiv
      · intro l hl h
        have hlp := Nat.prime_of_mem_primeFactors (hs hl)
        rcases hlp.dvd_mul.mp h with h | h
        · exact hc' l hl h
        · have he := (Nat.prime_dvd_prime_iff_eq hlp hprime).mp (hlp.dvd_of_dvd_pow h)
          exact hp (he ▸ hl)
    simp only [prod_insert hp, expand_one hprime hpd, sum_add_distrib]
    rw [ih hs hd hc', sum_comm]
    simp only [← Finset.mul_sum]
    unfold localMean
    rw [add_mul, one_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [hstep j hj, Nat.cast_mul, Nat.cast_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, localMean]
    ring

/-- Factorization of the sum without any sign condition on the increments. -/
theorem sum_prod' (hq : 0 < q) (b : ℕ → ℕ → ℝ) :
    (∑ t ∈ range q, ∏ p ∈ q.primeFactors,
      (1 + ∑ j ∈ range (q.factorization p), if p ^ (j + 1) ∣ t then b p j else 0)) =
      (q : ℝ) * ∏ p ∈ q.primeFactors,
        (1 + ∑ j ∈ range (q.factorization p), b p j / (p : ℝ) ^ (j + 1)) := by
  have hc : ∀ p ∈ q.primeFactors, ¬p ∣ 1 :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).not_dvd_one
  simpa only [weight, localMean, one_dvd, if_true, Nat.cast_one, div_one] using
    weighted hq b q.primeFactors (Finset.Subset.refl _) (one_dvd q) hc

/-- The common product formula for both exponential-moment estimates. -/
theorem sum_prod (hq : 0 < q) (b : ℕ → ℕ → ℝ) (_hb : ∀ p j, 0 ≤ b p j) :
    (∑ t ∈ range q, ∏ p ∈ q.primeFactors,
      (1 + ∑ j ∈ range (q.factorization p), if p ^ (j + 1) ∣ t then b p j else 0)) =
      (q : ℝ) * ∏ p ∈ q.primeFactors,
        (1 + ∑ j ∈ range (q.factorization p), b p j / (p : ℝ) ^ (j + 1)) :=
  sum_prod' hq b

end GrossCrossings.Directional.FrobeniusProduct
