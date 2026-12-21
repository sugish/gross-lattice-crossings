import GrossCrossings.Directional.FrobeniusMertens
import GrossCrossings.Directional.FrobeniusParts
import GrossCrossings.Directional.FrobeniusProduct

/-!
# Exponential moment of the first small prime occurrences

The average is a finite Euler product over the prime divisors with
log p ≤ A. The product identity applies even to prime powers.
-/

namespace GrossCrossings.Directional.FrobeniusSmall

open Finset Real FrobeniusParts

/-- Exact product for the first occurrence term. The exponent zero
in the sum over increments corresponds to divisibility by p. -/
theorem exp_X1_eq {q : ℕ} (hq : 0 < q) (A : ℝ) :
    (∑ t ∈ range q, exp (X1 q A t / A)) =
      (q : ℝ) * ∏ p ∈ q.primeFactors.filter (fun p : ℕ => log p ≤ A),
        (1 + (exp (log p / A) - 1) / p) := by
  let b : ℕ → ℕ → ℝ :=
    fun p j => if j = 0 ∧ log p ≤ A then exp (log p / A) - 1 else 0
  have hmem (p : ℕ) (hp : p ∈ q.primeFactors) : 0 ∈ range (q.factorization p) := by
    rw [mem_range, Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp
  refine Eq.trans ?_ ((FrobeniusProduct.sum_prod' hq b).trans ?_)
  · apply sum_congr rfl
    intro t _
    rw [X1, div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
    apply prod_congr rfl
    intro p hp
    rw [sum_eq_single_of_mem 0 (hmem p hp)]
    · by_cases hd : p ∣ t <;> by_cases hl : log p ≤ A <;>
        simp [hd, hl, b, div_eq_mul_inv]
    · intro j _ hj
      simp [b, hj]
  · rw [prod_filter]
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [sum_eq_single_of_mem 0 (hmem p hp)]
    · by_cases hl : log p ≤ A <;> simp [b, hl]
    · intro j _ hj
      simp [b, hj]

/-- The exponential moment with the explicit constant exp 4. -/
theorem exp_X1_le_four {q : ℕ} {A : ℝ} (hq : 0 < q) (hA : 1 ≤ A) :
    (∑ t ∈ range q, exp (X1 q A t / A)) ≤ (q : ℝ) * exp 4 := by
  rw [exp_X1_eq hq A]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  refine le_trans ?_ (exp_le_exp.mpr (FrobeniusMertens.exp_sum_le_four q hA))
  rw [Real.exp_sum]
  apply prod_le_prod
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hlog : 0 ≤ log p := log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have h := one_le_exp (div_nonneg hlog (zero_le_one.trans hA))
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg _))
  · intro p _
    rw [add_comm]
    exact add_one_le_exp _

theorem exp_X1 {q : ℕ} {A : ℝ} (hq : 0 < q) (hA : 1 ≤ A) :
    (∑ t ∈ range q, exp (X1 q A t / A)) ≤ (q : ℝ) * exp 6 :=
  (exp_X1_le_four hq hA).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by norm_num)) (Nat.cast_nonneg _))

end GrossCrossings.Directional.FrobeniusSmall
