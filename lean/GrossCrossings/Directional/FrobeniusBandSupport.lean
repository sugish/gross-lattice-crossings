import GrossCrossings.Directional.FrobeniusBandWeak
import Mathlib.RingTheory.Radical.NatInt

/-!
# Dependence of the prime-band statistic on distinct primes

Each prime in a band contributes at most r! to the weighted sum,
independently of its multiplicity in q and of the threshold.
-/

namespace GrossCrossings.Directional.FrobeniusBandWeak

open FrobeniusPrimeBand

/-- In particular, a uniform bound on the number of distinct prime divisors
gives a uniform bound for each fixed order. -/
theorem P_le_factorial_mul_card (r q : ℕ) :
    P r q ≤ (r.factorial : ℝ) * q.primeFactors.card := by
  apply csSup_le (Set.nonempty_Ici.image _)
  rintro _ ⟨u, hu, rfl⟩
  have hfact : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hpow := Real.pow_div_factorial_le_exp u (zero_le_one.trans hu) r
  simp only [M, Finset.mul_sum]
  calc
    _ ≤ ∑ _p ∈ band q (Real.exp u), (r.factorial : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have he : Real.exp u ≤ p := (Finset.mem_filter.mp hp).2.1
      rw [← mul_div_assoc, mul_one, div_le_iff₀ ((Real.exp_pos u).trans_le he), mul_comm]
      exact (div_le_iff₀ hfact).mp (hpow.trans he)
    _ = (r.factorial : ℝ) * (band q (Real.exp u)).card := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (r.factorial : ℝ) * q.primeFactors.card :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hfact.le

/-- Removing all repeated prime factors preserves the entire supremum. -/
theorem P_radical (r q : ℕ) :
    P r (UniqueFactorizationMonoid.radical q) = P r q := by
  simp only [P, M, band, Nat.primeFactors_radical]

end GrossCrossings.Directional.FrobeniusBandWeak
