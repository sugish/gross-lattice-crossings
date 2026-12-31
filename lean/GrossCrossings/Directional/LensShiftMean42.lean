import GrossCrossings.Directional.LensSylowCount42
import GrossCrossings.Directional.LensTailMean42

/-!
# A uniform finite mean bound at orders with two different prime divisors

This concerns the shift of the first nonzero binomial coefficient.
No comparison or detection input about topological complexity is used.
-/

namespace GrossCrossings.Directional.LensSylow39

variable {N k : ℕ}

theorem shift_frequency (hN : 1 < N) (hk : 1 < k) (M : ℕ) :
    ((Finset.range M).filter fun m => k ≤ firstShift hN m).card *
      k ^ N.primeFactors.card ≤ M := by
  rw [tail_count hN hk]
  exact (Nat.mul_le_mul_left _ (period_bound N k)).trans (Nat.div_mul_le_self _ _)

theorem shift_mean (hN : 1 < N) (h : 2 ≤ N.primeFactors.card) (M : ℕ) :
    (∑ m ∈ Finset.range M, firstShift hN m) ≤ 2*M := by
  apply LensTailMean42.tail_mean
  intro k hk
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < k) h)).trans
    (shift_frequency hN hk M)

#print axioms shift_frequency
#print axioms shift_mean
end GrossCrossings.Directional.LensSylow39
