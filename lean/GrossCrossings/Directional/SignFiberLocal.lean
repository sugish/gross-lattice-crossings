import GrossCrossings.Directional.SignFiberJordan
import GrossCrossings.Directional.SignFiberMaximum

/-!
# Local free-sign ratio

In the denominator use the exact count of primitive residue pairs.
The numerator counts the slices at vertical coordinates zero and,
when the order is even, one half. The theorem evaluates their numerical
totient formula for every positive order.
-/

namespace GrossCrossings.Directional.SignFiberLocal

open Finset SignFiberJordan SignFiberMaximum

/-- The two slices have sizes φ(N) and, for even N, 2φ(N/2). -/
def freeCount (N : ℕ) : ℕ :=
  N.totient + (if 2 ∣ N then 2 * (N / 2).totient else 0)

variable {N : ℕ}

/-- The Jordan product factors through the same psi as the maximum lemma. -/
theorem jordan_eq_totient_psi (hN : 0 < N) :
    (N : ℝ) ^ 2 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℝ) ^ 2) =
      (N.totient : ℝ) * psi N := by
  rw [← card_primitivePairs hN]
  exact card_eq_totient_mul hN

theorem psi_pos (hN : 0 < N) : 0 < psi N := by
  exact mul_pos (Nat.cast_pos.mpr hN) (prod_pos fun p _ ↦ by positivity)

/-- At an even order the Euler factor at two is already present. -/
theorem psi_double (hN : 0 < N) :
    psi (2 * N) = (if 2 ∣ N then (2 : ℝ) else 3) * psi N := by
  unfold psi
  rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) hN.ne', Nat.prime_two.primeFactors,
    singleton_union, Nat.cast_mul, Nat.cast_ofNat]
  by_cases h : 2 ∣ N
  · rw [if_pos h, insert_eq_of_mem (Nat.prime_two.mem_primeFactors h hN.ne'), mul_assoc]
  · have hn : 2 ∉ N.primeFactors := fun he ↦ h (Nat.dvd_of_mem_primeFactors he)
    rw [if_neg h, prod_insert hn, Nat.cast_ofNat]
    ring

/-- Clearing denominators separates the odd, twice-odd and four-divisible cases. -/
theorem freeCount_mul_psi (hN : 0 < N) :
    (freeCount N : ℝ) * psi (N / Nat.gcd N 2) = (primitivePairs N).card := by
  rw [card_eq_totient_mul hN]
  change (freeCount N : ℝ) * psi (N / Nat.gcd N 2) = (N.totient : ℝ) * psi N
  by_cases he : 2 ∣ N
  · rw [Nat.gcd_eq_right he, freeCount, if_pos he]
    obtain ⟨n, rfl⟩ := he
    have hn : 0 < n := by omega
    rw [show 2 * n / 2 = n by omega, psi_double hn]
    by_cases h : 2 ∣ n
    · rw [if_pos h, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h]
      push_cast
      ring
    · rw [if_neg h, Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two h]
      norm_num
      ring
  · have hg := (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm.gcd_eq_one
    rw [hg, Nat.div_one, freeCount, if_neg he, Nat.add_zero]

/-- Local probability expressed using the reduced order N / gcd(N,2). -/
theorem local_ratio (hN : 0 < N) :
    (freeCount N : ℝ) / (primitivePairs N).card = 1 / psi (N / Nat.gcd N 2) := by
  have hc : (0 : ℝ) < (primitivePairs N).card := Nat.cast_pos.mpr (card_pos hN)
  have hs : 0 < N / Nat.gcd N 2 :=
    Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left N 2)) (Nat.gcd_pos_of_pos_left 2 hN)
  rw [div_eq_div_iff hc.ne' (psi_pos hs).ne', one_mul]
  exact freeCount_mul_psi hN

end GrossCrossings.Directional.SignFiberLocal
