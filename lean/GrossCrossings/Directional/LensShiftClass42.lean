import GrossCrossings.Directional.LensShiftMean42
import GrossCrossings.Directional.LensShiftPrime42
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Classification of orders with a bounded mean first shift

At a prime power, the prefix of length `p ^ (a + C * p ^ a)` has
mean strictly greater than `C`. Two distinct prime factors suffice
for a uniform bound of two.
-/

namespace GrossCrossings.Directional.LensSylow39

private theorem growth {p : ℕ} (hp : p.Prime) (a C : ℕ) :
    let t := a + C * p ^ a
    C * p ^ t < p ^ t + (p - 1) * p ^ (t - a) * (t - a + 1) := by
  let s := C * p ^ a
  change C * p ^ (a + s) < _
  have h : C * p ^ (a + s) = p ^ s * s := by
    rw [pow_add, ← Nat.mul_assoc, Nat.mul_comm]
  rw [h, Nat.add_sub_cancel_left]
  have hl : p ^ s * s < p ^ s * (s + 1) :=
    mul_lt_mul_of_pos_left (Nat.lt_succ_self s) (pow_pos hp.pos _)
  have he : p ^ s ≤ (p - 1) * p ^ s :=
    Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)
  exact hl.trans_le ((Nat.mul_le_mul_right _ he).trans (Nat.le_add_left _ _))

theorem bounded_iff {N : ℕ} (hN : 1 < N) :
    (∃ C : ℕ, ∀ M : ℕ, (∑ m ∈ Finset.range M, firstShift hN m) ≤ C * M) ↔
      2 ≤ N.primeFactors.card := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hn
    have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hN)
    have hpow : IsPrimePow N := isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)
    obtain ⟨p, a, hp, ha, rfl⟩ := hpow
    rw [← Nat.prime_iff] at hp
    have h := hC (p ^ (a + C * p ^ a))
    rw [sum_firstShift_prime_pow hp ha (Nat.le_add_right _ _)] at h
    exact (growth hp a C).not_ge h
  · exact fun h => ⟨2, shift_mean hN h⟩

#print axioms bounded_iff

end GrossCrossings.Directional.LensSylow39
