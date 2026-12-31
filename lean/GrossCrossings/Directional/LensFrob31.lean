import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Ring

/-! A homogeneous correction for the prime power expansion of three summands. -/

namespace GrossCrossings.Directional.LensFrob31

open Finset

variable {R : Type*} [CommRing R] {p : ℕ}

/-- Divide the mixed binomial coefficients in ℕ before mapping them into the ring. -/
def pairCorrection (p : ℕ) (X Y : R) : R :=
  ∑ k ∈ Ioo 0 p, X ^ k * Y ^ (p - k) * ↑(p.choose k / p)

theorem pairCorrection_mem {X Y : R} (I : Ideal R)
    (h : ∀ k l : ℕ, k + l = p → X ^ k * Y ^ l ∈ I) :
    pairCorrection p X Y ∈ I := by
  apply I.sum_mem
  intro k hk
  have hkp := (mem_Ioo.mp hk).2
  exact I.mul_mem_right _ (h k (p - k) (by omega))

/-- The same correction works for every ideal containing the degree-p monomials.
No cancellation of the prime in the ring is required. -/
theorem exists_correction (hp : p.Prime) (X Y E : R) :
    ∃ D : R, (X + Y + E) ^ p - X ^ p - Y ^ p = E ^ p + (p : R) * D ∧
      ∀ I : Ideal R, (∀ k l j : ℕ, k + l + j = p → X ^ k * Y ^ l * E ^ j ∈ I) → D ∈ I := by
  refine ⟨pairCorrection p X Y + pairCorrection p (X + Y) E, ?_, ?_⟩
  · rw [add_pow_prime_eq' hp (X + Y) E, add_pow_prime_eq' hp X Y]
    unfold pairCorrection
    ring
  · intro I hI
    apply I.add_mem
    · apply pairCorrection_mem
      intro k l hkl
      simpa only [pow_zero, mul_one] using hI k l 0 (by omega)
    · apply pairCorrection_mem
      intro m j hmj
      rw [add_pow, sum_mul]
      apply I.sum_mem
      intro k hk
      have hkm := mem_range.mp hk
      rw [mul_right_comm]
      exact I.mul_mem_right _ (hI k (m - k) j (by omega))

#print axioms exists_correction

end GrossCrossings.Directional.LensFrob31
