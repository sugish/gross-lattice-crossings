import GrossCrossings.Directional.LensPolyBase56

/-! # Coefficient convolution without an upper bound on the index -/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset

theorem convolution {R : Type} [CommRing R] (F : Polynomial R) (m a : ℕ) :
    (F * (1+X)^m).coeff a = ∑ j ∈ range (a+1), F.coeff j * (m.choose (a-j) : R) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_one_add_X_pow]

#print axioms convolution

end GrossCrossings.Directional.LensPoly56
