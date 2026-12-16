import GrossCrossings.Directional.IsometricCounts

/-!
# Reversing an integral Gram match

Suppose the columns of R represent three vectors in the right lattice.
Matching the full Gram matrix on the left already makes R a change of
integral basis. The extra matrix D in the last lemma allows a separate
choice of signs for these columns.
-/

open Matrix
namespace GrossCrossings.Directional

variable {p : ℕ} {M N R D : Mat}

/-- The representing columns form a unimodular basis. Its inverse gives
the isometry in the other direction, and all signed primitive counts agree. -/
theorem adjugate_isometry_transport (hp : 0 < p)
    (hM : M.det = 2*(p : ℤ)) (hN : N.det = 2*(p : ℤ))
    (he : M.adjugate = Rᵀ * N.adjugate * R) :
    IsUnit R.det ∧ N.adjugate = (R⁻¹)ᵀ * M.adjugate * R⁻¹ ∧ count M = count N := by
  have hu := Int.isUnit_iff.mpr (adjugate_isometry_det hp hN hM he)
  have hr := Matrix.mul_nonsing_inv R hu
  refine ⟨hu, ?_, (count_eq_of_isometry hu he).symm⟩
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hr,
    Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, hr, Matrix.mul_one]

/-- Orient a Gram match as required by the short-basis rigidity statement. -/
theorem gram_transport (hp : 0 < p)
    (hM : M.det = 2*(p : ℤ)) (hN : N.det = 2*(p : ℤ))
    (he : M.adjugate = Rᵀ * N.adjugate * R) :
    ∃ Q : Mat, N.adjugate = Qᵀ * M.adjugate * Q :=
  ⟨R⁻¹, (adjugate_isometry_transport hp hM hN he).2.1⟩

/-- The combined change of basis is automatically unimodular even
without a separate determinant check on the sign correction. -/
theorem signed_gram_transport (hp : 0 < p)
    (hM : M.det = 2*(p : ℤ)) (hN : N.det = 2*(p : ℤ))
    (he : M.adjugate = Dᵀ * (Rᵀ * N.adjugate * R) * D) :
    ∃ Q : Mat, N.adjugate = Qᵀ * M.adjugate * Q := by
  apply gram_transport (R := R * D) hp hM hN
  simp only [he, Matrix.transpose_mul, Matrix.mul_assoc]

end GrossCrossings.Directional
