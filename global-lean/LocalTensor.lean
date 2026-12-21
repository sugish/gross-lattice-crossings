import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.Quaternion.BaseChange

/-! Scalar extension of a rational quaternion presentation. -/

open scoped TensorProduct

namespace GrossCrossings.Directional.GrossBridge

/-- After extending scalars to K, the prescribed algebra is the symbol
with the same negative integral parameters over K. -/
noncomputable def symbol_local_equiv (K : Type*) [Field K] [Algebra ℚ K]
    {A : Subalgebra ℚ (Quaternion ℝ)} {a b : ℕ}
    (e : QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ] A) :
    (K ⊗[ℚ] A) ≃ₐ[K] QuaternionAlgebra K (-(a : K)) 0 (-(b : K)) := by
  let f : (K ⊗[ℚ] A) ≃ₐ[K] (K ⊗[ℚ] QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ))) :=
    Algebra.TensorProduct.congr AlgEquiv.refl e.symm
  have hmap (n : ℕ) : algebraMap ℚ K (-(n : ℚ)) = -(n : K) := by
    rw [map_neg, map_natCast]
  rw [← hmap a, ← hmap b]
  exact f.trans (TauCeti.QuaternionAlgebra.baseChangeTwoParams ℚ K (-(a : ℚ)) (-(b : ℚ)))

end GrossCrossings.Directional.GrossBridge
