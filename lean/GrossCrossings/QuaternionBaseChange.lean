import GrossCrossings.Ambient
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Base extension of the explicit rational ambient quaternion algebra. -/

namespace GrossCrossings.QuaternionBaseChange

open scoped TensorProduct

abbrev localAlgebra (K : Type*) [Field K] (p : ℤ) := QuaternionAlgebra K (-15) 0 (-(p : K))

variable (K : Type*) [Field K] [CharZero K] (p : ℤ)

/-- Scalar inclusion in the basis 1, I, J, IJ. -/
private def coeffMap : Ambient.AlgebraAt p →ₐ[ℚ] localAlgebra K p where
  toFun q := ⟨(q.re : K), (q.imI : K), (q.imJ : K), (q.imK : K)⟩
  map_zero' := by apply QuaternionAlgebra.ext <;> simp
  map_one' := by apply QuaternionAlgebra.ext <;> simp
  map_add' _ _ := by apply QuaternionAlgebra.ext <;> simp
  map_mul' _ _ := by apply QuaternionAlgebra.ext <;> simp
  commutes' _ := by apply QuaternionAlgebra.ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The isomorphism identifies the actual scalar extension of the rational
algebra with the quaternion presentation obtained by casting its parameters. -/
noncomputable def algebraEquiv :
    (K ⊗[ℚ] Ambient.AlgebraAt p) ≃ₐ[K] localAlgebra K p := by
  let F := AlgHom.liftEquiv ℚ K _ _ (coeffMap K p)
  have hs : Function.Surjective F := by
    intro q
    refine ⟨q.re ⊗ₜ[ℚ] (1 : Ambient.AlgebraAt p) +
      q.imI ⊗ₜ[ℚ] (⟨0,1,0,0⟩ : Ambient.AlgebraAt p) +
      q.imJ ⊗ₜ[ℚ] (⟨0,0,1,0⟩ : Ambient.AlgebraAt p) +
      q.imK ⊗ₜ[ℚ] (⟨0,0,0,1⟩ : Ambient.AlgebraAt p), ?_⟩
    simp only [F, map_add, AlgHom.liftEquiv_tmul]
    apply QuaternionAlgebra.ext <;> simp [coeffMap]
  have hd : Module.finrank K (K ⊗[ℚ] Ambient.AlgebraAt p) = Module.finrank K (localAlgebra K p) := by
    rw [Module.finrank_baseChange, QuaternionAlgebra.finrank_eq_four, QuaternionAlgebra.finrank_eq_four]
  letI : Module.Finite K (K ⊗[ℚ] Ambient.AlgebraAt p) :=
    .of_basis ((QuaternionAlgebra.basisOneIJK (-15 : ℚ) 0 (-(p : ℚ))).baseChange K)
  exact AlgEquiv.ofBijective F ⟨(F.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩

end GrossCrossings.QuaternionBaseChange
