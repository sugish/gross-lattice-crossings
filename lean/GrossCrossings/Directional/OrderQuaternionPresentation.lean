import GrossCrossings.Directional.GrossRationalRank
import GrossCrossings.Directional.OrderPurePair
import GrossCrossings.Directional.QuaternionPresentation

/-!
# A quaternion presentation from the integral trace basis

The rational algebra of a positive-discriminant trace basis has a
presentation by two negative integral parameters. The standard
generators can be chosen inside the order. A second order contained
in this rational algebra generates the same algebra.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring

variable {p : ℕ} {S T : Subring H}

/-- The equivalence sends the standard generators to pure elements
of the original order. The parameter p need only be positive. -/
theorem order_quaternion_generators (hp : 0 < p) (O : TraceBasis p S) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    ∃ e : QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
        Algebra.adjoin ℚ (S : Set H),
      (e ⟨0, 1, 0, 0⟩ : H) ∈ S ∧ (e ⟨0, 0, 1, 0⟩ : H) ∈ S ∧
      (e ⟨0, 1, 0, 0⟩ : H).re = 0 ∧ (e ⟨0, 0, 1, 0⟩ : H).re = 0 := by
  obtain ⟨a,b,i,j,ha,hb,hi,hj,_,_,hi0,hj0,hi2,hj2,hij⟩ := order_pure_pair hp O
  let A := Algebra.adjoin ℚ (S : Set H)
  have hiA : i ∈ A := Algebra.subset_adjoin hi
  have hjA : j ∈ A := Algebra.subset_adjoin hj
  refine ⟨a,b,ha,hb,quaternionPresentation A (rational_finrank O)
    ha hb hiA hjA hi2 hj2 hij,?_⟩
  rw [quaternionPresentation_i, quaternionPresentation_j]
  exact ⟨hi,hj,hi0,hj0⟩

/-- No generators or dimension hypothesis have to be given separately. -/
theorem order_quaternion_presentation (hp : 0 < p) (O : TraceBasis p S) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
        Algebra.adjoin ℚ (S : Set H)) := by
  obtain ⟨a,b,ha,hb,e,_⟩ := order_quaternion_generators hp O
  exact ⟨a,b,ha,hb,⟨e⟩⟩

/-- One quaternion presentation for the common rational algebra.
Only the inclusion of the second order in the first algebra is needed. -/
theorem common_quaternion_presentation (hp : 0 < p)
    (O : TraceBasis p S) (U : TraceBasis p T)
    (ht : (T : Set H) ⊆ Algebra.adjoin ℚ (S : Set H)) :
    Algebra.adjoin ℚ (T : Set H) = Algebra.adjoin ℚ (S : Set H) ∧
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
        Algebra.adjoin ℚ (S : Set H)) :=
  ⟨same_algebra O U ht, order_quaternion_presentation hp O⟩

end GrossCrossings.Directional.GrossBridge
