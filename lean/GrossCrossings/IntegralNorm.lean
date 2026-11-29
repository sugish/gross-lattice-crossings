import Mathlib.Algebra.Quaternion
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Localization.FractionRing

/-! The reduced norm of an integral rational quaternion is an integer. -/

namespace GrossCrossings.OrderNorm

open Polynomial

/-- A monic polynomial with integer coefficients annihilating an element
also annihilates its conjugate, even in a noncommutative star ring. -/
theorem integral_star {B : Type*} [Ring B] [StarRing B] {x : B}
    (hx : IsIntegral ℤ x) : IsIntegral ℤ (star x) := by
  obtain ⟨P,hm,hx⟩ := hx
  refine ⟨P,hm,?_⟩
  have hy := congrArg star hx
  rw [star_zero] at hy
  rw [Polynomial.eval₂_eq_sum_range] at hy ⊢
  rw [star_sum] at hy
  convert hy using 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [star_mul, star_pow, eq_intCast, star_intCast]
  exact Int.cast_commute _ _

open scoped IsMulCommutative in
/-- For commuting elements the two integrality witnesses can be multiplied
inside the commutative subalgebra they generate. -/
theorem integral_mul_of_commute {B : Type*} [Ring B] {x y : B}
    (hxy : Commute x y) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    IsIntegral ℤ (x*y) := by
  let U := Algebra.adjoin ℤ ({x,y} : Set B)
  have : IsMulCommutative U := Algebra.isMulCommutative_adjoin ℤ (by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact hxy.eq
    · exact hxy.symm.eq
    · rfl)
  let x' : U := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let y' : U := ⟨y, Algebra.subset_adjoin (by simp)⟩
  have hx' : IsIntegral ℤ x' := (isIntegral_algHom_iff U.val Subtype.val_injective).mp hx
  have hy' : IsIntegral ℤ y' := (isIntegral_algHom_iff U.val Subtype.val_injective).mp hy
  exact map_isIntegral_int U.val (hx'.mul hy')

/-- Absolute integrality implies that the scalar reduced norm of a
rational quaternion is in the image of the integers. -/
theorem reducedNorm_of_isIntegral {a b c : ℚ} {x : QuaternionAlgebra ℚ a b c}
    (hx : IsIntegral ℤ x) : ∃ z : ℤ, (z : ℚ) = (x * star x).re := by
  have hn := integral_mul_of_commute (show Commute (star x) x from star_comm_self).symm
    hx (integral_star hx)
  rw [QuaternionAlgebra.mul_star_eq_coe x] at hn
  have hr : IsIntegral ℤ (x*star x).re :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := QuaternionAlgebra ℚ a b c)
      (RingHom.injective _)).mp hn
  exact IsIntegrallyClosed.algebraMap_eq_of_integral hr

/-- Every element of a subring finite as an integer module has integral
reduced norm.  This applies to any quaternion order, including overorders. -/
theorem reducedNorm_integral {a b c : ℚ} (S : Subring (QuaternionAlgebra ℚ a b c))
    [Module.Finite ℤ S] (x : QuaternionAlgebra ℚ a b c) (hx : x ∈ S) :
    ∃ z : ℤ, (z : ℚ) = (x * star x).re :=
  reducedNorm_of_isIntegral (map_isIntegral_int S.subtype (IsIntegral.of_finite ℤ (⟨x,hx⟩ : S)))

end GrossCrossings.OrderNorm
