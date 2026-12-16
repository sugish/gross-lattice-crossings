import Mathlib.Algebra.QuaternionBasis
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Algebra.Rat

/-!
# Presenting a four-dimensional rational algebra by two generators

Two anticommuting generators with strictly negative integral squares
give a quaternion presentation. The reduced norm in that presentation
is a positive definite quadratic form, so any unital algebra map from
it into a nontrivial rational algebra has trivial kernel.
-/

namespace GrossCrossings.Directional.GrossBridge

variable {a b : ℕ}

/-- A quaternion algebra with both parameters strictly negative admits
only injective unital maps into nontrivial rational algebras. -/
theorem definite_hom_injective {A : Type*} [Ring A] [Algebra ℚ A] [Nontrivial A]
    (ha : 0 < a) (hb : 0 < b)
    (f : QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) →ₐ[ℚ] A) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).2
  intro x hx
  have ha' : 0 < (a : ℚ) := Nat.cast_pos.mpr ha
  have hb' : 0 < (b : ℚ) := Nat.cast_pos.mpr hb
  have hnorm : (x * star x).re =
      x.re ^ 2 + a * x.imI ^ 2 + b * x.imJ ^ 2 + a * (b : ℚ) * x.imK ^ 2 := by
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
      QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
    ring
  have h0 : (x * star x).re = 0 := by
    apply (algebraMap ℚ A).injective
    rw [← f.commutes, map_zero]
    have hm : x * star x = algebraMap ℚ _ (x * star x).re :=
      QuaternionAlgebra.mul_star_eq_coe x
    rw [← hm, map_mul, hx, zero_mul]
  rw [hnorm, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h0
  simp only [mul_eq_zero, ha'.ne', hb'.ne', false_or, sq_eq_zero_iff] at h0
  exact QuaternionAlgebra.ext h0.1.1.1 h0.1.1.2 h0.1.2 h0.2

/-- The images of the two standard generators specify an equivalence
as soon as the target has rational dimension four. -/
noncomputable def quaternionEquiv (A : Type*) [Ring A] [Algebra ℚ A] [Nontrivial A]
    (h : Module.finrank ℚ A = 4) (i j : A) (ha : 0 < a) (hb : 0 < b)
    (hi : i * i = algebraMap ℚ A (-(a : ℚ)))
    (hj : j * j = algebraMap ℚ A (-(b : ℚ))) (hij : j * i = -(i * j)) :
    QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ] A := by
  let B : QuaternionAlgebra.Basis A (-(a : ℚ)) 0 (-(b : ℚ)) :=
    { i := i, j := j, k := i * j
      i_mul_i := by rw [hi, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]
      j_mul_j := hj.trans (Algebra.algebraMap_eq_smul_one _)
      i_mul_j := rfl
      j_mul_i := by rw [hij, zero_smul, zero_sub] }
  letI : Module.Finite ℚ A := Module.finite_of_finrank_pos (by rw [h]; decide)
  have hinj := definite_hom_injective ha hb B.liftHom
  refine AlgEquiv.ofBijective B.liftHom ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B.liftHom.toLinearMap) (by rw [QuaternionAlgebra.finrank_eq_four, h])).mp hinj

/-- Real-quaternion form of the presentation. The two elements can
be supplied directly as members of the original order. -/
noncomputable def quaternionPresentation (A : Subalgebra ℚ (Quaternion ℝ))
    (h : Module.finrank ℚ A = 4) (ha : 0 < a) (hb : 0 < b)
    {i j : Quaternion ℝ} (hi : i ∈ A) (hj : j ∈ A)
    (hi2 : i * i = -(a : Quaternion ℝ)) (hj2 : j * j = -(b : Quaternion ℝ))
    (hij : i * j = -(j * i)) :
    QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ] A := by
  refine quaternionEquiv A h ⟨i,hi⟩ ⟨j,hj⟩ ha hb ?_ ?_ ?_
  · rw [map_neg, map_natCast]
    exact Subtype.ext hi2
  · rw [map_neg, map_natCast]
    exact Subtype.ext hj2
  · exact Subtype.ext (neg_eq_iff_eq_neg.mp hij.symm)

section Images

variable (A : Subalgebra ℚ (Quaternion ℝ))
    (h : Module.finrank ℚ A = 4) (ha : 0 < a) (hb : 0 < b)
    {i j : Quaternion ℝ} (hi : i ∈ A) (hj : j ∈ A)
    (hi2 : i * i = -(a : Quaternion ℝ)) (hj2 : j * j = -(b : Quaternion ℝ))
    (hij : i * j = -(j * i))

@[simp] theorem quaternionPresentation_i :
    quaternionPresentation A h ha hb hi hj hi2 hj2 hij ⟨0, 1, 0, 0⟩ = ⟨i, hi⟩ := by
  simp [quaternionPresentation, quaternionEquiv, QuaternionAlgebra.Basis.lift]

@[simp] theorem quaternionPresentation_j :
    quaternionPresentation A h ha hb hi hj hi2 hj2 hij ⟨0, 0, 1, 0⟩ = ⟨j, hj⟩ := by
  simp [quaternionPresentation, quaternionEquiv, QuaternionAlgebra.Basis.lift]

end Images

end GrossCrossings.Directional.GrossBridge
