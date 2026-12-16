import GrossCrossings.Directional.OrderQuaternionPresentation
import GrossCrossings.Directional.OrderFullBasis

/-!
# Rational quaternion presentation from a binary Gram matrix

A pair of Gross vectors with first norm a and Gram determinant b
gives generators of squares −a and −4b by retaining the first
vector and taking the commutator with the second.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderSubring OrderPresentation

variable {p a b : ℕ} {S : Subring H}

/-- Gross vectors are integral order elements. -/
theorem gross_vector_mem (hp : 0 < p) (O : TraceBasis p S) (v : lattice S) :
    v.val ∈ S := by
  obtain ⟨x,hx,h⟩ := (lattice_mem S _).mp v.property
  obtain ⟨n,hn⟩ := reduced_trace_integral O.basis
    (full_basis_det_ne_zero hp O le_rfl O.basis) hx
  have hs : x + star x = (n : H) := by
    rw [Quaternion.self_add_star', ← hn, Quaternion.coe_intCast]
  have hstar : star x ∈ S := by
    simpa only [← hs, add_sub_cancel_left] using S.sub_mem (intCast_mem S n) hx
  rw [← h]
  exact S.sub_mem hx hstar

/-- The squared norm of the commutator is four times the binary Gram
determinant, with the positive quaternion norm convention. -/
theorem commutator_gram {x y : H} (hx : x.re = 0) (hy : y.re = 0) :
    Quaternion.normSq (y*x-x*y) =
    4 * (Quaternion.normSq x * Quaternion.normSq y - (x * star y).re ^ 2) := by
  simp only [Quaternion.normSq_def', Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_sub,
    Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, hx, hy]
  ring

/-- No saturation or primitivity hypothesis on the represented plane is needed. -/
theorem plane_presentation (hp : 0 < p) (O : TraceBasis p S)
    (ha : 0 < a) (hb : 0 < b) {x y : Plane.Vec}
    (hx : (integralGram O.T).toBilin' x x = (a : ℤ))
    (hd : (integralGram O.T).toBilin' x x * (integralGram O.T).toBilin' y y -
      (integralGram O.T).toBilin' x y ^ 2 = (b : ℤ)) :
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(4*b : ℚ)) ≃ₐ[ℚ]
      Algebra.adjoin ℚ (S : Set H)) := by
  let i := (chart hp O x).val
  let v := (chart hp O y).val
  let j := v*i-i*v
  have hi0 : i.re = 0 := point_pure _
  have hv0 : v.re = 0 := point_pure _
  have hj0 : j.re = 0 := by simp only [j, Quaternion.re_sub, Quaternion.re_mul]; ring
  have hi : i ∈ S := gross_vector_mem hp O _
  have hv : v ∈ S := gross_vector_mem hp O _
  have hj : j ∈ S := S.sub_mem (S.mul_mem hv hi) (S.mul_mem hi hv)
  have hpair : (((integralGram O.T).toBilin' x y) : ℝ) = (i * star v).re :=
    (O.toOrderBasis.presentation hp).pair x y
  have hi2 : i * i = -(a : H) := by
    have hn : Quaternion.normSq i = (a : ℝ) := by
      rw [chart_norm hp O x, hx, Int.cast_natCast]
    rw [← sq, Quaternion.sq_eq_neg_normSq.mpr hi0, hn, Quaternion.coe_natCast]
  have hj2 : j * j = -((4*b : ℕ) : H) := by
    have hn : Quaternion.normSq j = ((4*b : ℕ) : ℝ) := by
      rw [commutator_gram hi0 hv0, ← hpair, chart_norm hp O x, chart_norm hp O y]
      exact_mod_cast congrArg (fun n : ℤ => 4*n) hd
    rw [← sq, Quaternion.sq_eq_neg_normSq.mpr hj0, hn, Quaternion.coe_natCast]
  have hij : i*j = -(j*i) := by
    have e : j*i = -(i*j) := inter_diff (q := i) hi0 hv0 hi0 hv0 rfl rfl
    rw [e, neg_neg]
  have hp4 : 0 < 4*b := Nat.mul_pos (by decide) hb
  have e := quaternionPresentation _ (rational_finrank O) ha hp4
    (Algebra.subset_adjoin hi) (Algebra.subset_adjoin hj) hi2 hj2 hij
  rw [show (4*b : ℚ) = ((4*b : ℕ) : ℚ) by norm_cast]
  exact ⟨e⟩

/-- Coordinate-axis form of the criterion for explicit trace matrices. -/
theorem plane_presentation_axes (hp : 0 < p) (O : TraceBasis p S)
    (ha : 0 < a) (hb : 0 < b) {i j : Fin 3}
    (hx : integralGram O.T i i = (a : ℤ))
    (hd : integralGram O.T i i * integralGram O.T j j -
      integralGram O.T i j ^ 2 = (b : ℤ)) :
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(4*b : ℚ)) ≃ₐ[ℚ]
      Algebra.adjoin ℚ (S : Set H)) := by
  apply plane_presentation hp O ha hb (x := Pi.single i 1) (y := Pi.single j 1)
  · simpa [Matrix.toBilin'_apply', dotProduct, Pi.single_apply] using hx
  · simpa [Matrix.toBilin'_apply', dotProduct, Pi.single_apply] using hd

end GrossCrossings.Directional.GrossBridge
