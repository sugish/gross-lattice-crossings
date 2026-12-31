import GrossCrossings.Directional.LensMove37

/-!
# Guarding the equator without any unit-length assumption

The vector and the height cannot vanish together. Dividing the vector by
their joint length makes it a unit vector wherever the height is zero.
The height itself is unchanged.
-/

namespace GrossCrossings.Directional.LensGuard37

open LensSphere31 LensTilt37

variable {q k p : ℕ} [NeZero p]

/-- A nonzero vector at every height-zero point suffices for the moving argument. -/
theorem difference (hk : q + 2 ≤ k)
    (V : PathBase q → E k) (H : PathBase q → ℝ)
    (hV : Continuous V) (hH : Continuous H)
    (he : ∀ (a b : C p) x y t,
      V ((a • x, b • y), t) = ((a⁻¹ * b).val : ℂ) • V ((x, y), t))
    (hi : ∀ (a b : C p) x y t, H ((a • x, b • y), t) = H ((x, y), t))
    (h0 : ∀ x, 0 < H (x, 0)) (h1 : ∀ x, H (x, 1) < 0)
    (hu : ∀ z, H z = 0 → V z ≠ 0) : LensData31.Difference p q k := by
  let d (z : PathBase q) := Real.sqrt (‖V z‖ ^ 2 + H z ^ 2)
  have hd : Continuous d :=
    Real.continuous_sqrt.comp ((hV.norm.pow 2).add (hH.pow 2))
  have pos (z : PathBase q) : 0 < d z := by
    apply Real.sqrt_pos.mpr
    by_cases hz : H z = 0
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr (hu z hz)) 2) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
  let W (z : PathBase q) := (d z)⁻¹ • V z
  have hW : Continuous W := (hd.inv₀ (fun z => (pos z).ne')).smul hV
  refine LensMove37.difference hk W H hW hH ?_ hi h0 h1 ?_
  · intro a b x y t
    simp only [W, d, he, hi, norm_smul, norm_scalar, one_mul]
    exact smul_comm _ _ _
  · intro z hz
    have hv := norm_pos_iff.mpr (hu z hz)
    have hdz : d z = ‖V z‖ := by
      simp [d, hz, Real.sqrt_sq (norm_nonneg (V z))]
    rw [show W z = (d z)⁻¹ • V z from rfl, hdz, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne']

#print axioms difference

end GrossCrossings.Directional.LensGuard37
