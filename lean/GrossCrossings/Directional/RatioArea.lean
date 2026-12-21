import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integral for the area of the shifted region

After integrating the hyperbolic density vertically, the two halves of
the strip contribute equally.  The primitive is continuous at the cusp
t = 0.  Its derivative is needed only in the interior.
-/

open Real MeasureTheory

namespace GrossCrossings.Directional.RatioRegion

private theorem area_deriv {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun x : ℝ => 2 * arcsin √(x / (5 / 6)))
      (1 / √(t * (5 / 6 - t))) t := by
  have h0 : 0 < t / (5 / 6) := div_pos ht.1 (by norm_num)
  have h1 : √(t / (5 / 6)) < 1 :=
    (Real.sqrt_lt h0.le (by norm_num)).mpr (by linarith [ht.2])
  have h2 : √(t / (5 / 6)) ≠ -1 := by linarith [Real.sqrt_nonneg (t / (5 / 6))]
  have hs := ((hasDerivAt_id' t).div_const (5 / 6)).sqrt h0.ne'
  have hd := ((Real.hasDerivAt_arcsin h2 h1.ne).comp t hs).const_mul 2
  have hrad : √(t * (5 / 6 - t)) =
      5 / 6 * (√(1 - √(t / (5 / 6)) ^ 2) * √(t / (5 / 6))) := by
    rw [Real.sq_sqrt h0.le]
    calc
      _ = √((5 / 6) ^ 2 * ((1 - t / (5 / 6)) * (t / (5 / 6)))) := by congr 1; ring
      _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6),
          Real.sqrt_mul (show 0 ≤ 1 - t / (5 / 6) by linarith [ht.2])]
  rw [show 1 / √(t * (5 / 6 - t)) =
      2 * (1 / √(1 - √(t / (5 / 6)) ^ 2) * (1 / (5 / 6) / (2 * √(t / (5 / 6))))) by
    rw [hrad]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring]
  exact hd

private theorem area_continuous :
    ContinuousOn (fun t : ℝ => 2 * arcsin √(t / (5 / 6))) (Set.Icc (0 : ℝ) (1 / 2)) :=
  (continuous_const.mul (continuous_id.div_const (5 / 6)).sqrt.arcsin).continuousOn

/-- The singularity at the lower endpoint is integrable. -/
theorem area_integrable :
    IntervalIntegrable (fun t : ℝ => 1 / √(t * (5 / 6 - t))) volume 0 (1 / 2) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
  exact intervalIntegral.integrableOn_deriv_of_nonneg area_continuous
    (fun _ ht => area_deriv ht) (fun _ _ => by positivity)

/-- The exact integral over the two symmetric halves of the strip. -/
theorem area_eq :
    2 * (∫ t : ℝ in (0 : ℝ)..(1 / 2), 1 / √(t * (5 / 6 - t))) =
      4 * arcsin √(3 / 5) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) area_continuous
    (fun _ ht => area_deriv ht) area_integrable]
  norm_num [show (1 / 2 : ℝ) / (5 / 6) = 3 / 5 by norm_num]
  ring

end GrossCrossings.Directional.RatioRegion
