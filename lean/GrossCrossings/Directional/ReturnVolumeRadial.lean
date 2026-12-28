import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The radial integral in the cubic return window

The three-dimensional ambient measure is Euclidean volume. In particular,
the sphere factor comes from Haar radial integration.
-/

namespace GrossCrossings.Directional.ReturnVolume

open MeasureTheory Set
open scoped Real

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Area of the two-dimensional section, extended by zero beyond the cutoff. -/
def profile : ℝ → ℝ :=
  (Iic (Real.sqrt 2)).indicator (fun r => 1/2 * (2 - r^2)^2)

theorem profile_nonneg (r : ℝ) : 0 ≤ profile r := by
  by_cases h : r ∈ Iic (Real.sqrt 2)
  · rw [profile, indicator_of_mem h]
    positivity
  rw [profile, indicator_of_notMem h]

theorem profile_ball :
    (fun w : E => profile ‖w‖) =
      (Metric.closedBall (0 : E) (Real.sqrt 2)).indicator
        (fun w => 1/2 * (2 - ‖w‖^2)^2) := by
  ext w
  simp only [profile, Set.indicator, Metric.mem_closedBall, dist_zero_right, mem_Iic]

theorem profile_integrable : Integrable (fun w : E => profile ‖w‖) := by
  rw [profile_ball, integrable_indicator_iff measurableSet_closedBall]
  have h : Continuous (fun w : E => (1:ℝ)/2 * (2 - ‖w‖^2)^2) := by fun_prop
  exact h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

private theorem radial_fn :
    (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) • profile r) =
      (Iic (Real.sqrt 2)).indicator (fun r => 2*r^2 - 2*r^4 + 1/2*r^6) := by
  have hd : Module.finrank ℝ E = 3 := by simp [E]
  ext r
  by_cases hr : r ∈ Iic (Real.sqrt 2)
  · rw [hd, profile, indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul]
    norm_num
    ring
  rw [profile, indicator_of_notMem hr, indicator_of_notMem hr, smul_zero]

theorem radial_integral : (∫ w : E, profile ‖w‖) = 128 * Real.sqrt 2 * π / 105 := by
  have hd : Module.finrank ℝ E = 3 := by simp [E]
  have hb : volume.real (Metric.ball (0 : E) 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have h₁ : Continuous (fun r : ℝ => 2*r^2) := by fun_prop
  have h₂ : Continuous (fun r : ℝ => 2*r^4) := by fun_prop
  have h₃ : Continuous (fun r : ℝ => 1/2*r^6) := by fun_prop
  have h₄ : Continuous (fun r : ℝ => 2*r^2 - 2*r^4) := by fun_prop
  rw [integral_fun_norm_addHaar volume profile, radial_fn, hd, hb,
    setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (Real.sqrt_nonneg 2),
    intervalIntegral.integral_add (h₄.intervalIntegrable _ _)
      (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow,
    smul_eq_mul, nsmul_eq_mul]
  norm_num
  have hpow (n : ℕ) : Real.sqrt 2 ^ (n+2) = Real.sqrt 2 ^ n * 2 := by
    rw [pow_add, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hpow 5, hpow 3, hpow 1, pow_one]
  ring

theorem ball_integral :
    (∫ w in Metric.closedBall (0 : E) (Real.sqrt 2), (1:ℝ)/2 * (2 - ‖w‖^2)^2) =
      128 * Real.sqrt 2 * π / 105 := by
  rw [← radial_integral, profile_ball, integral_indicator measurableSet_closedBall]

end

end GrossCrossings.Directional.ReturnVolume
