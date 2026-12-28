import GrossCrossings.Directional.PlaneExcessSection

/-! # Six-dimensional marked-companion volume -/
namespace GrossCrossings.Directional.PlaneExcess

open MeasureTheory Set Real ThreeNull
open scoped ENNReal
noncomputable section

private def density (b : ℝ) : ℝ → ℝ :=
  (Ioc 0 b).indicator (fun r => 11 * π * r^3 / 12)

private theorem density_nonneg (b r : ℝ) : 0 ≤ density b r := by
  by_cases h : r ∈ Ioc 0 b
  · have hr := h.1
    rw [density,indicator_of_mem h]
    positivity
  rw [density,indicator_of_notMem h]

private theorem density_eq (b : ℝ) (x : E) :
    volume (Prod.mk x ⁻¹' test b) = ENNReal.ofReal (density b ‖x‖) := by
  by_cases hx : ‖x‖ ∈ Ioc 0 b
  · rw [density,indicator_of_mem hx,section_volume hx.1 hx.2]
  have h : Prod.mk x ⁻¹' test b = ∅ :=
    eq_empty_of_forall_notMem fun y hy => hx ⟨(norm_nonneg y).trans_lt hy.2.1,hy.1⟩
  rw [h,measure_empty,density,indicator_of_notMem hx,ENNReal.ofReal_zero]

private theorem radial_eq (b : ℝ) :
    (fun t : ℝ => t ^ (Module.finrank ℝ E - 1) • density b t) =
      (Ioc (0 : ℝ) b).indicator (fun t => (11 * π / 12) * t^5) := by
  have hd : Module.finrank ℝ E = 3 := by simp [E]
  funext t
  by_cases ht : t ∈ Ioc (0 : ℝ) b
  · rw [hd,density,indicator_of_mem ht,indicator_of_mem ht,smul_eq_mul]
    norm_num
    ring
  rw [density,indicator_of_notMem ht,indicator_of_notMem ht,smul_zero]

private theorem density_integrable (b : ℝ) : Integrable (fun x : E => density b ‖x‖) := by
  rw [integrable_fun_norm_addHaar volume (f := density b), radial_eq]
  have hc : Continuous (fun t : ℝ => (11 * π / 12) * t^5) := by fun_prop
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hc.integrableOn_Ioc).integrableOn

private theorem density_integral {b : ℝ} (hb : 0 ≤ b) :
    (∫ x : E, density b ‖x‖) = 11 * π^2 * b^6 / 18 := by
  have hd : Module.finrank ℝ E = 3 := by simp [E]
  have hu : volume.real (Metric.ball (0 : E) 1) = π * 4 / 3 := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_three,ENNReal.ofReal_one,one_pow,
      one_mul,ENNReal.toReal_ofReal (by positivity)]
  rw [integral_fun_norm_addHaar volume (density b),radial_eq,hd,hu,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hb,intervalIntegral.integral_const_mul,
    integral_pow,smul_eq_mul,nsmul_eq_mul]
  norm_num
  ring

/-- Both the marking vector and the shorter companion still carry their signs. -/
theorem test_volume {b : ℝ} (hb : 0 ≤ b) :
    volume (test b) = ENNReal.ofReal (11 * π^2 * b^6 / 18) := by
  have hn : 0 ≤ᵐ[volume] (fun x : E => density b ‖x‖) :=
    Filter.Eventually.of_forall fun _ => density_nonneg _ _
  rw [Measure.volume_eq_prod,Measure.prod_apply (measurable_test b)]
  simp_rw [density_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal (density_integrable b) hn,density_integral hb]

end
end GrossCrossings.Directional.PlaneExcess
