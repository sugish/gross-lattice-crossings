import GrossCrossings.Directional.WindowDensityLog
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Quadratic control of the logarithmic power correction

Fill in the removable singularity using a divided difference. A second
divided difference of the resulting analytic power is locally bounded.
The slope obtained previously fixes its linear coefficient.
-/

namespace GrossCrossings.Directional.HaarLogError

open Filter Asymptotics
open scoped Topology

private theorem analytic_dslope {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

private theorem difference (f : ℝ → ℝ) (z : ℝ) :
    z * dslope f 0 z = f z - f 0 := by
  simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope f 0 z

/-- The estimate allows the original function to be undefined or to have
a different assigned value at zero. -/
private theorem quadratic {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {b : ℝ}
    (he : ∀ z : ℝ, 0 < z → f z = g z) (h₀ : f 0 = 1)
    (hs : Tendsto (fun z => (g z - 1) / z) (𝓝[>] 0) (𝓝 b)) :
    (fun z => g z - (1 + z * b)) =O[𝓝[>] 0] (fun z => z ^ 2) := by
  have h₁ := analytic_dslope hf
  have h₂ := analytic_dslope h₁
  have hlim : Tendsto (dslope f 0) (𝓝[>] 0) (𝓝 b) := by
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    change 0 < z at hz
    rw [dslope_of_ne f hz.ne', slope_def_field, he z hz, h₀, sub_zero]
  have hb : dslope f 0 0 = b :=
    tendsto_nhds_unique (h₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  let K := dslope (dslope f 0) 0
  have hK : Tendsto (fun z => ‖K z‖) (𝓝[>] 0) (𝓝 ‖K 0‖) :=
    h₂.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
  refine isBigO_iff.mpr ⟨‖K 0‖ + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hK.eventually
    (gt_mem_nhds (lt_add_one ‖K 0‖))] with z hz hbound
  have hid : g z - (1 + z * b) = K z * z ^ 2 := by
    rw [← he z hz, ← h₀, ← hb, show K z * z ^ 2 = z * (z * K z) by ring,
      show z * K z = dslope f 0 z - dslope f 0 0 from difference (dslope f 0) z,
      mul_sub, difference f z]
    ring
  rw [hid, norm_mul]
  exact mul_le_mul_of_nonneg_right hbound.le (norm_nonneg _)

/-- For any real exponent, the linear approximation of the logarithmic
change of variables has a quadratic remainder on the positive side. -/
theorem power (a : ℝ) :
    (fun z : ℝ => (Real.log (1 + z) / z) ^ a - (1 + z * (-a / 2)))
      =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) := by
  let F := dslope (fun x : ℝ => Real.log (1 + x)) 0
  have ha : AnalyticAt ℝ (fun x : ℝ => 1 + x) 0 := analyticAt_const.add analyticAt_id
  have hF : AnalyticAt ℝ F 0 := analytic_dslope (ha.log (by norm_num))
  have he (z : ℝ) (hz : 0 < z) : F z = Real.log (1 + z) / z := by
    unfold F
    rw [dslope_of_ne _ hz.ne', slope_def_field]
    simp
  have h₀ : F 0 = 1 := by
    refine tendsto_nhds_unique (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (WindowDensity.log_ratio.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (he z hz).symm
  let G (z : ℝ) := Real.exp (Real.log (F z) * a)
  have hG : AnalyticAt ℝ G 0 :=
    ((hF.log (h₀.symm ▸ zero_lt_one)).mul analyticAt_const).rexp'
  refine quadratic hG ?_ (by simp [G, h₀]) (WindowDensity.log_power_slope a)
  intro z hz
  have hp := div_pos (Real.log_pos (lt_add_of_pos_right (1 : ℝ) hz)) hz
  unfold G
  rw [he z hz, Real.rpow_def_of_pos hp]

end GrossCrossings.Directional.HaarLogError
