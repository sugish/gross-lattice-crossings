import GrossCrossings.Directional.ReturnVolumeWindow
import GrossCrossings.Directional.ReturnVolume
import GrossCrossings.Directional.ReturnDomainBoundary

/-!
# Local volume convergence for the exact cofactor test

The radius r may vary without any continuity or growth hypothesis.
Dominated convergence uses an integrable test function and accounts
for the three exceptional surfaces. In particular, any fixed region
of finite volume containing (H6) recovers the full limiting constant.
These are statements about Lebesgue volume, before counting integral
matrices.
-/

namespace GrossCrossings.Directional.ReturnVolume

open MeasureTheory Set
open scoped Real

noncomputable section

open Filter Topology GrossCrossings.Directional.ReturnDomain

theorem local_integral {r : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < r s)
    {g : Space → ℝ} (hg : Integrable g) :
    Tendsto (fun s => ∫ w in window s (r s), g w) (𝓝[>] (0:ℝ))
      (𝓝 (∫ w in domain, g w)) := by
  have ht : Tendsto (fun s => ∫ w, (reduced s).indicator g w) (𝓝[>] (0:ℝ))
      (𝓝 (∫ w, domain.indicator g w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖g w‖)
    · exact Eventually.of_forall fun s => hg.aestronglyMeasurable.indicator (reduced_measurable s)
    · refine Eventually.of_forall fun s => Eventually.of_forall fun w => ?_
      by_cases hw : w ∈ reduced s
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw, norm_zero]
        exact norm_nonneg _
    · exact hg.norm
    · filter_upwards [ae_regular] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [reduced_eventually hw] with s h
      by_cases ha : w ∈ domain
      · rw [indicator_of_mem ha, indicator_of_mem (h.mpr ha)]
      · rw [indicator_of_notMem ha, indicator_of_notMem (mt h.mp ha)]
  rw [integral_indicator isClosed_domain.measurableSet] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, hr] with s hs h
  rw [window_eq (show 0 < s from hs).le h.ne', integral_indicator (reduced_measurable s)]

theorem local_volume {r : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < r s)
    {K : Set Space} (hK : MeasurableSet K) (hf : volume K < ⊤) :
    Tendsto (fun s => volume.real (window s (r s) ∩ K)) (𝓝[>] (0:ℝ))
      (𝓝 (volume.real (domain ∩ K))) := by
  have hg : Integrable (K.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hK).mpr (integrableOn_const hf.ne)
  simpa only [setIntegral_indicator hK, setIntegral_const, smul_eq_mul, mul_one]
    using local_integral hr hg

theorem local_constant {r : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < r s)
    {K : Set Space} (hK : MeasurableSet K) (hf : volume K < ⊤) (hc : domain ⊆ K) :
    Tendsto (fun s => volume.real (window s (r s) ∩ K)) (𝓝[>] (0:ℝ))
      (𝓝 (128 * Real.sqrt 2 * π / 105)) := by
  simpa only [inter_eq_left.mpr hc, domain_real] using local_volume hr hK hf

theorem ball_cutoff {r : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < r s) :
    Tendsto (fun s => volume.real (window s (r s) ∩ Metric.closedBall (0 : Space) 2))
      (𝓝[>] (0:ℝ)) (𝓝 (128 * Real.sqrt 2 * π / 105)) :=
  local_constant hr measurableSet_closedBall (isCompact_closedBall _ _).measure_lt_top
    domain_subset_closedBall

/-- Recover the coefficient after summing the four parity weights.
This is a limit of real volumes, not an assertion about the arithmetic
discrepancy between those volumes and the lattice-point counts. -/
theorem local_coefficient {r : ℝ → ℝ} (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < r s)
    {K : Set Space} (hK : MeasurableSet K) (hf : volume K < ⊤) (hc : domain ⊆ K) :
    Tendsto (fun s => ∑ x : Bool, ∑ y : Bool, weight x y *
      (2 * volume.real (window s (r s) ∩ K) / (28 * (riemannZeta 3).re)))
      (𝓝[>] (0:ℝ)) (𝓝 coefficient) := by
  have h := (((local_constant hr hK hf hc).const_mul 2).div_const
    (28 * (riemannZeta 3).re)).const_mul 7
  have he : 7 * (2 * (128 * Real.sqrt 2 * π / 105) / (28 * (riemannZeta 3).re)) =
      coefficient := by unfold coefficient; ring
  rw [he] at h
  simp_rw [← Finset.sum_mul, weight_total]
  exact h

end

end GrossCrossings.Directional.ReturnVolume
