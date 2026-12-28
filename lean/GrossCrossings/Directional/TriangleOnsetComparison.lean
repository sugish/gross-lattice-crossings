import GrossCrossings.Directional.TriangleOnset
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Two coordinates for the triangular singularity

The original integral uses a radius `b`. The volume parameter is
`x = b^3`. We prove the fourth-order law in both volume coordinates
and show that the two-sided function is not analytic at onset.
-/

noncomputable section

namespace GrossCrossings.Directional.TriangleOnset

open MeasureTheory Set Filter
open scoped Topology
open scoped Real

def xT : ℝ := 2 / Real.sqrt 3

theorem xT_pos : 0 < xT := by unfold xT; positivity

theorem volume_ratio (t : ℝ) : radius t ^ 3 / xT = Real.exp t := by
  have h := congrArg Real.exp (radius_log t)
  rw [Real.exp_log (by have := radius_pos t; positivity)] at h
  rw [← h, xT]
  field_simp

def volumeMass (x : ℝ) : ℝ := mass (radius (Real.log (x / xT)))

theorem volumeMass_cube {b : ℝ} (hb : 0 < b) : volumeMass (b^3) = mass b := by
  have ht := xT_pos
  have h := volume_ratio (Real.log (b^3 / xT))
  rw [Real.exp_log (by positivity)] at h
  have he := (div_left_inj' ht.ne').mp h
  have hb' : radius (Real.log (b^3 / xT)) = b := by
    exact (show Odd 3 by decide).pow_injective he
  rw [volumeMass, hb']

theorem log_ratio_tendsto :
    Tendsto (fun x => Real.log (x / xT)) (𝓝[>] xT) (𝓝[>] 0) := by
  have hp := xT_pos
  have hc : ContinuousAt (fun x => Real.log (x / xT)) xT := by
    fun_prop (disch := positivity)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hi := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi xT))
    simpa only [div_self hp.ne', Real.log_one] using hi
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.log_pos ((one_lt_div hp).mpr hx)

theorem volume_log_fourth_order :
    Tendsto (fun x => volumeMass x / Real.log (x/xT)^4) (𝓝[>] xT)
      (𝓝 (Real.sqrt 3 * π / (riemannZeta 3).re)) :=
  fourth_order.comp log_ratio_tendsto

theorem excess_slope :
    Tendsto (fun t => (Real.exp t - 1)/t) (𝓝[>] 0) (𝓝 1) := by
  have he := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
  have hsub : Ioi (0:ℝ) ⊆ {(0:ℝ)}ᶜ := fun _ hx => (show (0:ℝ) < _ from hx).ne'
  simpa only [Real.exp_zero, zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    he.mono_left (nhdsWithin_mono (0:ℝ) hsub)

theorem volume_relative_fourth_order :
    Tendsto (fun x => volumeMass x / (x/xT - 1)^4) (𝓝[>] xT)
      (𝓝 (Real.sqrt 3 * π / (riemannZeta 3).re)) := by
  have h := volume_log_fourth_order.div ((excess_slope.comp log_ratio_tendsto).pow 4)
    (by norm_num)
  rw [one_pow, div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change xT < x at hx
  have hu : 1 < x / xT := (one_lt_div xT_pos).mpr hx
  have ht := Real.log_pos hu
  have hp : 0 < x/xT := zero_lt_one.trans hu
  simp only [Pi.div_apply, Function.comp_apply, Real.exp_log hp]
  rw [div_pow, div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity : Real.log (x/xT)^4 ≠ 0)]

theorem not_analytic_at_log :
    ¬ AnalyticAt ℝ (fun t => mass (radius t)) 0 := by
  intro h
  rcases h.eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · have hz' := hz.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
    have ht := fourth_order.eventually (lt_mem_nhds coefficient_pos)
    obtain ⟨t, he, hpos⟩ := (hz'.and ht).exists
    change 0 < mass (radius t) / t^4 at hpos
    rw [he, zero_div] at hpos
    exact lt_irrefl _ hpos
  · have hsub : Iio (0:ℝ) ⊆ {(0:ℝ)}ᶜ := fun _ hx => (show _ < (0:ℝ) from hx).ne
    have hn' := hn.filter_mono (nhdsWithin_mono (0:ℝ) hsub)
    have hlt : ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht, he⟩ := (hlt.and hn').exists
    exact he (mass_zero (show t < 0 from ht).le)

theorem not_analytic_mass : ¬ AnalyticAt ℝ mass (radius 0) := by
  intro h
  have hr : AnalyticAt ℝ radius 0 := by
    unfold radius
    apply AnalyticAt.rexp'
    rw [show (fun t : ℝ => (Real.log (4/3) + 2*t)/6) =
      fun t => (Real.log (4/3) + 2*t)*(6:ℝ)⁻¹ by ext; simp only [div_eq_mul_inv]]
    exact (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul analyticAt_const
  exact not_analytic_at_log (h.comp hr)

theorem not_analytic_volumeMass : ¬ AnalyticAt ℝ volumeMass xT := by
  intro h
  have he : (fun t => mass (radius t)) = volumeMass ∘ (fun t => xT * Real.exp t) := by
    funext t
    simp only [Function.comp_apply, volumeMass, mul_div_cancel_left₀ _ xT_pos.ne', Real.log_exp]
  apply not_analytic_at_log
  rw [he]
  have hv : AnalyticAt ℝ (fun t => xT * Real.exp t) 0 :=
    analyticAt_const.mul analyticAt_rexp
  apply AnalyticAt.comp _ hv
  simpa using h

end GrossCrossings.Directional.TriangleOnset

end
