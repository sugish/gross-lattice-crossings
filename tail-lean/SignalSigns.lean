import ExplicitInput
import GrossFrequency

/-!
# Positive proportions of each sign for the real spectral signal

The moving cutoff need not be continuous. Measurability on the whole
real line follows by stabilization of finite sums.
-/

noncomputable section
namespace SignalSigns

open MovingSeries UniformFourier Filter Set MeasureTheory

def R (u : ℝ) := (signal Spectrum.F ResidueCount.b u).re

/-- For a fixed argument u the cutoff has stabilized once n ≥ exp u. -/
theorem signal_measurable {F : ℝ → Finset ℝ} (hF : Truncations F) (b : ℝ → ℂ) :
    Measurable (signal F b) := by
  let g : ℕ → ℝ → ℂ := fun n u => ∑ t ∈ F n,
      if |t| ≤ Real.exp u then b t * UniformFourier.wave t u else 0
  have hm (n : ℕ) : Measurable (g n) := by
    unfold g
    refine Finset.measurable_fun_sum _ fun t _ => ?_
    have hc : Continuous (fun u => b t * UniformFourier.wave t u) := by
      unfold UniformFourier.wave
      fun_prop
    exact Measurable.ite (measurableSet_le measurable_const Real.measurable_exp)
      hc.measurable measurable_const
  apply measurable_of_tendsto_metrizable hm
  refine tendsto_pi_nhds.mpr fun u => ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ⌈Real.exp u⌉₊] with n hn
  have hle : Real.exp u ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  unfold g
  rw [← Finset.sum_filter, hF _ _ (Real.exp_pos u).le hle]
  rfl

theorem R_measurable : Measurable R :=
  Complex.continuous_re.measurable.comp (signal_measurable Spectrum.trunc ResidueCount.b)

theorem R_integrable (U L : ℝ) (hU : Real.log 21 ≤ U) (_hL : 0 < L) :
    IntegrableOn R (Icc U (U+L)) :=
  (signal_integrable Spectrum.trunc ResidueCount.b U (U+L)
    ((Real.log_nonneg (by norm_num : (1:ℝ) ≤ 21)).trans hU)).re

theorem R_sq_integrable
    (hr : ∀ u, (R u : ℂ) = signal Spectrum.F ResidueCount.b u)
    (U L : ℝ) (hU : Real.log 21 ≤ U) (_hL : 0 < L) :
    IntegrableOn (fun u => R u ^ 2) (Icc U (U+L)) := by
  have H := signal_square_integrable Spectrum.trunc ResidueCount.b U (U+L)
    ((Real.log_nonneg (by norm_num : (1:ℝ) ≤ 21)).trans hU)
  simpa only [← hr, Complex.norm_real, Real.norm_eq_abs, sq_abs] using H

theorem approx {γ : ℝ}
    (hr : ∀ u, (R u : ℂ) = signal Spectrum.F ResidueCount.b u)
    (hγ : ∃ r : ℝ, 0 ≤ r ∧ γ ∈ Spectrum.F r)
    (hm : GlueSeries.BinBound Spectrum.F ResidueCount.b) :
    ∃ V : ℝ, 0 < V ∧ Approx R ResidueCount.b (Real.log 21) γ V := by
  obtain ⟨V,hV,hA⟩ := GlueSeries.cApprox Spectrum.trunc (fun r _ => Spectrum.zero r) hγ hm
  refine ⟨V, hV, ?_⟩
  change CApprox (fun u => (R u : ℂ)) ResidueCount.b (Real.log 21) γ V
  rw [show (fun u => (R u : ℂ)) = signal Spectrum.F ResidueCount.b from funext hr]
  exact hA

/-- A single surviving noncentral coefficient gives a common bound for
both sets in every sufficiently long window, uniformly in the left endpoint. -/
theorem positive {γ : ℝ}
    (hr : ∀ u, (R u : ℂ) = MovingSeries.signal Spectrum.F ResidueCount.b u)
    (hγ : ∃ r : ℝ, 0 ≤ r ∧ γ ∈ Spectrum.F r)
    (hb : ResidueCount.b γ ≠ 0)
    (hm : GlueSeries.BinBound Spectrum.F ResidueCount.b) :
    ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, Real.log 21 ≤ U →
      δ*L < volume.real (Icc U (U+L) ∩ {u | c < R u}) ∧
      δ*L < volume.real (Icc U (U+L) ∩ {u | c < -R u}) := by
  obtain ⟨V,hV,ha⟩ := approx hr hγ hm
  have h2 := R_sq_integrable hr
  have hM := uniform_moments R ResidueCount.b (Real.log 21) γ V R_integrable h2 hV.le ha
  have hp := norm_pos_iff.mpr hb
  let c := ‖ResidueCount.b γ‖ / 4
  have hc : 0 < c := by unfold c; positivity
  have hch : c < ‖ResidueCount.b γ‖ / 2 := by unfold c; linarith
  have hd : 0 < (‖ResidueCount.b γ‖ / 2-c)^2 / V :=
    div_pos (pow_pos (sub_pos.mpr hch) _) hV
  exact ⟨c, hc, _, half_pos hd, SignMean.uniform_signs R_measurable h2 hM hV hc hch
    (half_pos hd) (half_lt_self hd)⟩

end SignalSigns
end

#print axioms SignalSigns.signal_measurable
#print axioms SignalSigns.R_measurable
#print axioms SignalSigns.R_integrable
#print axioms SignalSigns.R_sq_integrable
#print axioms SignalSigns.approx
#print axioms SignalSigns.positive
