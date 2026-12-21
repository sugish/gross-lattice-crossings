import VerifiedZeros
import Quantitative

/-!
# Main statements for the normalized lower-tail model
The only prime-count hypothesis below is a fixed-modulus, truncated
explicit formula with an inclusive endpoint. It is an explicit argument.
-/
noncomputable section
namespace GrossConclusion
open Filter MeasureTheory Set ResidueCount Variance

theorem square_sum : HasSum (fun t : ℝ => ‖b t‖^2) V ∧ 0 < V := by
  obtain ⟨t,_,hb,_⟩ := VerifiedZeros.high 0
  exact ⟨Quantitative.converges.hasSum, Variance.pos WindowCore.mass hb⟩

theorem zeros_quantitative {γ c δ : ℝ}
    (hb : b γ ≠ 0) (hc : 0 < c) (hch : c < ‖b γ‖ / 2)
    (hd : 0 < δ) (hd' : δ < (‖b γ‖ / 2 - c)^2 / V) :
    ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, Real.log 21 ≤ U →
      δ * L < volume.real (Icc U (U+L) ∩ {u | c < SignalSigns.R u}) ∧
      δ * L < volume.real (Icc U (U+L) ∩ {u | c < -SignalSigns.R u}) := by
  have hγ : ∃ r : ℝ, 0 ≤ r ∧ γ ∈ Spectrum.F r :=
    ⟨|γ|,abs_nonneg γ, Variance.mem le_rfl hb⟩
  obtain ⟨_,_,ha⟩ := SignalSigns.approx WindowCore.reality hγ WindowCore.mass
  have h2 := SignalSigns.R_sq_integrable WindowCore.reality
  have hV := Variance.pos WindowCore.mass hb
  exact SignMean.uniform_signs SignalSigns.R_measurable h2
    (UniformFourier.uniform_moments SignalSigns.R b (Real.log 21) γ V
      SignalSigns.R_integrable h2 hV.le (Quantitative.sharpen ha))
    hV hc hch hd hd'

/-- Both signs, with a specific choice of positive thresholds from one residue.
The quantifiers are simultaneous for all starting points and both signs. -/
theorem prime_windows (h : ExplicitInput.PublishedBound) :
    ∃ γ > (0:ℝ), b γ ≠ 0 ∧
      GrossFrequency.conclusion (‖b γ‖ / 4) ((‖b γ‖ / 4)^2 / V / 2) := by
  obtain ⟨γ,hγ,hb,_⟩ := VerifiedZeros.high 0
  have hp := norm_pos_iff.mpr hb
  have hV := square_sum.2
  refine ⟨γ, hγ, hb, Quantitative.two_signs h hγ hb (by positivity)
    (by linarith) (by positivity) ?_⟩
  rw [show ‖b γ‖ / 2 - ‖b γ‖ / 4 = ‖b γ‖ / 4 by ring]
  exact half_lt_self (by positivity)

theorem count_both (h : ExplicitInput.PublishedBound) : WindowCore.both TailObservable.Y :=
  VerifiedZeros.primes_both (ExplicitInput.strict_of_inclusive h)

end GrossConclusion
end
#print axioms GrossConclusion.square_sum
#print axioms GrossConclusion.zeros_quantitative
#print axioms GrossConclusion.prime_windows
#print axioms GrossConclusion.count_both
