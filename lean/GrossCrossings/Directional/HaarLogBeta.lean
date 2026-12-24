import GrossCrossings.Directional.WindowBetaShape
import GrossCrossings.Directional.WindowDensitySimplex
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Logarithmic coordinates for one beta residual

The map `x ↦ -log x` takes the open beta interval to the positive ray.
We prove the pushforward identity on Borel sets. The factor `exp (-t)`
from the inverse substitution is included in `WindowDensity.component`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace GrossCrossings.Directional.HaarLogBeta

open WindowBetaShape

/-- The beta variable lies strictly between the endpoints almost surely. -/
theorem support (n : ℕ) (i : Fin n) :
    ∀ᵐ x ∂betaMeasure (first n i) (second i), 0 < x ∧ x < 1 := by
  rw [betaMeasure, ae_withDensity_iff (f := betaPDF (first n i) (second i))
    (measurable_betaPDFReal _ _).ennreal_ofReal]
  refine Filter.Eventually.of_forall fun x hx => ?_
  by_contra h
  exact hx (by simp [betaPDF_eq, h])

theorem measurable_density (n : ℕ) (i : Fin n) :
    Measurable (fun t => ENNReal.ofReal
      ((1 / beta (first n i) (second i)) * WindowDensity.component i t)) := by
  unfold WindowDensity.component
  fun_prop

private theorem inverse_image (s : Set ℝ) :
    (fun x => -Real.log x) ⁻¹' s ∩ Ioo (0 : ℝ) 1 =
      (fun t => Real.exp (-t)) '' (s ∩ Ioi 0) := by
  ext x
  constructor
  · rintro ⟨hx, hl, hu⟩
    exact ⟨-Real.log x, ⟨hx, neg_pos.mpr (Real.log_neg hl hu)⟩,
      by simp only [neg_neg, Real.exp_log hl]⟩
  · rintro ⟨t, ⟨hs, ht⟩, rfl⟩
    exact ⟨by simpa only [mem_preimage, Real.log_exp, neg_neg] using hs,
      Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩

private theorem jacobian (n : ℕ) (i : Fin n) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (-t)) *
      betaPDF (first n i) (second i) (Real.exp (-t)) =
    ENNReal.ofReal ((1 / beta (first n i) (second i)) * WindowDensity.component i t) := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  rw [betaPDF_of_pos_lt_one (Real.exp_pos _) he, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hp : Real.exp (-t) * Real.exp (-t) ^ (first n i - 1) =
      Real.exp (-(((n : ℝ) - i.val) / 2) * t) := by
    rw [← Real.exp_mul, ← Real.exp_add, first, Nat.cast_sub i.isLt.le]
    congr 1
    ring
  rw [WindowDensity.component, ← hp, second, add_sub_cancel_right]
  congr 1
  ring

/-- The component density in the simplex computation is the exact law of
the negative logarithm, up to the reciprocal beta normalization. -/
theorem law (n : ℕ) (i : Fin n) :
    (betaMeasure (first n i) (second i)).map (fun x => -Real.log x) =
      (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal
        ((1 / beta (first n i) (second i)) * WindowDensity.component i t)) := by
  ext s hs
  have hm : Measurable (fun x => -Real.log x) := Real.measurable_log.neg
  have hrestrict : (fun x => -Real.log x) ⁻¹' s =ᵐ[betaMeasure (first n i) (second i)]
      ((fun x => -Real.log x) ⁻¹' s ∩ Ioo (0 : ℝ) 1 : Set ℝ) := by
    filter_upwards [support n i] with x hx
    exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  have hd : ∀ t ∈ s ∩ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x => Real.exp (-x)) (-Real.exp (-t)) (s ∩ Ioi 0) t := by
    intro t _
    simpa using ((hasDerivAt_id' t).neg.exp).hasDerivWithinAt (s := s ∩ Ioi 0)
  have hanti : AntitoneOn (fun x => Real.exp (-x)) (s ∩ Ioi 0) :=
    fun _ _ _ _ h => Real.exp_le_exp.mpr (neg_le_neg h)
  rw [Measure.map_apply hm hs, measure_congr hrestrict, betaMeasure,
    withDensity_apply _ ((hs.preimage hm).inter measurableSet_Ioo), inverse_image,
    lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn
      (hs.inter measurableSet_Ioi) hd hanti, withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun t ht => ?_
  simpa only [neg_neg] using jacobian n i (show 0 < t from ht.2)

end GrossCrossings.Directional.HaarLogBeta
