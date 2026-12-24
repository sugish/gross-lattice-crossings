import GrossCrossings.Directional.HaarLogBeta
import GrossCrossings.Directional.HaarPush
import GrossCrossings.Directional.HaarSimplex
import GrossCrossings.Directional.HaarRegular

/-! # The simplex integral gives the law of the sum, including its normalization. -/
namespace GrossCrossings.Directional.HaarSum
open MeasureTheory Set WindowDensity HaarPush
open scoped ENNReal
noncomputable section
variable {n : ℕ}

theorem measurable_weights : Measurable (weights (n := n)) := by
  exact Finset.measurable_fun_prod _ fun i _ =>
    (HaarLogBeta.measurable_density n i).comp (measurable_pi_apply i)

theorem test (hn : 0 < n) (S : Set ℝ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t^(n-1)) * (∫⁻ w, ((fun v : Fin n → ℝ => ∑ i, v i) ⁻¹' S).indicator
      weights (fun i => t * w i) ∂flat n) =
      ENNReal.ofReal (WindowBetaShape.correction n) *
        S.indicator (fun u => ENNReal.ofReal (sliceDensity (flat n) u)) t := by
  have he (w : Fin n → ℝ) (hw : simplex w) :
      (fun i => t * w i) ∈ (fun v : Fin n → ℝ => ∑ i, v i) ⁻¹' S ↔ t ∈ S := by
    simp only [mem_preimage, ← Finset.mul_sum, hw.2, mul_one]
  by_cases hs : t ∈ S
  · rw [indicator_of_mem hs, ← radial_weight hn ht (HaarRegular.integrand_integrable ht)
      (HaarRegular.integrand_nonneg ht)]
    exact congrArg (_ * ·) (lintegral_congr_ae ((flat_simplex n).mono fun w hw =>
      indicator_of_mem ((he w hw).mpr hs) _))
  · rw [indicator_of_notMem hs, mul_zero]
    have h0 : (∫⁻ w, ((fun v : Fin n → ℝ => ∑ i, v i) ⁻¹' S).indicator
        weights (fun i => t * w i) ∂flat n) = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
      exact (flat_simplex n).mono fun w hw => indicator_of_notMem (mt (he w hw).mp hs) _
    rw [h0, mul_zero]

theorem law (hn : 0 < n) :
    ((orthant n).withDensity weights).map (fun t => ∑ i, t i) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (fun t => ENNReal.ofReal (sliceDensity (flat n) t)) := by
  have hm : Measurable (fun x : Fin n → ℝ => ∑ i, x i) := by fun_prop
  ext S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ (hS.preimage hm), withDensity_apply _ hS,
    ← lintegral_indicator (hS.preimage hm), ← lintegral_indicator hS]
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (positive hn).2).ne'
    ENNReal.ofReal_ne_top).mp
  unfold orthant
  rw [HaarSimplex.radial_mul hn _ (measurable_weights.indicator (hS.preimage hm)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => test hn S ht)

end
end GrossCrossings.Directional.HaarSum
