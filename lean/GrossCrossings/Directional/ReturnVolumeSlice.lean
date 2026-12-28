import GrossCrossings.Directional.ReturnDomain
import GrossCrossings.Directional.ReturnVolumeRadial

/-! # The five-dimensional volume of the limiting domain (H6)

First compute the exact two-dimensional triangle sections in the
diagonal variables. Then integrate them against the Euclidean volume
of the three off-diagonal variables.
-/

namespace GrossCrossings.Directional.ReturnVolume

open MeasureTheory Set
open scoped Real

noncomputable section

open GrossCrossings.Directional.ReturnDomain

def triangle (L R U : ℝ) : Set (ℝ × ℝ) :=
  {p | L ≤ p.1 ∧ R ≤ p.2 ∧ p.1 + p.2 ≤ U}

theorem triangle_measurable (L R U : ℝ) : MeasurableSet (triangle L R U) := by
  have hc : IsClosed (triangle L R U) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  exact hc.measurableSet

private def width (L R U : ℝ) : ℝ → ℝ :=
  (Icc L (U-R)).indicator (fun a => (U-R) - a)

private theorem width_value (L R U a : ℝ) :
    volume (Prod.mk a ⁻¹' triangle L R U) = ENNReal.ofReal (width L R U a) := by
  by_cases h : a ∈ Icc L (U-R)
  · have he : Prod.mk a ⁻¹' triangle L R U = Icc R (U-a) := by
      ext b
      simp only [mem_preimage, triangle, mem_ofPred, mem_Icc]
      exact ⟨fun hb => ⟨hb.2.1, by linarith [hb.2.2]⟩,
        fun hb => ⟨h.1, hb.1, by linarith [hb.2]⟩⟩
    rw [he, Real.volume_Icc, width, indicator_of_mem h]
    congr 1
    ring
  have he : Prod.mk a ⁻¹' triangle L R U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨ha, hb, hc⟩ := hb
    exact h ⟨ha, by linarith⟩
  rw [he, measure_empty, width, indicator_of_notMem h, ENNReal.ofReal_zero]

theorem triangle_volume (L R U : ℝ) :
    volume (triangle L R U) = ENNReal.ofReal (1/2 * (max (U-L-R) 0)^2) := by
  have hw : Continuous (fun a : ℝ => (U-R)-a) := by fun_prop
  have hi : Integrable (width L R U) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (hw.continuousOn.integrableOn_compact isCompact_Icc)
  have hn : 0 ≤ᵐ[volume] width L R U := by
    apply Filter.Eventually.of_forall
    intro a
    change 0 ≤ width L R U a
    by_cases h : a ∈ Icc L (U-R)
    · rw [width, indicator_of_mem h]
      exact sub_nonneg.mpr h.2
    rw [width, indicator_of_notMem h]
  rw [Measure.volume_eq_prod, Measure.prod_apply (triangle_measurable L R U)]
  simp_rw [width_value]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, width, integral_indicator measurableSet_Icc]
  rcases le_or_gt L (U-R) with h|h
  · rw [max_eq_left (show 0 ≤ U-L-R by linarith), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_sub (intervalIntegrable_const) (continuous_id'.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    congr 1
    ring
  rw [max_eq_right (show U-L-R ≤ 0 by linarith), Icc_eq_empty_of_lt h]
  simp

theorem norm_sq (w : E) : ‖w‖^2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_assoc]

theorem section_volume (w : E) :
    volume (Prod.mk w ⁻¹' domain) = ENNReal.ofReal (profile ‖w‖) := by
  change volume (triangle (w 0 ^ 2 + w 1 ^ 2 - 2/3) (w 0 ^ 2 + w 2 ^ 2 - 2/3)
    (w 0 ^ 2 + 2/3)) = _
  rw [triangle_volume, show w 0 ^ 2 + 2/3 - (w 0 ^ 2 + w 1 ^ 2 - 2/3) -
    (w 0 ^ 2 + w 2 ^ 2 - 2/3) = 2 - ‖w‖^2 by rw [norm_sq]; ring, profile]
  by_cases h : ‖w‖ ∈ Iic (Real.sqrt 2)
  · have hn : 0 ≤ 2 - ‖w‖^2 := by
      have ht : ‖w‖ ≤ Real.sqrt 2 := h
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), norm_nonneg w]
    rw [indicator_of_mem h, max_eq_left hn]
  have hn : 2 - ‖w‖^2 ≤ 0 := by
    have ht : Real.sqrt 2 < ‖w‖ := lt_of_not_ge h
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [indicator_of_notMem h, max_eq_right hn]
  simp

private theorem domain_measurable : MeasurableSet domain := by
  have ha : Continuous (fun p : Space => p.1 0 ^ 2 + p.1 1 ^ 2 - 2/3) := by fun_prop
  have hb : Continuous (fun p : Space => p.1 0 ^ 2 + p.1 2 ^ 2 - 2/3) := by fun_prop
  have hc : Continuous (fun p : Space => p.1 0 ^ 2 + 2/3) := by fun_prop
  have hd : Continuous (fun p : Space => p.2.1) := by fun_prop
  have he : Continuous (fun p : Space => p.2.2) := by fun_prop
  exact ((isClosed_le ha hd).inter
    ((isClosed_le hb he).inter (isClosed_le (hd.add he) hc))).measurableSet

theorem domain_volume : volume domain = ENNReal.ofReal (128 * Real.sqrt 2 * π / 105) := by
  have hn : 0 ≤ᵐ[volume] (fun w : E => profile ‖w‖) :=
    Filter.Eventually.of_forall fun _ => profile_nonneg _
  rw [Measure.volume_eq_prod, Measure.prod_apply domain_measurable]
  simp_rw [section_volume]
  rw [← ofReal_integral_eq_lintegral_ofReal profile_integrable hn, radial_integral]

theorem domain_real : volume.real domain = 128 * Real.sqrt 2 * π / 105 := by
  rw [Measure.real, domain_volume, ENNReal.toReal_ofReal (by positivity)]

end

end GrossCrossings.Directional.ReturnVolume
