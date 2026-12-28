import GrossCrossings.Directional.PlaneExcessTest
import GrossCrossings.Directional.ThreeSectionVolume
import GrossCrossings.Directional.ThreeRadialVolume

/-! # Shorter companions in the central strip

For fixed nonzero x of length r we intersect the open ball of radius r
with a closed strip of half-width r/2. Unlike the annular section of a
Gauss-reduced plane basis, the disk area varies with the axial coordinate.
-/
namespace GrossCrossings.Directional.PlaneExcess
open MeasureTheory Metric Set Real ThreeNull
open ThreeSectionVolume (P W)
open scoped RealInnerProductSpace ENNReal
noncomputable section

private def axis (t : ℝ) (w : P) : W := WithLp.toLp 2 (t,w)

private theorem norm_axis (t : ℝ) (w : P) : ‖axis t w‖^2 = t^2 + ‖w‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖t‖^2 + ‖w‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

private theorem orient (x : E) : ∃ e : W ≃ₗᵢ[ℝ] E, e (axis ‖x‖ 0) = x := by
  have hd : Module.finrank ℝ W = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × P)).finrank_eq, Module.finrank_prod]
    simp [P]
  let f : W ≃ₗᵢ[ℝ] E := ((stdOrthonormalBasis ℝ W).reindex (finCongr hd)).repr
  have h : ‖f (axis ‖x‖ 0)‖ = ‖x‖ := by
    rw [f.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_axis]
    simp
  exact ⟨f.trans (ℝ ∙ (f (axis ‖x‖ 0) - x))ᗮ.reflection, Submodule.reflection_sub h⟩

private def strip (r : ℝ) := Icc (-(r/2)) (r/2)

private theorem disk_nonneg {r t : ℝ} (ht : t ∈ strip r) : 0 ≤ r^2 - t^2 := by
  have h : |t| ≤ r/2 := abs_le.mpr ht
  nlinarith [abs_nonneg t, sq_abs t]

private theorem disk_integral {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ t in strip r, ENNReal.ofReal ((r^2 - t^2) * π)) =
      ENNReal.ofReal (11 * π * r^3 / 12) := by
  have hf : Continuous (fun t : ℝ => (r^2-t^2)*π) := by fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (strip r)] (fun t : ℝ => (r^2 - t^2) * π) :=
    (ae_restrict_mem (show MeasurableSet (strip r) from measurableSet_Icc)).mono
      fun _ h => mul_nonneg (disk_nonneg h) pi_pos.le
  have hI : IntegrableOn (fun t : ℝ => (r^2-t^2)*π) (strip r) volume := hf.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hI hn, strip,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      (intervalIntegrable_const) ((show Continuous (fun t : ℝ => t^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_pow,smul_eq_mul]
  congr 1
  norm_num
  ring

private theorem sliced {x : E} {b : ℝ} (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ b)
    {e : W ≃ₗᵢ[ℝ] E} (he : e (axis ‖x‖ 0) = x) (t : ℝ) (w : P) :
    (x,e (axis t w)) ∈ test b ↔ t ∈ strip ‖x‖ ∧ w ∈ ball 0 (√(‖x‖^2-t^2)) := by
  have hi : ⟪x,e (axis t w)⟫ = ‖x‖ * t := by
    calc
      _ = ⟪e (axis ‖x‖ 0),e (axis t w)⟫ := by rw [he]
      _ = _ := by
        rw [e.inner_map_map, WithLp.prod_inner_apply]
        change ⟪‖x‖,t⟫ + ⟪(0:P),w⟫ = _
        simp [RCLike.inner_apply,mul_comm]
  have hh : 2 * |‖x‖ * t| ≤ ‖x‖^2 ↔ t ∈ strip ‖x‖ := by
    rw [abs_mul, abs_of_pos hx, strip, mem_Icc, ← abs_le, ← mul_assoc, mul_comm 2,
      mul_assoc, sq, mul_le_mul_iff_right₀ hx]
    constructor <;> intro h <;> linarith
  change (‖x‖ ≤ b ∧ ‖e (axis t w)‖ < ‖x‖ ∧ 2 * |⟪x,e (axis t w)⟫| ≤ ‖x‖^2) ↔ _
  rw [and_iff_right hx',hi,hh,e.norm_map, ← sq_lt_sq₀ (norm_nonneg _) hx.le,
    norm_axis, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _),lt_sub_iff_add_lt',
    and_comm]

/-- The companion volume at exactly the given first vector. -/
theorem section_volume {x : E} {b : ℝ} (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ b) :
    volume (Prod.mk x ⁻¹' test b) = ENNReal.ofReal (11 * π * ‖x‖^3 / 12) := by
  obtain ⟨e,he⟩ := orient x
  let F : ℝ × P → E := e ∘ WithLp.toLp 2
  have hf : MeasurePreserving F :=
    e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ P)
  let S := Prod.mk x ⁻¹' test b
  have hs : MeasurableSet S := (measurable_test b).preimage measurable_prodMk_left
  have hvol (t : ℝ) : volume (Prod.mk t ⁻¹' (F ⁻¹' S)) =
      (strip ‖x‖).indicator (fun t => ENNReal.ofReal ((‖x‖^2-t^2)*π)) t := by
    have hm (w : P) : w ∈ Prod.mk t ⁻¹' (F ⁻¹' S) ↔
        t ∈ strip ‖x‖ ∧ w ∈ ball 0 (√(‖x‖^2-t^2)) := sliced hx hx' he t w
    by_cases ht : t ∈ strip ‖x‖
    · have h : Prod.mk t ⁻¹' (F ⁻¹' S) = ball 0 (√(‖x‖^2-t^2)) := by
        ext w
        rw [hm, and_iff_right ht]
      rw [h,indicator_of_mem ht, EuclideanSpace.volume_ball_fin_two,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (disk_nonneg ht),
        ← ENNReal.ofReal_mul (disk_nonneg ht)]
    have h : Prod.mk t ⁻¹' (F ⁻¹' S) = ∅ := by
      ext w
      simp only [hm,ht,false_and,notMem_empty]
    rw [h,measure_empty,indicator_of_notMem ht]
  change volume S = _
  rw [← hf.measure_preimage hs.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (hf.measurable hs)]
  simp_rw [hvol]
  rw [lintegral_indicator (show MeasurableSet (strip ‖x‖) from measurableSet_Icc),
    disk_integral hx.le]

end
end GrossCrossings.Directional.PlaneExcess
