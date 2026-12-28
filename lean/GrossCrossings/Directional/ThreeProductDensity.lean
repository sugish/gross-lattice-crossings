import GrossCrossings.Directional.ThreeUniformBox
import GrossCrossings.Directional.ThreeLengthDensity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Joint distribution of the length ratio and product

Integrate the actual length measure, using Tonelli with the longer length
as the outer variable. The slice with second coordinate zero has zero
weight even under the convention for division by zero.
-/

namespace GrossCrossings.Directional.ThreeProductDensity

open Set MeasureTheory ThreeUniformBox

noncomputable section

variable {x y : ℝ}

private theorem integrable_slice (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (slice x y) (Ioi 0) := by
  rcases hx.eq_or_lt with rfl | hx'
  · refine integrableOn_zero.congr_fun ?_ measurableSet_Ioi
    intro s hs
    rw [slice_eq le_rfl hy (le_of_lt hs), cap, zero_mul,
      min_eq_left (div_nonneg hy (sq_nonneg s))]
    simp
  rcases hy.eq_or_lt with rfl | hy'
  · refine integrableOn_zero.congr_fun ?_ measurableSet_Ioi
    intro s hs
    rw [slice_eq hx le_rfl (le_of_lt hs), cap, zero_div,
      min_eq_right (mul_nonneg hx (le_of_lt hs))]
    simp
  obtain ⟨T, hT, ht⟩ := switch_point hx' hy'
  exact (ThreeUniformBox.split hx hT ht).1

private theorem nn_slice (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] slice x y := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  change 0 ≤ slice x y s
  rw [slice_eq hx hy hs'.le]
  positivity

private theorem nn_slice_integral {s : ℝ} (hs : 0 < s) :
    (∫⁻ r in Icc 0 (cap x y s), ENNReal.ofReal (r^3*s)) =
      ENNReal.ofReal (slice x y s) := by
  have hi : IntegrableOn (fun r : ℝ => r^3*s) (Icc 0 (cap x y s)) :=
    (show Continuous (fun r : ℝ => r^3*s) by fun_prop).continuousOn.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 (cap x y s))] (fun r : ℝ => r^3*s) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact mul_nonneg (pow_nonneg hr.1 _) hs.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    MeasureTheory.integral_mul_const, mul_comm, slice]

private def region (x y : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 / p.2 ≤ x ∧ p.1 * p.2^2 ≤ y} ∩ {p | 0 ≤ p.1 ∧ p.1 ≤ p.2}

private theorem section_eq (hx : x ≤ 1) (hy : y ≤ 1) (s : ℝ) :
    (∫⁻ r : ℝ, (region x y).indicator
      (fun p => ENNReal.ofReal (p.1^3*p.2)) (r,s)) =
      (Ioi 0).indicator (fun s => ENNReal.ofReal (slice x y s)) s := by
  by_cases hs : 0 < s
  · rw [indicator_of_mem (show s ∈ Ioi 0 from hs), ← nn_slice_integral hs,
      ← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro r
    have he : (r,s) ∈ region x y ↔ r ∈ Icc 0 (cap x y s) := by
      rw [mem_cap_iff hs hx hy]
      exact ⟨fun ⟨⟨hr,hp⟩, h, h'⟩ => ⟨h, h', hp.trans hy, hr, hp⟩,
        fun ⟨h, h', _, hr, hp⟩ => ⟨⟨hr,hp⟩, h, h'⟩⟩
    by_cases hr : (r,s) ∈ region x y
    · rw [indicator_of_mem hr, indicator_of_mem (he.mp hr)]
    · rw [indicator_of_notMem hr, indicator_of_notMem (mt he.mpr hr)]
  rw [indicator_of_notMem (show s ∉ Ioi 0 from hs)]
  have hz (r : ℝ) : (region x y).indicator (fun p => ENNReal.ofReal (p.1^3*p.2)) (r,s)
      = 0 := by
    by_cases hr : (r,s) ∈ region x y
    · rw [indicator_of_mem hr]
      exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
        (pow_nonneg hr.2.1 _) (not_lt.mp hs))
    exact indicator_of_notMem hr _
  simp_rw [hz, lintegral_zero]

/-- Exact mass of a lower box in the ratio and product coordinates.
No atom or boundary hypothesis is needed. -/
theorem density_box (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ThreeLengthDensity.density {p | p.1 / p.2 ≤ x ∧ p.1 * p.2^2 ≤ y} =
      ENNReal.ofReal (x^2*y^2/12) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 / p.2 ≤ x ∧ p.1 * p.2^2 ≤ y} :=
    (measurableSet_le (measurable_fst.div measurable_snd) measurable_const).inter
      (measurableSet_le (measurable_fst.mul (measurable_snd.pow_const 2)) measurable_const)
  have hg : MeasurableSet (region x y) :=
    hm.inter ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd))
  have hf : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1^3*p.2)) := by fun_prop
  rw [ThreeLengthDensity.density, withDensity_apply _ hm, Measure.restrict_restrict hm]
  change (∫⁻ p in region x y, ENNReal.ofReal (p.1^3*p.2)) = _
  rw [← lintegral_indicator hg, Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod_symm _ (hf.indicator hg).aemeasurable,
    ← slice_integral hx.1 hy.1, ofReal_integral_eq_lintegral_ofReal
      (integrable_slice hx.1 hy.1) (nn_slice hx.1 hy.1), ← lintegral_indicator measurableSet_Ioi]
  exact lintegral_congr (section_eq hx.2 hy.2)

end

end GrossCrossings.Directional.ThreeProductDensity
