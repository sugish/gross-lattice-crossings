import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product coordinates for the three-dimensional cusp

For successive lengths s ≤ t the squared ratio and the squared product
turn the reciprocal square of the height into a product. The cap C = 1
corresponds to the region in which a short plane is counted once. Enlarging
the cap to C ≥ 1 costs just u log C in planar Lebesgue measure.

This file proves the geometric integrals. The two comparisons with a lattice
probability are separate hypotheses in the transfer of the bounds.
-/

namespace GrossCrossings.Directional.ThreeCuspProduct

open MeasureTheory Set

noncomputable section

def ratioSq (s t : ℝ) := (s / t) ^ 2

def productSq (s t : ℝ) := (s * t ^ 2) ^ 2

def cuspHeight (s t : ℝ) := (s ^ 2 * t)⁻¹

theorem height_product (s : ℝ) {t : ℝ} (ht : 0 < t) :
    ((cuspHeight s t)⁻¹) ^ 2 = ratioSq s t * productSq s t := by
  unfold cuspHeight ratioSq productSq
  rw [inv_inv]
  field_simp

theorem height_iff {s t H : ℝ} (hs : 0 < s) (ht : 0 < t) (hH : 0 < H) :
    H ≤ cuspHeight s t ↔ ratioSq s t * productSq s t ≤ (H⁻¹) ^ 2 := by
  have hd : 0 < cuspHeight s t := by unfold cuspHeight; positivity
  rw [← height_product s ht, sq_le_sq₀ (inv_nonneg.mpr hd.le) (inv_nonneg.mpr hH.le),
    inv_le_inv₀ hd hH]

/-- The two positive coordinates include their upper endpoints. -/
def region (u C : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc 0 1 ∧ p.2 ∈ Ioc 0 C ∧ p.1 * p.2 ≤ u}

def area (u C : ℝ) : ℝ := (volume (region u C)).toReal

/-- A continuous expression for the section length, including at x = 0. -/
def width (u C x : ℝ) := u / max (u / C) x

variable {u C : ℝ}

theorem measurable_region (u C : ℝ) : MeasurableSet (region u C) :=
  (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Ioc).inter
    (measurableSet_le (measurable_fst.mul measurable_snd) measurable_const))

theorem width_continuous (hu : 0 < u) (hC : 0 < C) : Continuous (width u C) := by
  exact continuous_const.div (continuous_const.max continuous_id)
    (fun x => (lt_of_lt_of_le (div_pos hu hC) (le_max_left _ x)).ne')

theorem section_eq (hu : 0 < u) (hC : 0 < C) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    Prod.mk x ⁻¹' region u C = Ioc 0 (width u C x) := by
  ext y
  change (x ∈ Ioc (0 : ℝ) 1 ∧ (0 < y ∧ y ≤ C) ∧ x * y ≤ u) ↔
    0 < y ∧ y ≤ u / max (u / C) x
  have hcut := div_pos hu hC
  rw [and_iff_right hx, le_div_iff₀ (hcut.trans_le (le_max_left _ _))]
  constructor
  · rintro ⟨⟨hy, hyC⟩, hxy⟩
    refine ⟨hy, ?_⟩
    rw [mul_max_of_nonneg _ _ hy.le, max_le_iff]
    refine ⟨?_, by rwa [mul_comm]⟩
    calc y * (u / C) ≤ C * (u / C) := mul_le_mul_of_nonneg_right hyC hcut.le
         _ = u := by field_simp
  · rintro ⟨hy, hp⟩
    rw [mul_max_of_nonneg _ _ hy.le, max_le_iff] at hp
    refine ⟨⟨hy, ?_⟩, by rw [mul_comm]; exact hp.2⟩
    apply (mul_le_mul_iff_left₀ hcut).mp
    calc y * (u / C) ≤ u := hp.1
         _ = C * (u / C) := by field_simp

/-- Integration of the vertical sections for the actual product measure. -/
theorem volume_eq_integral (hu : 0 < u) (hC : 0 < C) :
    volume (region u C) = ENNReal.ofReal (∫ x in (0 : ℝ)..1, width u C x) := by
  have hint : IntegrableOn (width u C) (Ioc 0 1) := (width_continuous hu hC).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] width u C :=
    Filter.Eventually.of_forall fun x => (div_nonneg hu.le
      ((div_pos hu hC).le.trans (le_max_left _ x)))
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_region u C),
    intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr (fun x => ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · rw [section_eq hu hC hx, Real.volume_Ioc, sub_zero, indicator_of_mem hx]
  · have hempty : Prod.mk x ⁻¹' region u C = ∅ := by
      ext y
      exact (iff_of_false (fun h => hx h.1) (notMem_empty y))
    rw [hempty, measure_empty, indicator_of_notMem hx]

/-- Split at u/C, where the horizontal cap meets the hyperbola. -/
theorem width_integral (hu : 0 < u) (hu1 : u ≤ 1) (hC : 1 ≤ C) :
    (∫ x in (0 : ℝ)..1, width u C x) = u * (1 + Real.log (C / u)) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hcut := div_pos hu hc
  have h1 : u / C ≤ 1 := (div_le_iff₀ hc).mpr (by rw [one_mul]; exact hu1.trans hC)
  have hcont := width_continuous hu hc
  have hleft : (∫ x in (0 : ℝ)..u / C, width u C x) = ∫ _ in (0 : ℝ)..u / C, C := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hcut.le]
    intro x hx
    rw [width, max_eq_left hx.2]
    field_simp
  have hright : (∫ x in u / C..1, width u C x) = ∫ x in u / C..1, u * x⁻¹ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h1]
    intro x hx
    rw [width, max_eq_right hx.1, div_eq_mul_inv]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (u / C))
      (hcont.intervalIntegrable (u / C) 1), hleft, hright, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, div_mul_cancel₀ _ hc.ne', intervalIntegral.integral_const_mul,
    integral_inv_of_pos hcut zero_lt_one, one_div, inv_div]
  ring

theorem area_eq (hu : 0 < u) (hu1 : u ≤ 1) (hC : 1 ≤ C) :
    area u C = u * (1 + Real.log (C / u)) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hlog := Real.log_nonneg ((one_le_div hu).mpr (hu1.trans hC))
  rw [area, volume_eq_integral hu hc, width_integral hu hu1 hC,
    ENNReal.toReal_ofReal (by positivity)]

/-- Only the constant term in the area depends on the upper cap. -/
theorem area_sub_area_one (hu : 0 < u) (hu1 : u ≤ 1) (hC : 1 ≤ C) :
    area u C - area u 1 = u * Real.log C := by
  have hc := zero_lt_one.trans_le hC
  rw [area_eq hu hu1 hC, area_eq hu hu1 le_rfl,
    Real.log_div hc.ne' hu.ne', Real.log_div one_ne_zero hu.ne', Real.log_one]
  ring

def strictRegion (u C : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc 0 1 ∧ p.2 ∈ Ioc 0 C ∧ p.1 * p.2 < u}

/-- The hyperbola has zero planar volume, so the tail may use strict inequality. -/
theorem level_zero (hu : 0 < u) :
    volume {p : ℝ × ℝ | p.1 * p.2 = u} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = u} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const |>.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  apply le_antisymm _ (bot_le)
  calc
    _ ≤ ∫⁻ x : ℝ, volume ({u / x} : Set ℝ) := by
      refine lintegral_mono (fun x => measure_mono ?_)
      intro y hxy
      change x * y = u at hxy
      have hx : x ≠ 0 := by
        intro h
        rw [h, zero_mul] at hxy
        exact hu.ne hxy
      exact (eq_div_iff hx).mpr ((mul_comm y x).trans hxy)
    _ = 0 := by simp

theorem strict_volume_eq (hu : 0 < u) (C : ℝ) :
    volume (strictRegion u C) = volume (region u C) := by
  refine le_antisymm (measure_mono fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩) ?_
  calc
    _ ≤ volume (strictRegion u C ∪ {p : ℝ × ℝ | p.1 * p.2 = u}) := by
      apply measure_mono
      intro p hp
      rcases hp.2.2.eq_or_lt with he | hl
      · exact Or.inr he
      exact Or.inl ⟨hp.1, hp.2.1, hl⟩
    _ ≤ volume (strictRegion u C) + volume {p : ℝ × ℝ | p.1 * p.2 = u} :=
      measure_union_le _ _
    _ = volume (strictRegion u C) := by rw [level_zero hu, add_zero]

theorem height_strict_iff {s t H : ℝ} (hs : 0 < s) (ht : 0 < t) (hH : 0 < H) :
    H < cuspHeight s t ↔ ratioSq s t * productSq s t < (H⁻¹) ^ 2 := by
  have hd : 0 < cuspHeight s t := by unfold cuspHeight; positivity
  rw [← height_product s ht, sq_lt_sq₀ (inv_nonneg.mpr hd.le) (inv_nonneg.mpr hH.le),
    inv_lt_inv₀ hd hH]

/-- In the capped length range, the strict height test is exactly the
strict product test. The unit cap additionally asks for s * t² ≤ 1. -/
theorem mem_strictRegion_iff {s t H : ℝ} (hs : 0 < s) (hst : s ≤ t) (hH : 0 < H) :
    (ratioSq s t, productSq s t) ∈ strictRegion ((H⁻¹)^2) C ↔
      productSq s t ≤ C ∧ H < cuspHeight s t := by
  have ht := hs.trans_le hst
  have hx : ratioSq s t ∈ Ioc (0 : ℝ) 1 :=
    ⟨pow_pos (div_pos hs ht) 2, pow_le_one₀ (div_pos hs ht).le ((div_le_one ht).mpr hst)⟩
  have hy : 0 < productSq s t := by unfold productSq; positivity
  change (ratioSq s t ∈ Ioc (0 : ℝ) 1 ∧ (0 < productSq s t ∧ productSq s t ≤ C) ∧
      ratioSq s t * productSq s t < (H⁻¹) ^ 2) ↔ _
  rw [and_iff_right hx, and_iff_right hy, height_strict_iff hs ht hH]

/-- The main term obtained from the single-plane region. -/
theorem area_at_height {H : ℝ} (hH : 1 ≤ H) (hC : 1 ≤ C) :
    area ((H⁻¹)^2) C = (H⁻¹)^2 * (1 + 2 * Real.log H + Real.log C) := by
  have hpos := zero_lt_one.trans_le hH
  have hu : 0 < (H⁻¹)^2 := by positivity
  have hu1 : (H⁻¹)^2 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hpos.le) (inv_le_one_of_one_le₀ hH)
  rw [area_eq hu hu1 hC, Real.log_div (zero_lt_one.trans_le hC).ne' hu.ne',
    Real.log_pow, Real.log_inv]
  push_cast
  ring

/-- Transfer the unit-cap and enlarged-cap comparisons to a lattice tail.
The comparisons, including their common normalization Z, are the only
probabilistic inputs. -/
theorem tail_bounds {H Z T : ℝ} (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hlower : area ((H⁻¹)^2) 1 / Z ≤ T) (hupper : T ≤ area ((H⁻¹)^2) C / Z) :
    0 ≤ T - (H⁻¹)^2 * (1 + 2 * Real.log H) / Z ∧
    T - (H⁻¹)^2 * (1 + 2 * Real.log H) / Z ≤ (H⁻¹)^2 * Real.log C / Z := by
  rw [area_at_height hH le_rfl, Real.log_one, add_zero] at hlower
  rw [area_at_height hH hC, mul_add, add_div] at hupper
  exact ⟨sub_nonneg.mpr hlower, sub_le_iff_le_add'.mpr hupper⟩

end

end GrossCrossings.Directional.ThreeCuspProduct
