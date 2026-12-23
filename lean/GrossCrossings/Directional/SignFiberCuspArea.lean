import GrossCrossings.Directional.SignFiberHaarDensity
import GrossCrossings.Directional.SignFiberMetric
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Real Set Filter
open scoped UpperHalfPlane ENNReal NNReal
/-!
# Hyperbolic area on the modular fundamental region

Work with the actual invariant measure on the upper half-plane. The
Jacobian and the one-dimensional integrals are those in SignFiberHaarDensity.
This step identifies the area of the closed region and the law of the
short coordinate there. It does not identify an arithmetic sample with
the invariant measure.
-/

namespace GrossCrossings.Directional.SignFiberCuspArea

open SignFiberHaarDensity

noncomputable section

/-- The part of the closed fundamental region selected by height. -/
def region (S : Set ℝ) : Set ℍ := ModularGroup.fd ∩ UpperHalfPlane.im ⁻¹' S

private def strip (S : Set ℝ) : Set (ℝ × ℝ) :=
  {p | (0 < p.2 ∧ p.1 ∈ slice p.2) ∧ p.2 ∈ S}

private theorem measurable_strip {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (strip S) := by
  have hs₁ := measurableSet_lt (measurable_const (a := (0:ℝ)))
    (show Measurable (fun p : ℝ × ℝ => p.2) from measurable_snd)
  have hs₂ := measurableSet_le (measurable_const (a := (1:ℝ)))
    (show Measurable (fun p : ℝ × ℝ => p.1^2 + p.2^2) by fun_prop)
  have hs₃ := measurableSet_le (show Measurable (fun p : ℝ × ℝ => |p.1|) by fun_prop)
    (measurable_const (a := (1/2:ℝ)))
  exact (hs₁.inter (hs₂.inter hs₃)).inter (measurable_snd hS)

private theorem image_region (S : Set ℝ) :
    UpperHalfPlane.coe '' region S = Complex.measurableEquivRealProd ⁻¹' strip S := by
  ext z
  constructor
  · rintro ⟨w,⟨hw,hz⟩,rfl⟩
    exact ⟨⟨w.im_pos,(mem_fd_iff w).mp hw⟩,hz⟩
  · rintro ⟨⟨hp,hs⟩,ht⟩
    let w : ℍ := ⟨z,hp⟩
    exact ⟨w,⟨(mem_fd_iff w).mpr hs,ht⟩,rfl⟩

def density (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / y ^ 2)

private theorem measurable_density : Measurable density := by
  unfold density
  fun_prop


/-- The shorter basis vector gives the actual least nonzero length
on the whole fundamental region, including boundary ties. -/
theorem shortest {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    IsLeast (SignFiberMetric.lengths (1 / √z.im) z.re) (1 / √z.im) :=
  SignFiberMetric.shortest_domain z.im_pos ((mem_fd_iff z).mp hz).2 ((mem_fd_iff z).mp hz).1

def coords (z : ℍ) : ℝ × ℝ := (z.re,z.im)

theorem measurable_coords : Measurable coords :=
  UpperHalfPlane.continuous_re.measurable.prodMk UpperHalfPlane.continuous_im.measurable

private theorem region_map {S : Set ℝ} (hS : MeasurableSet S) :
    Measure.map coords (volume.restrict (region S)) =
      (volume.restrict (strip S)).withDensity (fun p => density p.2) := by
  ext U hU
  rw [Measure.map_apply measurable_coords hU,Measure.restrict_apply (measurable_coords hU),
    withDensity_apply _ hU,Measure.restrict_restrict hU]
  have he : UpperHalfPlane.coe '' (coords ⁻¹' U ∩ region S) =
      Complex.measurableEquivRealProd ⁻¹' (U ∩ strip S) := by
    rw [preimage_inter,← image_region]
    ext z
    constructor
    · rintro ⟨w,⟨hw,hs⟩,rfl⟩
      exact ⟨hw,⟨w,hs,rfl⟩⟩
    · rintro ⟨hw,w,hs,rfl⟩
      exact ⟨w,⟨hw,hs⟩,rfl⟩
  rw [UpperHalfPlane.volume_eq_lintegral, he,
    ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun p => density p.2) (U ∩ strip S)]
  apply setLIntegral_congr_fun
    (Complex.measurableEquivRealProd.measurable (hU.inter (measurable_strip hS)))
  intro z hz
  change (↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / z.im^2)
  have hzp : 0 < z.im := hz.2.1.1
  rw [← ENNReal.ofReal_coe_nnreal]
  simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,coe_nnnorm,
    Real.norm_eq_abs,abs_of_pos hzp,div_pow,one_pow]

private theorem volume_strip {S : Set ℝ} (hS : MeasurableSet S) :
    volume (region S) = ∫⁻ p in strip S, density p.2 := by
  have h := congrArg (fun μ : Measure (ℝ × ℝ) => μ univ) (region_map hS)
  simpa only [Measure.map_apply measurable_coords MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using h

/-- The shear and the height factorize above the unit-height line. -/
theorem coords_map {a : ℝ} (ha : 1 ≤ a) :
    Measure.map coords (volume.restrict (region (Ici a))) =
      (volume.restrict (Icc (-(1/2):ℝ) (1/2))).prod ((volume.restrict (Ici a)).withDensity density) := by
  have hstrip : strip (Ici a) = Icc (-(1/2):ℝ) (1/2) ×ˢ Ici a := by
    ext p
    constructor
    · rintro ⟨⟨_,hx⟩,hy⟩
      exact ⟨abs_le.mp hx.2,hy⟩
    · rintro ⟨hx,hy⟩
      have h1 := ha.trans hy
      exact ⟨⟨zero_lt_one.trans_le h1,by rw [slice_above_one h1]; exact hx⟩,hy⟩
  have hp := prod_withDensity (μ := volume.restrict (Icc (-(1/2):ℝ) (1/2)))
    (ν := volume.restrict (Ici a)) (measurable_const (a := (1:ℝ≥0∞))) measurable_density
  rw [region_map measurableSet_Ici,hstrip,Measure.volume_eq_prod,← Measure.prod_restrict]
  have h1 (μ : Measure ℝ) : μ.withDensity (fun _ => 1) = μ := withDensity_one
  simpa only [one_mul,h1] using hp.symm

private theorem slices {S : Set ℝ} (hS : MeasurableSet S) :
    volume (region S) = ∫⁻ x in Icc (-(1/2):ℝ) (1/2),
      ∫⁻ y in Ici (√(1 - x ^ 2)) ∩ S, density y := by
  rw [volume_strip hS, ← lintegral_indicator (measurable_strip hS), Measure.volume_eq_prod,
    lintegral_prod ((strip S).indicator (fun p => density p.2)) ((measurable_density.comp measurable_snd).indicator
      (measurable_strip hS)).aemeasurable,
    ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc (-(1/2):ℝ) (1/2)
  · rw [indicator_of_mem hx,
      ← lintegral_indicator (measurableSet_Ici.inter hS) density]
    apply lintegral_congr
    intro y
    have he : (x,y) ∈ strip S ↔ y ∈ Ici (√(1-x^2)) ∩ S := by
      rw [← vertical_slice hx]
      rfl
    by_cases hy : (x,y) ∈ strip S
    · rw [indicator_of_mem hy,indicator_of_mem (he.mp hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (mt he.mpr hy)]
  · rw [indicator_of_notMem hx]
    have h : ∀ y : ℝ, (x,y) ∉ strip S := fun _ hy => hx (abs_le.mp hy.1.2.2)
    simp only [indicator_of_notMem (h _),lintegral_zero]

private theorem tail_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => 1 / y ^ 2) (Ici a) := by
  have hb : 0 < 1 / √a := by positivity
  have hi := (integrable_height_iff hb (fun _ => 1)).mpr
    ((show Continuous (fun s : ℝ => 2 * s * 1) by fun_prop).intervalIntegrable _ _)
  rwa [div_pow,one_pow,sq_sqrt ha.le,one_div_one_div] at hi

private theorem tail_mass {a : ℝ} (ha : 0 < a) :
    (∫⁻ y in Ici a, density y) = ENNReal.ofReal (1 / a) := by
  rw [← vertical_integral ha]
  exact (ofReal_integral_eq_lintegral_ofReal (tail_integrable ha)
    (Eventually.of_forall (fun y => by change 0 ≤ 1 / y ^ 2; positivity))).symm

private theorem positive_gap {x : ℝ} (hx : x ∈ Icc (-(1/2):ℝ) (1/2)) : 0 < 1-x^2 := by
  have hb := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)
  nlinarith

/-- Hyperbolic area of the standard closed modular fundamental region. -/
theorem volume_fd : volume ModularGroup.fd = ENNReal.ofReal (π/3) := by
  have hu : region univ = ModularGroup.fd := by simp [region]
  have hab : (-(1/2) : ℝ) ≤ 1/2 := by norm_num
  have hi : IntegrableOn (fun x : ℝ => 1 / √(1-x^2)) (Icc (-(1/2)) (1/2)) := by
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.div
      (show Continuous (fun x : ℝ => √(1-x^2)) by fun_prop).continuousOn
      (fun _ hx => (Real.sqrt_pos.mpr (positive_gap hx)).ne')
  rw [← hu,slices MeasurableSet.univ,← domain_area,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫⁻ x in Icc (-(1/2):ℝ) (1/2), ENNReal.ofReal (1 / √(1-x^2)) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp only
      rw [inter_univ]
      exact tail_mass (Real.sqrt_pos.mpr (positive_gap hx))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
        fun x => by change 0 ≤ 1 / √(1-x^2); positivity)]
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp only
      rw [vertical_slice hx, vertical_integral (Real.sqrt_pos.mpr (positive_gap hx))]

/-- Pushforward to the height axis. Under the cutoff no extra angular
or shear weight occurs: the full horizontal interval has length one. -/
theorem height_map {a : ℝ} (ha : 1 ≤ a) :
    Measure.map UpperHalfPlane.im (volume.restrict (region (Ici a))) =
      (volume.restrict (Ici a)).withDensity density := by
  ext S hS
  have him := UpperHalfPlane.continuous_im.measurable
  rw [Measure.map_apply him hS, Measure.restrict_apply (him hS),
    withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hpre : UpperHalfPlane.im ⁻¹' S ∩ region (Ici a) = region (S ∩ Ici a) := by
    ext z
    simp only [region, mem_inter_iff, mem_preimage]
    tauto
  rw [hpre, slices (hS.inter measurableSet_Ici)]
  have hx (x : ℝ) : Ici (√(1 - x^2)) ∩ (S ∩ Ici a) = S ∩ Ici a := by
    apply inter_eq_self_of_subset_right
    intro y hy
    have hs : √(1 - x^2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg x]⟩
    exact hs.trans (ha.trans hy.2)
  simp_rw [hx]
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

/-- Normalized integration of every measurable test of the short
coordinate. The normalization uses the area of the actual modular domain. -/
theorem cusp_integral {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (volume.real ModularGroup.fd)⁻¹ *
      (∫ z in region (Ici (1 / b^2)), g (1 / √z.im)) =
    ∫ s in (0 : ℝ)..b, 6 * s / π * g s := by
  have ha : 1 ≤ 1 / b^2 := (one_le_div (pow_pos hb 2)).mpr (pow_le_one₀ hb.le hb1)
  have hm : Measurable (fun y : ℝ => g (1 / √y)) := hg.comp (by fun_prop)
  have hfd : (volume.real ModularGroup.fd)⁻¹ = 3 / π := by
    rw [Measure.real,volume_fd,ENNReal.toReal_ofReal (by positivity),inv_div]
  rw [hfd, ← normalized_integral hb]
  congr 1
  rw [← integral_map (UpperHalfPlane.continuous_im.measurable.aemeasurable
    (μ := volume.restrict (region (Ici (1/b^2))))) hm.aestronglyMeasurable,
    height_map ha, integral_withDensity_eq_integral_toReal_smul measurable_density
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ici
  intro y _
  dsimp only
  rw [density,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

/-- The same calculation with the shear retained as an argument,
so that a conditional disk probability may depend on both variables. -/
theorem shear_integral {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    {g : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    (hi : IntegrableOn (fun z : ℍ => g z.re (1 / √z.im)) (region (Ici (1 / b^2)))) :
    (volume.real ModularGroup.fd)⁻¹ *
      (∫ z in region (Ici (1 / b^2)), g z.re (1 / √z.im)) =
    ∫ x in Icc (-(1/2):ℝ) (1/2), ∫ s in (0 : ℝ)..b, 6 * s / π * g x s := by
  have ha : 1 ≤ 1 / b^2 := (one_le_div (pow_pos hb 2)).mpr (pow_le_one₀ hb.le hb1)
  let h : ℝ × ℝ → ℝ := fun p => g p.1 (1 / √p.2)
  have hm : Measurable h := hg.comp (show Measurable (fun p : ℝ × ℝ => (p.1,1 / √p.2))
    by fun_prop)
  let μ := volume.restrict (region (Ici (1/b^2)))
  have hi' : Integrable h (Measure.map coords μ) :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_coords.aemeasurable).mpr hi
  have he : (∫ z, g z.re (1 / √z.im) ∂μ) = ∫ p, h p ∂Measure.map coords μ :=
    (integral_map measurable_coords.aemeasurable hm.aestronglyMeasurable).symm
  unfold μ at hi' he
  rw [coords_map ha] at hi' he
  rw [he, integral_prod h hi',← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  have hm' : Measurable (fun y : ℝ => g x (1 / √y)) :=
    hm.comp (show Measurable (fun y : ℝ => (x,y)) by fun_prop)
  dsimp only [h]
  rw [← height_map ha, integral_map UpperHalfPlane.continuous_im.measurable.aemeasurable
    hm'.aestronglyMeasurable]
  exact cusp_integral hb hb1 (hg.comp (show Measurable (fun y : ℝ => (x,y)) by fun_prop))

/-- For any positive cutoff the coordinate band is precisely the event
that the shortest length is at most the cutoff. -/
theorem region_eq_short {b : ℝ} (hb : 0 < b) :
    region (Ici (1 / b^2)) = {z : ℍ | z ∈ ModularGroup.fd ∧ 1 / √z.im ≤ b} := by
  ext z
  change (z ∈ ModularGroup.fd ∧ 1 / b ^ 2 ≤ z.im) ↔
    (z ∈ ModularGroup.fd ∧ 1 / √z.im ≤ b)
  apply and_congr_right
  intro _
  rw [div_le_iff₀ (pow_pos hb 2),div_le_iff₀ (Real.sqrt_pos.mpr z.im_pos),
    ← sq_le_sq₀ zero_le_one (mul_nonneg hb.le (Real.sqrt_nonneg _)),one_pow,mul_pow,
    Real.sq_sqrt z.im_pos.le,mul_comm z.im]

/-- The normalized distribution function of the shortest length up to one. -/
theorem short_mass {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    (volume.real ModularGroup.fd)⁻¹ *
      volume.real {z : ℍ | z ∈ ModularGroup.fd ∧ 1 / √z.im ≤ b} = 3 * b^2 / π := by
  have h := cusp_integral hb hb1 (measurable_const (a := (1:ℝ)))
  rw [setIntegral_const,smul_eq_mul,mul_one,region_eq_short hb] at h
  rw [h]
  simp only [mul_one]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    integral_id]
  ring

end
end GrossCrossings.Directional.SignFiberCuspArea
