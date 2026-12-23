import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Loss from trimming a marked box

The coordinates are R, Q and U. All intervals are open on the left and closed
on the right. Empty sections have length zero, even for large displacements.
-/

namespace GrossCrossings.Directional.ThreeBoxLoss

open MeasureTheory Set

noncomputable section

def clip (a b h : ℝ) : ℝ := max (b - a - 2 * h) 0

theorem clip_nn (a b h : ℝ) : 0 ≤ clip a b h := le_max_right _ _

theorem clip_volume (a b h : ℝ) :
    volume.real (Ioc (a + h) (b - h)) = clip a b h := by
  rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal', clip]
  congr 1
  ring

def kernel (R : ℝ) := (Real.sqrt R)⁻¹

theorem kernel_integrable : IntegrableOn kernel (Ioc 0 1) := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply hi.1.congr_fun _ measurableSet_Ioc
  intro x hx
  rw [kernel, Real.sqrt_eq_rpow]
  exact Real.rpow_neg hx.1.le _

theorem kernel_integral : (∫ R in Ioc (0 : ℝ) 1, kernel R) = 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have he : (∫ R in (0 : ℝ)..1, kernel R) = ∫ R in (0 : ℝ)..1, R ^ (-(1 / 2 : ℝ)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro R hR
    rw [kernel, Real.sqrt_eq_rpow]
    exact (Real.rpow_neg hR.1 _).symm
  rw [he, integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]

variable {a b c d e f δ : ℝ}

def innerR (a b δ : ℝ) := Ioc (a + 40 * δ) (b - 40 * δ)

theorem innerR_subset (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 ≤ δ) :
    innerR a b δ ⊆ Ioc (0 : ℝ) 1 := by
  exact Ioc_subset_Ioc (by linarith) (by linarith)

theorem inner_kernel (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 ≤ δ) :
    (∫ R in innerR a b δ, kernel R) ≤ 2 := by
  rw [← kernel_integral]
  refine setIntegral_mono_set kernel_integrable ?_ ?_
  · exact Filter.Eventually.of_forall (fun R => inv_nonneg.mpr (Real.sqrt_nonneg R))
  exact Filter.Eventually.of_forall (fun _ h => innerR_subset ha hb hδ h)

def sectionWidth (e f δ R : ℝ) := clip e f (40 * δ / Real.sqrt R)

private theorem section_formula (e f δ : ℝ) :
    sectionWidth e f δ = fun R => max (f - e - 80 * δ * kernel R) 0 := by
  funext R
  rw [sectionWidth, clip, kernel, div_eq_mul_inv]
  congr 1
  ring

private theorem linear_integrable (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 ≤ δ) (e f : ℝ) :
    IntegrableOn (fun R => f - e - 80 * δ * kernel R) (innerR a b δ) := by
  have hi := kernel_integrable.mono_set (innerR_subset ha hb hδ)
  have hc : IntegrableOn (fun _ => f - e) (innerR a b δ) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  exact hc.sub (hi.const_mul _)

theorem section_integrable (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 ≤ δ) (e f : ℝ) :
    IntegrableOn (sectionWidth e f δ) (innerR a b δ) := by
  rw [section_formula]
  exact (linear_integrable ha hb hδ e f).pos_part

theorem section_lower (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 ≤ δ) (e f : ℝ) :
    clip a b (40 * δ) * (f - e) - 160 * δ ≤
      ∫ R in innerR a b δ, sectionWidth e f δ R := by
  have hi := kernel_integrable.mono_set (innerR_subset ha hb hδ)
  have hc : IntegrableOn (fun _ => f - e) (innerR a b δ) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  calc
    _ ≤ ∫ R in innerR a b δ, f - e - 80 * δ * kernel R := by
      rw [integral_sub hc (hi.const_mul _), setIntegral_const, smul_eq_mul,
        integral_const_mul, show volume.real (innerR a b δ) = _ from clip_volume a b (40 * δ)]
      linarith only [mul_le_mul_of_nonneg_left (inner_kernel ha hb hδ) hδ]
    _ ≤ _ := by
      apply integral_mono (linear_integrable ha hb hδ e f) (section_integrable ha hb hδ e f)
      intro R
      rw [section_formula]
      exact le_max_left _ _

def innerIntegral (a b c d e f δ : ℝ) : ℝ :=
  clip c d (40 * δ) * ∫ R in innerR a b δ, sectionWidth e f δ R

/-- The R and Q losses are at most 80δ each. Integration bounds the U loss by 160δ. -/
theorem integral_loss (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (_hcd : c ≤ d) (hd : d ≤ 1) (he : 0 ≤ e) (hef : e ≤ f) (hf : f ≤ 1)
    (hδ : 0 ≤ δ) :
    (b - a) * (d - c) * (f - e) - 320 * δ ≤ innerIntegral a b c d e f δ := by
  have hq := clip_nn c d (40 * δ)
  have hq1 : clip c d (40 * δ) ≤ 1 := max_le (by linarith) zero_le_one
  have hr : b - a - 80 * δ ≤ clip a b (40 * δ) := by
    unfold clip
    exact le_trans (by linarith) (le_max_left _ _)
  have hs : d - c - 80 * δ ≤ clip c d (40 * δ) := by
    unfold clip
    exact le_trans (by linarith) (le_max_left _ _)
  have hu := sub_nonneg.mpr hef
  have hru : (b - a) * (f - e) ≤ 1 :=
    mul_le_one₀ (by linarith) hu (by linarith)
  have hqu : clip c d (40 * δ) * (f - e) ≤ 1 :=
    mul_le_one₀ hq1 hu (by linarith)
  unfold innerIntegral
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (section_lower ha hb hδ e f) hq)
  linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg (sub_nonneg.mpr hab) hu),
    mul_le_mul_of_nonneg_right hr (mul_nonneg hq hu),
    mul_le_mul_of_nonneg_left hru hδ, mul_le_mul_of_nonneg_left hqu hδ,
    mul_le_mul_of_nonneg_left hq1 hδ]

/-- The subset of the original box kept after the three two-sided trims. -/
def innerBox (a b c d e f δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ innerR a b δ ∧ p.2.1 ∈ Ioc (c + 40 * δ) (d - 40 * δ) ∧
    p.2.2 ∈ Ioc (e + 40 * δ / Real.sqrt p.1) (f - 40 * δ / Real.sqrt p.1)}

theorem measurable_innerBox (a b c d e f δ : ℝ) :
    MeasurableSet (innerBox a b c d e f δ) := by
  have ht : Measurable (fun p : ℝ × ℝ × ℝ => 40 * δ / Real.sqrt p.1) := by fun_prop
  exact (measurable_fst measurableSet_Ioc).inter
    (((measurable_fst.comp measurable_snd) measurableSet_Ioc).inter
      ((measurableSet_lt (measurable_const.add ht) (measurable_snd.comp measurable_snd)).inter
       (measurableSet_le (measurable_snd.comp measurable_snd) (measurable_const.sub ht))))

private theorem volume_clip (a b t : ℝ) :
    volume (Ioc (a + t) (b - t)) = ENNReal.ofReal (clip a b t) := by
  rw [Real.volume_Ioc, clip, show b - t - (a + t) = b - a - 2 * t by ring]
  simp

theorem volume_innerBox (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 ≤ δ) (c d e f : ℝ) :
    volume.real (innerBox a b c d e f δ) = innerIntegral a b c d e f δ := by
  have hq := clip_nn c d (40 * δ)
  have hi := (section_integrable ha hb hδ e f).const_mul (clip c d (40 * δ))
  have hnn : 0 ≤ᵐ[volume.restrict (innerR a b δ)]
      fun R => clip c d (40 * δ) * sectionWidth e f δ R :=
    Filter.Eventually.of_forall (fun R => mul_nonneg hq (clip_nn _ _ _))
  have hvol : volume (innerBox a b c d e f δ) =
      ENNReal.ofReal (∫ R in innerR a b δ, clip c d (40 * δ) * sectionWidth e f δ R) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_innerBox _ _ _ _ _ _ _),
      ofReal_integral_eq_lintegral_ofReal hi hnn, ← lintegral_indicator
        (show MeasurableSet (innerR a b δ) from measurableSet_Ioc)]
    refine lintegral_congr (fun R => ?_)
    by_cases hR : R ∈ innerR a b δ
    · have hsec : Prod.mk R ⁻¹' innerBox a b c d e f δ =
          Ioc (c + 40 * δ) (d - 40 * δ) ×ˢ
            Ioc (e + 40 * δ / Real.sqrt R) (f - 40 * δ / Real.sqrt R) := by
        ext p
        simp only [mem_preimage, innerBox, mem_ofPred_eq, hR, true_and, mem_prod]
      rw [hsec, Measure.volume_eq_prod, Measure.prod_prod, volume_clip, volume_clip,
        indicator_of_mem hR, ENNReal.ofReal_mul hq]
      rfl
    · have hempty : Prod.mk R ⁻¹' innerBox a b c d e f δ = ∅ := by
        ext p
        exact iff_of_false (fun h => hR h.1) (notMem_empty p)
      rw [hempty, measure_empty, indicator_of_notMem hR]
  rw [Measure.real_def, hvol, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),
    integral_const_mul, innerIntegral]

/-- The estimate is for product Lebesgue volume, including if an interval disappears. -/
theorem box_loss (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) (he : 0 ≤ e) (hef : e ≤ f) (hf : f ≤ 1)
    (hδ : 0 ≤ δ) :
    (b - a) * (d - c) * (f - e) - 320 * δ ≤ volume.real (innerBox a b c d e f δ) := by
  rw [volume_innerBox ha hb hδ]
  exact integral_loss ha hab hb hc hcd hd he hef hf hδ

/-- The same comparison written entirely with the two sets' real volumes. -/
theorem volume_loss (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) (he : 0 ≤ e) (hef : e ≤ f) (hf : f ≤ 1)
    (hδ : 0 ≤ δ) :
    volume.real (Ioc a b ×ˢ (Ioc c d ×ˢ Ioc e f)) - 320 * δ ≤
      volume.real (innerBox a b c d e f δ) := by
  rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd), ENNReal.toReal_ofReal (sub_nonneg.mpr hef),
    ← mul_assoc]
  exact box_loss ha hab hb hc hcd hd he hef hf hδ

end

end GrossCrossings.Directional.ThreeBoxLoss
