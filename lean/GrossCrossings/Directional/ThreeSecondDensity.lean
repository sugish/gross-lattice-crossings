import GrossCrossings.Directional.ThreeFrameIntegral
import GrossCrossings.Directional.ThreeLengthDensity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The ratio of the two lengths when cutting on the second

The unscaled triangular density is s³t ds dt. Integrating first in
s gives the exact law of s/t on each event t ≤ T. The proof identifies
the support at t = 0 as well, so no assumption about boundary atoms
is needed for the change of inequalities.
-/

namespace GrossCrossings.Directional.ThreeSecondDensity

open MeasureTheory Set ThreeLengthDensity

noncomputable section

private def cone (x T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc 0 (x * p.2)}

private theorem cone_eq {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (T : ℝ) :
    {p : ℝ × ℝ | p.1 / p.2 ≤ x ∧ p.2 ≤ T} ∩ {p | 0 ≤ p.1 ∧ p.1 ≤ p.2} = cone x T := by
  ext ⟨s,t⟩
  simp only [mem_inter_iff, mem_ofPred_eq, cone, mem_Icc]
  constructor
  · rintro ⟨⟨h,ht⟩,hs,hst⟩
    refine ⟨⟨hs.trans hst,ht⟩,hs,?_⟩
    rcases (hs.trans hst).eq_or_lt with he|hp
    · simpa only [← he, mul_zero] using hst
    · exact (div_le_iff₀ hp).mp h
  · rintro ⟨⟨ht,hT⟩,hs,hst⟩
    have hle := hst.trans (mul_le_of_le_one_left ht hx₁)
    refine ⟨⟨?_,hT⟩,hs,hle⟩
    rcases ht.eq_or_lt with he|hp
    · simpa only [← he, div_zero] using hx
    · exact (div_le_iff₀ hp).mpr hst

private theorem sliced (x T : ℝ) :
    (∫⁻ p in cone x T, ENNReal.ofReal (p.1^3 * p.2)) =
      ∫⁻ t in Icc 0 T, ∫⁻ s in Icc 0 (x*t), ENNReal.ofReal (s^3 * t) := by
  let f := fun p : ℝ × ℝ => ENNReal.ofReal (p.1^3 * p.2)
  have hm : MeasurableSet (cone x T) :=
    (measurable_snd measurableSet_Icc).inter
      ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_const.mul measurable_snd)))
  have hf : Measurable f := by unfold f; fun_prop
  rw [Measure.volume_eq_prod ℝ ℝ, ← lintegral_indicator hm,
    lintegral_prod_symm _ (hf.indicator hm).aemeasurable,
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Icc 0 T
  · rw [indicator_of_mem ht, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    simp only [indicator, cone, mem_ofPred_eq, ht, true_and, f]
  · rw [indicator_of_notMem ht]
    simp only [indicator, cone, mem_ofPred_eq, ht, false_and, if_false, lintegral_zero]

private theorem inner {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    (∫⁻ s in Icc 0 (x*t), ENNReal.ofReal (s^3 * t)) =
      ENNReal.ofReal (t * ∫ s in (0:ℝ)..x*t, s^3) := by
  have hf : Continuous (fun s : ℝ => s^3 * t) := by fun_prop
  have hi : IntegrableOn (fun s : ℝ => s^3 * t) (Icc 0 (x*t)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc 0 (x*t))] (fun s => s^3 * t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc (a := 0) (b := x*t))] with s hs
    exact mul_nonneg (pow_nonneg hs.1 _) ht
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_mul_const,
    intervalIntegral.integral_of_le (mul_nonneg hx ht), integral_Icc_eq_integral_Ioc, mul_comm]

private theorem integrated {x T : ℝ} (hx : 0 ≤ x) (hT : 0 ≤ T) :
    (∫⁻ p in cone x T, ENNReal.ofReal (p.1^3 * p.2)) =
      ENNReal.ofReal (T^6*x^4/24) := by
  let F := fun t : ℝ => t * ∫ s in (0:ℝ)..x*t, s^3
  have hc : Continuous F := by
    unfold F
    simp_rw [integral_pow]
    fun_prop
  have hi : IntegrableOn F (Icc 0 T) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 T)] F := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc (a := 0) (b := T))] with t ht
    exact mul_nonneg ht.1 (intervalIntegral.integral_nonneg (mul_nonneg hx ht.1)
      (fun s hs => pow_nonneg hs.1 _))
  have hval : (∫ t in Icc 0 T, F t) = T^6*x^4/24 := by
    have hb := ThreeFrameIntegral.box_eq T x 1 12
    unfold ThreeFrameIntegral.box at hb
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
    unfold F
    norm_num [intervalIntegral.integral_const, smul_eq_mul] at hb ⊢
    exact hb
  rw [sliced, ← hval, ofReal_integral_eq_lintegral_ofReal hi hn]
  exact setLIntegral_congr_fun measurableSet_Icc fun _ ht => inner hx ht.1

/-- The raw mass of a ratio cutoff and a second-length cutoff. -/
theorem ratio {x T : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hT : 0 ≤ T) :
    density {p | p.1 / p.2 ≤ x ∧ p.2 ≤ T} =
      ENNReal.ofReal (T^6*x^4/24) := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 / p.2 ≤ x ∧ p.2 ≤ T} :=
    (measurableSet_le (measurable_fst.div measurable_snd) measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)
  rw [density, withDensity_apply _ hm, Measure.restrict_restrict hm, cone_eq hx hx₁]
  exact integrated hx hT

end

end GrossCrossings.Directional.ThreeSecondDensity
