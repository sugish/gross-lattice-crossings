import GrossCrossings.Directional.WindowAngleError

/-! # Quantitative conditional integral comparison

Normalized test expectations on the chart of lengths and angles differ
from their uniform limiting values by two errors. The density distortion
is at most exp(n h) - 1. The rest is the change of the test when the
signed log coordinates are replaced by rescaled ordinary cosines.
-/

namespace GrossCrossings.Directional.WindowAngle

open Real MeasureTheory Set

noncomputable section

private theorem comparison {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NeZero μ] {W F G : X → ℝ} {A K δ : ℝ}
    (hw : Measurable W) (hf : Measurable F) (hg : Measurable G)
    (hb : ∀ᵐ x ∂μ, 1 ≤ W x ∧ W x ≤ A)
    (hF : ∀ x, |F x| ≤ K) (hG : ∀ x, |G x| ≤ K) (hk : 0 ≤ K)
    (hd : ∀ᵐ x ∂μ, |F x - G x| ≤ δ) :
    |(∫ x, W x * F x ∂μ) / (∫ x, W x ∂μ) - (∫ x, G x ∂μ) / μ.real univ| ≤
      K * (A - 1) + δ := by
  let D := μ.real univ
  let Z := ∫ x, W x ∂μ
  let C := Z / D
  have hD : 0 < D := measureReal_univ_pos
  have hW : Integrable W μ := by
    refine (integrable_const A).mono' hw.aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx.1)]
    exact hx.2
  have hlo : D ≤ Z := by
    have H := integral_mono_ae (integrable_const (1:ℝ)) hW
      (hb.mono (fun x hx => hx.1))
    simpa [D, Z] using H
  have hhi : Z ≤ A * D := by
    have H := integral_mono_ae hW (integrable_const A)
      (hb.mono (fun x hx => hx.2))
    simpa [D, Z, mul_comm] using H
  have hZ : 0 < Z := hD.trans_le hlo
  have hC₁ : 1 ≤ C := (le_div_iff₀ hD).mpr (by simpa using hlo)
  have hC₂ : C ≤ A := (div_le_iff₀ hD).mpr hhi
  have hI : Integrable (fun x => W x * F x) μ := by
    refine (integrable_const (A * K)).mono' (hw.mul hf).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans hx.1)]
    exact mul_le_mul hx.2 (hF x) (abs_nonneg _) (zero_le_one.trans (hC₁.trans hC₂))
  have hJ : Integrable G μ := (integrable_const K).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [norm_eq_abs] using hG x)
  have hB := (integrable_const (μ := μ) (K * (A - 1))).add (hW.mul_const δ)
  have hdiff : |∫ x, W x * F x - C * G x ∂μ| ≤
      ∫ x, K * (A - 1) + W x * δ ∂μ := by
    rw [← norm_eq_abs]
    refine norm_integral_le_of_norm_le hB ?_
    filter_upwards [hb, hd] with x hx ht
    have H : |W x - C| ≤ A - 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [norm_eq_abs, show W x * F x - C * G x =
        G x * (W x - C) + W x * (F x - G x) by ring]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul (hG x) H (abs_nonneg _) hk
    · rw [abs_mul, abs_of_nonneg (zero_le_one.trans hx.1)]
      exact mul_le_mul_of_nonneg_left ht (zero_le_one.trans hx.1)
  rw [integral_sub hI (hJ.const_mul C), integral_const_mul,
      integral_add (integrable_const _) (hW.mul_const δ), integral_const,
      smul_eq_mul, integral_mul_const] at hdiff
  have hscale : (∫ x, G x ∂μ) / μ.real univ = C * (∫ x, G x ∂μ) / Z := by
    change (∫ x, G x ∂μ) / D = (Z / D) * (∫ x, G x ∂μ) / Z
    field_simp
  rw [hscale, ← sub_div, abs_div, abs_of_pos hZ]
  apply (div_le_iff₀ hZ).mpr
  refine hdiff.trans ?_
  change D * (K * (A - 1)) + Z * δ ≤ (K * (A - 1) + δ) * Z
  have hka : 0 ≤ K * (A - 1) := mul_nonneg hk (sub_nonneg.mpr (hC₁.trans hC₂))
  linarith [mul_le_mul_of_nonneg_right hlo hka]

variable {n : ℕ} {h : ℝ}

theorem distance (hh : 0 ≤ h) {u : Input n} (hu : u ∈ domain n) :
    dist (observation h u) (observation 0 u) ≤ h + √(2*h)/2 := by
  have ht : 0 ≤ h + √(2*h)/2 := by positivity
  have hs : ∑ q, u.2 q ^ 2 ≤ 1 :=
    le_trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hu.1 i))) hu.2
  rw [observation_zero, observation, Prod.dist_eq, dist_self, max_le_iff]
  refine ⟨ht, (dist_pi_le_iff ht).mpr ?_⟩
  intro p
  rw [Real.dist_eq]
  exact cosine_error hh hs p

theorem joint_error (n : ℕ) (hh : 0 ≤ h)
    (f : Output n → ℝ) (hf : Continuous f)
    {K L : ℝ} (hk : ∀ x, |f x| ≤ K) (hl : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L * dist x y) :
    |(∫ u in domain n, weight h u.2 * f (observation h u)) /
      (∫ u in domain n, weight h u.2) -
      (∫ u in domain n, f ((u.1, 1 - energy u), u.2)) / volume.real (domain n)| ≤
      K * (exp (n * h) - 1) + L * (h + √(2*h)/2) := by
  have : IsFiniteMeasure (volume.restrict (domain n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (domain_compact n).measure_lt_top⟩
  have : NeZero (volume.restrict (domain n)) := by
    constructor
    intro he
    have ht := Measure.restrict_apply_univ (μ := volume) (s := domain n)
    rw [he, Measure.coe_zero, Pi.zero_apply] at ht
    exact (domain_pos n).ne ht
  have hu := ae_restrict_mem (μ := volume) (domain_closed n).measurableSet
  have hb : ∀ᵐ u ∂volume.restrict (domain n), 1 ≤ weight h u.2 ∧ weight h u.2 ≤ exp (n * h) := by
    filter_upwards [hu] with u hU
    exact weight_bounds hh (le_trans (le_add_of_nonneg_left
      (Finset.sum_nonneg (fun i _ => hU.1 i))) hU.2)
  have hd : ∀ᵐ u ∂volume.restrict (domain n),
      |f (observation h u) - f (observation 0 u)| ≤ L * (h + √(2*h)/2) := by
    filter_upwards [hu] with u hU
    exact (hlip _ _).trans (mul_le_mul_of_nonneg_left (distance hh hU) hl)
  have H := comparison (weight_measurable h)
    (hf.measurable.comp (observation_measurable h))
    (hf.measurable.comp (observation_measurable 0)) hb
    (fun _ => hk _) (fun _ => hk _) ((abs_nonneg _).trans (hk 0)) hd
  simpa only [Function.comp_apply, observation_zero, Measure.real,
    Measure.restrict_apply_univ] using H

end

end GrossCrossings.Directional.WindowAngle
