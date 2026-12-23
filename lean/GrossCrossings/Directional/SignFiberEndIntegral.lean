import GrossCrossings.Directional.SignFiberIntegrate
import GrossCrossings.Directional.SignFiberAssembly
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Integrating the two ends of the free-sign count

Section 3 of `poisson-fiber-law.md`. With M W^j possible tuples,
dropping the vertical test costs at most exp(2 e m) W^j. This
includes the exceptional all-free set. At the opposite end the
vertical bound restores the factor 1/M, with constant 2.
-/

namespace GrossCrossings.Directional.SignFiberEndIntegral

open Real MeasureTheory Set SignFiberIntegrate
open scoped Interval

noncomputable section

variable {M W x u a ε e C : ℝ} {m j : ℕ} {F : ℝ → ℝ}

/-- Measurability and the same pointwise envelope guarantee a genuine
integral, without a separate continuity assumption on the test. -/
theorem envelope_integrable (j : ℕ) (hM : 0 < M) (hW : 0 ≤ W)
    (hu : 0 < u) (ha : 0 ≤ a) (hf : Measurable F)
    (hF : ∀ s ∈ Ioc 0 (u * a), |F s| ≤ C) :
    IntervalIntegrable (weighted (M * W ^ j) F) volume 0 (u * a) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (mul_nonneg hu.le ha)]
  have hi : IntegrableOn (fun s : ℝ ↦ 6 * s / π * (M * W ^ j) * C) (Ioc 0 (u * a)) := by
    apply Continuous.integrableOn_Ioc
    fun_prop
  have hm : Measurable (weighted (M * W ^ j) F) := by
    unfold weighted
    fun_prop
  refine Integrable.mono' hi hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs' := hs.1
  unfold weighted
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * s / π * (M * W ^ j))]
  exact mul_le_mul_of_nonneg_left (hF s hs) (by positivity)

/-- The integral of a constant envelope, before bounding the disk threshold.
Only positive s are tested, and the majorant is integrable on the entire
interval. -/
theorem envelope (j : ℕ) (hM : 0 < M) (hW : 0 ≤ W) (hu : 0 < u)
    (hu2 : u ^ 2 = x / (π * M)) (ha : 0 ≤ a)
    (hF : ∀ s ∈ Ioc 0 (u * a), |F s| ≤ C) :
    |∫ s in (0 : ℝ)..u * a, weighted (M * W ^ j) F s| ≤
      3 * x / π ^ 2 * a ^ 2 * C * W ^ j := by
  have hm : (∫ s in (0 : ℝ)..u * a, 6 * s / π * (M * W ^ j) * C) =
      3 * x / π ^ 2 * a ^ 2 * C * W ^ j := by
    have hi := error_integral u a (M * W ^ j) 0 C
    simp only [zero_mul, zero_add, cost, hu2] at hi
    rw [hi]
    field_simp
    ring
  rw [← hm, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le (mul_nonneg hu.le ha)
  · refine Filter.Eventually.of_forall fun s hs ↦ ?_
    have hnon := hs.1
    unfold weighted
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * s / π * (M * W ^ j))]
    exact mul_le_mul_of_nonneg_left (hF s hs) (by positivity)
  · exact (show Continuous (fun s : ℝ ↦ 6 * s / π * (M * W ^ j) * C)
      by fun_prop).intervalIntegrable _ _

private theorem scale_le (hx : x ≤ 2) : 3 * x / π ^ 2 ≤ 2 / 3 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three]

private theorem envelope_le (j : ℕ) (hM : 0 < M) (hW : 0 ≤ W) (hu : 0 < u)
    (hu2 : u ^ 2 = x / (π * M)) (hx : 0 < x) (hx' : x ≤ 2)
    (ha : 0 ≤ a) (ha' : a ≤ exp (e * m)) (hC : 0 ≤ C)
    (hF : ∀ s ∈ Ioc 0 (u * a), 0 ≤ F s ∧ F s ≤ C) :
    |∫ s in (0 : ℝ)..u * a, weighted (M * W ^ j) F s| ≤
      2 / 3 * exp (2 * e * m) * C * W ^ j := by
  refine (envelope (C := C) j hM hW hu hu2 ha (fun s hs ↦ ?_)).trans ?_
  · rw [abs_of_nonneg (hF s hs).1]
    exact (hF s hs).2
  · have hex : exp (2 * e * m) = exp (e * m) ^ 2 := by
      rw [mul_assoc, two_mul, exp_add, sq]
    rw [hex]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha' 2)
        (by positivity : 0 ≤ 3 * x / π ^ 2)).trans
          (mul_le_mul_of_nonneg_right (scale_le hx') (sq_nonneg _))) hC) (pow_nonneg hW _)

/-- No vertical saving is needed at this end, even when j = m. -/
theorem many (j : ℕ) (hM : 0 < M) (hW : 0 ≤ W) (hu : 0 < u)
    (hu2 : u ^ 2 = x / (π * M)) (hx : 0 < x) (hx' : x ≤ 2)
    (ha : 0 ≤ a) (ha' : a ≤ exp (e * m))
    (hF : ∀ s ∈ Ioc 0 (u * a), 0 ≤ F s ∧ F s ≤ 1) :
    |∫ s in (0 : ℝ)..u * a, weighted (M * W ^ j) F s| ≤
      exp (2 * e * m) * W ^ j := by
  refine (envelope_le j hM hW hu hu2 hx hx' ha ha' zero_le_one hF).trans ?_
  rw [mul_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (exp_pos _).le (by norm_num)) (pow_nonneg hW _)

/-- The small vertical discrepancy is absorbed by the cutoff since
exp(e m) ≥ 1. This gives exactly the denominator needed at the left end. -/
theorem few (j : ℕ) (hM : 0 < M) (hW : 0 ≤ W) (hu : 0 < u)
    (hu2 : u ^ 2 = x / (π * M)) (hx : 0 < x) (hx' : x ≤ 2)
    (ha : 0 ≤ a) (ha' : a ≤ exp (e * m)) (he : 0 ≤ e) (hε : ε ≤ 1 / M)
    (hF : ∀ s ∈ Ioc 0 (u * a), 0 ≤ F s ∧ F s ≤ 2 * u * s + ε) :
    |∫ s in (0 : ℝ)..u * a, weighted (M * W ^ j) F s| ≤
      2 * exp (3 * e * m) / M * W ^ j := by
  have hu' : u ^ 2 ≤ 1 / M := by
    rw [hu2, div_le_div_iff₀ (by positivity) hM, one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hM.le
  have hv (s : ℝ) (hs : s ∈ Ioc 0 (u * a)) :
      0 ≤ F s ∧ F s ≤ 3 * exp (e * m) / M := by
    refine ⟨(hF s hs).1, (hF s hs).2.trans ?_⟩
    have hi := mul_le_mul_of_nonneg_left hs.2 hu.le
    rw [← mul_assoc, ← sq] at hi
    have hb := hi.trans (mul_le_mul hu' ha' ha (by positivity))
    have hc := div_le_div_of_nonneg_right (one_le_exp (by positivity : 0 ≤ e * m)) hM.le
    simp only [div_eq_mul_inv] at hb hε hc ⊢
    linarith only [hb, hε, hc]
  refine (envelope_le j hM hW hu hu2 hx hx' ha ha' (by positivity) hv).trans_eq ?_
  rw [show 3 * e * (m : ℝ) = 2 * e * m + e * m by ring, exp_add]
  ring

open SignFiberAssembly

/-- Supply the two endpoint fields of the finite assembly from pointwise
bounds. The middle estimate is independent. No restriction j < m is
imposed on the representation of an endpoint as a weighted integral. -/
theorem conditional {ι : Type*} {I : Finset ι} {r d : ℕ} {G : ℝ} {X : Data ι}
    (hu : 0 < u) (hu2 : u ^ 2 = x / (π * SignFiberAssembly.M I))
    (hx : 0 < x) (hx' : x ≤ 2) (ha : 0 ≤ a) (ha' : a ≤ exp (e * I.card))
    (he : 0 ≤ e) (hε : ε ≤ 1 / SignFiberAssembly.M I)
    (hcentral : 0 ≤ X.central)
    (hfew : 2 * exp (3 * e * I.card) ≤ X.few)
    (hmany : exp (2 * e * I.card) ≤ X.many)
    (hmid : ∀ J ∈ I.powerset, d < J.card → d < I.card - J.card →
      |X.single J - G / SignFiberAssembly.M I * w r ^ J.card| ≤
        X.central / SignFiberAssembly.M I * w r ^ J.card)
    (hl : ∀ J ∈ I.powerset, J.card ≤ d → ∃ F : ℝ → ℝ,
      X.single J = (∫ s in (0 : ℝ)..u * a,
        weighted (SignFiberAssembly.M I * w r ^ J.card) F s) ∧
      ∀ s ∈ Ioc 0 (u * a), 0 ≤ F s ∧ F s ≤ 2 * u * s + ε)
    (hr : ∀ J ∈ I.powerset, I.card - J.card ≤ d → ∃ F : ℝ → ℝ,
      X.single J = (∫ s in (0 : ℝ)..u * a,
        weighted (SignFiberAssembly.M I * w r ^ J.card) F s) ∧
      ∀ s ∈ Ioc 0 (u * a), 0 ≤ F s ∧ F s ≤ 1) :
    Conditional I r d G X := by
  have hM : 0 < SignFiberAssembly.M I := by unfold SignFiberAssembly.M; positivity
  have hw : 0 ≤ w r := by unfold w; positivity
  refine ⟨hcentral, le_trans (by positivity) hfew, le_trans (by positivity) hmany,
    hmid, ?_, ?_⟩
  · intro J hJ hj
    obtain ⟨F, hEq, hF⟩ := hl J hJ hj
    rw [hEq]
    exact (few J.card hM hw hu hu2 hx hx' ha ha' he hε hF).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfew hM.le) (pow_nonneg hw _))
  · intro J hJ hj
    obtain ⟨F, hEq, hF⟩ := hr J hJ hj
    rw [hEq]
    exact (many J.card hM hw hu hu2 hx hx' ha ha' hF).trans
      (mul_le_mul_of_nonneg_right hmany (pow_nonneg hw _))

end

end GrossCrossings.Directional.SignFiberEndIntegral
