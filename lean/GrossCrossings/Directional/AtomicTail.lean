import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith

/-!
# Moment integral of a power-law tail

If a measurable tail probability F(t) is comparable to t^(-2/d) above
a positive threshold, the weighted tail integral converges exactly
for d*s < 2. This includes divergence at the critical exponent.
The comparison bounds on F are hypotheses.
-/

open MeasureTheory Set

namespace GrossCrossings.Directional.AtomicTail

/-- Compare the weighted integrand with a single power on the tail.
All exponents are real. The proof needs only d > 0. -/
theorem moment_integral_iff {d T c C : ℝ} {F : ℝ → ℝ} (s : ℝ)
    (hd : 0 < d) (hT : 0 < T) (hc : 0 < c) (hF : Measurable F)
    (hlo : ∀ t : ℝ, T < t → c * t ^ (-2/d) ≤ F t)
    (hhi : ∀ t : ℝ, T < t → F t ≤ C * t ^ (-2/d)) :
    IntegrableOn (fun t : ℝ => t ^ (s-1) * F t) (Ioi T) volume ↔ d*s < 2 := by
  have hpow : IntegrableOn (fun t : ℝ => t ^ ((s-1) + -2/d)) (Ioi T) volume ↔
      d*s < 2 := by
    rw [integrableOn_Ioi_rpow_iff hT, mul_comm d s, ← lt_div_iff₀ hd, neg_div]
    constructor <;> intro h <;> linarith
  rw [← hpow]
  unfold IntegrableOn
  constructor
  · intro h
    refine (h.const_mul c⁻¹).mono_nonneg
      (measurable_id.pow_const ((s-1) + -2/d)).aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hT.trans ht).le _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hT.trans ht
      rw [le_inv_mul_iff₀ hc, Real.rpow_add ht', mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (hlo t ht) (Real.rpow_nonneg ht'.le _)
  · intro h
    refine (h.const_mul C).mono_nonneg
      ((measurable_id.pow_const (s-1)).mul hF).aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hT.trans ht
      exact mul_nonneg (Real.rpow_nonneg ht'.le _)
        ((mul_nonneg hc.le (Real.rpow_nonneg ht'.le _)).trans (hlo t ht))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := hT.trans ht
      rw [Real.rpow_add ht', mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hhi t ht) (Real.rpow_nonneg ht'.le _)

/-- At the first moment, dimension two is the critical dimension. -/
theorem first_moment_diverges {d T c C : ℝ} {F : ℝ → ℝ}
    (hd : 2 ≤ d) (hT : 0 < T) (hc : 0 < c) (hF : Measurable F)
    (hlo : ∀ t : ℝ, T < t → c * t ^ (-2/d) ≤ F t)
    (hhi : ∀ t : ℝ, T < t → F t ≤ C * t ^ (-2/d)) :
    ¬ IntegrableOn F (Ioi T) volume := by
  simpa using (mt (moment_integral_iff 1 (by linarith : 0 < d) hT hc hF hlo hhi).mp
    (show ¬ d*1 < 2 by linarith))

end GrossCrossings.Directional.AtomicTail
