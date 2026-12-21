import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The limiting density of the normalized shortest length

These identities concern the proposed density on [0, 2]. The probabilistic
argument identifying it as a limiting law is separate.
-/

namespace GrossCrossings.Directional.SignFiberProfile

open Real

/-- The density on the interval [0, 2]. -/
noncomputable def density (z : ℝ) : ℝ := 2 / π * z ^ 2 * √(1 - z ^ 2 / 4)

theorem density_nonneg (z : ℝ) : 0 ≤ density z := by
  unfold density
  positivity

private theorem integral_moment (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ π / 2) :
    (∫ z in (0 : ℝ)..2 * sin b, z ^ n * density z) =
      (16 * 2 ^ n / π) * ((∫ t in (0 : ℝ)..b, sin t ^ (n + 2)) -
        (∫ t in (0 : ℝ)..b, sin t ^ (n + 4))) := by
  have h : Continuous (fun z : ℝ => z ^ n * density z) := by
    unfold density
    fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := b) (f := fun t => 2 * sin t) (f' := fun t => 2 * cos t)
    (fun t _ => (hasDerivAt_sin t).const_mul 2) (by fun_prop) h
  simp only [sin_zero, mul_zero, Function.comp_apply] at hsub
  have hi (k : ℕ) : IntervalIntegrable (fun t => sin t ^ k) MeasureTheory.volume 0 b :=
    (continuous_sin.pow k).intervalIntegrable _ _
  rw [← hsub, ← intervalIntegral.integral_sub (hi (n + 2)) (hi (n + 4)),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hb] at ht
  have hc : 0 ≤ cos t :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2.trans hb'⟩
  have he : 1 - (2 * sin t) ^ 2 / 4 = cos t ^ 2 := by
    linarith [sin_sq_add_cos_sq t]
  dsimp only [density]
  rw [he, sqrt_sq hc]
  simp only [mul_pow, pow_add]
  have hc2 : cos t ^ 2 = 1 - sin t ^ 2 := by linarith [sin_sq_add_cos_sq t]
  field_simp
  ring_nf
  rw [hc2]
  ring

/-- The integrated density at the angular parameter z = 2 sin b. -/
theorem integral_angle {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ π / 2) :
    (∫ z in (0 : ℝ)..2 * sin b, density z) =
      2 / π * (b - sin b * cos b + 2 * sin b ^ 3 * cos b) := by
  have h := integral_moment 0 hb hb'
  simp only [pow_zero, one_mul, mul_one] at h
  rw [h, integral_sin_pow (a := 0) (b := b) 2, integral_sin_sq]
  norm_num
  ring

/-- The cumulative distribution for the original length coordinate. -/
theorem cdf {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2) :
    (∫ x in (0 : ℝ)..z, density x) =
      2 / π * (arcsin (z / 2) - z / 2 * (1 - z ^ 2 / 2) * √(1 - z ^ 2 / 4)) := by
  have h := integral_angle (b := arcsin (z / 2))
    (arcsin_nonneg.mpr (by positivity)) (arcsin_le_pi_div_two _)
  rw [sin_arcsin (by linarith) (by linarith), cos_arcsin,
    show 2 * (z / 2) = z by ring, show (z / 2) ^ 2 = z ^ 2 / 4 by ring] at h
  rw [h]
  ring

/-- Normalization. -/
theorem integral_density : (∫ z in (0 : ℝ)..2, density z) = 1 := by
  have h := integral_angle (b := π / 2) (by positivity) le_rfl
  rw [sin_pi_div_two, cos_pi_div_two, mul_one] at h
  rw [h]
  field_simp
  ring

/-- The second moment. -/
theorem second_moment : (∫ z in (0 : ℝ)..2, z ^ 2 * density z) = 2 := by
  have h := integral_moment 2 (b := π / 2) (by positivity) le_rfl
  rw [sin_pi_div_two, mul_one] at h
  rw [h, integral_sin_pow (a := 0) (b := π / 2) 4,
    integral_sin_pow (a := 0) (b := π / 2) 2, integral_sin_sq]
  norm_num
  field_simp
  ring

end GrossCrossings.Directional.SignFiberProfile
