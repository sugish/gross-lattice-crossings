import GrossCrossings.Directional.SignFiberClipped

/-!
# A lower bound for the tail at normalized shortest length two

Inside the strip |y| ≤ 1/(2√r), Bernoulli's inequality retains at least
three quarters of the maximal r-th power of the chord width. This gives a
lower bound of order r^(-3/2) without evaluating a beta integral.
-/

namespace GrossCrossings.Directional.SignFiberBeyondLower

open MeasureTheory Real Set SignFiberClipped
open scoped Real Interval

private theorem strip_width {r : ℕ} (hr : 3 < r) {y : ℝ}
    (hy : y ∈ Icc (-(1 / (2 * √(r : ℝ)))) (1 / (2 * √(r : ℝ)))) :
    (2 : ℝ) ^ r * (3 / 4) ≤ width y ^ r := by
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hh : (1 / (2 * √(r : ℝ))) ^ 2 = 1 / (4 * (r : ℝ)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hr₀.le]
    norm_num
  have hy' := sq_le_sq' hy.1 hy.2
  rw [hh, le_div_iff₀ (by positivity : 0 < 4 * (r : ℝ))] at hy'
  have hy₁ : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg y) hr₀.le]
  have hs : 1 - y ^ 2 ≤ √(1 - y ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy₁)]
  unfold width
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (3 : ℝ) / 4 ≤ 1 + (r : ℝ) * (-(y ^ 2)) := by nlinarith
    _ ≤ (1 + -(y ^ 2)) ^ r := one_add_mul_le_pow (by linarith) r
    _ ≤ (√(1 - y ^ 2)) ^ r := pow_le_pow_left₀ (sub_nonneg.mpr hy₁) hs r

/-- Absolute lower bound for the integral expression for the tail at two. -/
theorem tail_two_lower {r : ℕ} (hr : 3 < r) :
    6 / (π * ((r : ℝ) - 3) * √(r : ℝ)) ≤
      (∫ y in (-1 : ℝ)..1, width y ^ r) / (π * ((r : ℝ) - 3) * 2 ^ (r - 3)) := by
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hr₀ : 0 < (r : ℝ) := by linarith
  have hr₃ : 0 < (r : ℝ) - 3 := by linarith
  let b := 1 / (2 * √(r : ℝ))
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ 1 := by
    have hs : 1 ≤ √(r : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    exact (div_le_one (by positivity : 0 < 2 * √(r : ℝ))).mpr (by linarith)
  have hbb : -b ≤ b := by linarith
  have hc : Continuous (fun y => width y ^ r) := by
    unfold width
    fun_prop
  have hl : (∫ _y in -b..b, (2 : ℝ) ^ r * (3 / 4)) ≤
      ∫ y in (-1 : ℝ)..1, width y ^ r := by
    apply le_trans (intervalIntegral.integral_mono_on hbb intervalIntegrable_const
      (hc.intervalIntegrable _ _) (fun _ hy => strip_width hr hy))
    exact intervalIntegral.integral_mono_interval (neg_le_neg hb₁) hbb hb₁
      (Filter.Eventually.of_forall (fun y => by dsimp; unfold width; positivity))
      (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl
  refine le_trans ?_ (div_le_div_of_nonneg_right hl (by positivity))
  have hp : (2 : ℝ) ^ r = 2 ^ (r - 3) * 2 ^ (3 : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hr.le]
  unfold b
  rw [hp]
  exact le_of_eq (by field_simp; ring)

end GrossCrossings.Directional.SignFiberBeyondLower
