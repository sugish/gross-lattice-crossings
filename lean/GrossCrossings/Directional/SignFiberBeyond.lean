import GrossCrossings.Directional.SignFiberClipped

/-!
# The tail beyond the longest chord

For a cutoff at least two, all disk chords are shorter than or equal
to the cutoff. The remaining mass separates into a width integral and
a power of the cutoff. Its logarithmic excess has an exact exponential
tail at every integer order above three.
-/

namespace GrossCrossings.Directional.SignFiberBeyond

open MeasureTheory Real SignFiberClipped SignFiberSection
open scoped Real Interval

private theorem clipped_large {r : ℕ} (hr : 3 < r) {a : ℝ} (ha : 2 ≤ a) (y : ℝ) :
    clippedSection r a (width y) =
      width y ^ 3 * ((r : ℝ) / (3 * ((r : ℝ) - 3))) -
      width y ^ r / (((r : ℝ) - 3) * a ^ (r - 3)) := by
  have hw : width y ≤ a := by
    unfold width
    have hs : √(1 - y ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg y])
    linarith
  have ha' : 0 < a := by linarith
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hd : 0 < (r : ℝ) - 3 := by linarith
  have e := section_error hr ha'.le (show 0 ≤ width y by unfold width; positivity)
  have pow : a ^ r = a ^ (r - 3) * a ^ 3 := by
    rw [← pow_add, Nat.sub_add_cancel hr.le]
  rw [min_eq_right hw, pow] at e
  rw [sub_eq_iff_eq_add.mp e]
  field_simp
  ring

/-- The exact omitted mass for every cutoff beyond the disk diameter. -/
theorem K_tail_integral {r : ℕ} (hr : 3 < r) {a : ℝ} (ha : 2 ≤ a) :
    (r : ℝ) / ((r : ℝ) - 3) - K r a =
      (∫ y in (-1 : ℝ)..1, width y ^ r) / (π * ((r : ℝ) - 3) * a ^ (r - 3)) := by
  have ha' : 0 < a := by linarith
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hd : 0 < (r : ℝ) - 3 := by linarith
  have hc : Continuous (fun y => width y ^ 3 * ((r : ℝ) / (3 * ((r : ℝ) - 3)))) := by
    unfold width
    fun_prop
  have ht : Continuous (fun y => width y ^ r / (((r : ℝ) - 3) * a ^ (r - 3))) := by
    unfold width
    fun_prop
  unfold K
  simp only [clipped_large hr ha]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (ht.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    show (∫ y in (-1 : ℝ)..1, width y ^ 3) = 3 * π from integral_width_cube]
  field_simp
  ring

/-- In particular the tail at diameter two has positive mass. -/
theorem K_tail_pos {r : ℕ} (hr : 3 < r) {a : ℝ} (ha : 2 ≤ a) :
    0 < (r : ℝ) / ((r : ℝ) - 3) - K r a := by
  rw [K_tail_integral hr ha]
  have ha' : 0 < a := by linarith
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hd : 0 < (r : ℝ) - 3 := by linarith
  refine div_pos ?_ (by positivity)
  apply intervalIntegral.integral_pos (by norm_num)
  · unfold width
    fun_prop
  · intro y _
    unfold width
    positivity
  · refine ⟨0, by norm_num [Set.mem_Icc], ?_⟩
    simp [width]

/-- Beyond diameter two the survival function is exactly a power law. -/
theorem K_tail_scale {r : ℕ} (hr : 3 < r) {a : ℝ} (ha : 2 ≤ a) :
    (r : ℝ) / ((r : ℝ) - 3) - K r a =
      (2 / a) ^ (r - 3) * ((r : ℝ) / ((r : ℝ) - 3) - K r 2) := by
  have ha' : 0 < a := by linarith
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hd : 0 < (r : ℝ) - 3 := by linarith
  rw [K_tail_integral hr ha, K_tail_integral hr le_rfl, div_pow]
  field_simp

/-- On the rescaled logarithmic axis the tail factor is exp(-t). -/
theorem K_tail_exp {r : ℕ} (hr : 3 < r) {t : ℝ} (ht : 0 ≤ t) :
    (r : ℝ) / ((r : ℝ) - 3) - K r (2 * exp (t / ((r : ℝ) - 3))) =
      exp (-t) * ((r : ℝ) / ((r : ℝ) - 3) - K r 2) := by
  have hr' : (3 : ℝ) < r := by exact_mod_cast hr
  have hd : 0 < (r : ℝ) - 3 := by linarith
  have he := Real.one_le_exp_iff.mpr (div_nonneg ht hd.le)
  rw [K_tail_scale hr (by linarith : 2 ≤ 2 * exp (t / ((r : ℝ) - 3)))]
  congr 1
  rw [show 2 / (2 * exp (t / ((r : ℝ) - 3))) = exp (-(t / ((r : ℝ) - 3))) by
    rw [Real.exp_neg]
    field_simp, ← Real.exp_nat_mul, Nat.cast_sub hr.le]
  norm_num
  field_simp

/-- Conditional survival above diameter two for the integrated sections. -/
theorem K_tail_ratio {r : ℕ} (hr : 3 < r) {t : ℝ} (ht : 0 ≤ t) :
    ((r : ℝ) / ((r : ℝ) - 3) - K r (2 * exp (t / ((r : ℝ) - 3)))) /
      ((r : ℝ) / ((r : ℝ) - 3) - K r 2) = exp (-t) := by
  rw [K_tail_exp hr ht, mul_div_cancel_right₀ _ (K_tail_pos hr le_rfl).ne']

end GrossCrossings.Directional.SignFiberBeyond
