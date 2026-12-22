import GrossCrossings.Directional.SignFiberBeyond
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The leading constant at normalized shortest length two

Rescale the height coordinate by √r. The r-th power of the half-width
then converges to a Gaussian on the real line, which also dominates the
integrands at every positive order. This treats even and odd r together.
-/

namespace GrossCrossings.Directional.SignFiberEdgeConstant
open Real Filter Topology MeasureTheory Set SignFiberClipped SignFiberBeyond
open scoped Real Interval

private noncomputable def cap (r : ℕ) (t : ℝ) : ℝ :=
  (√(1 - t ^ 2 / (r : ℝ))) ^ r

private theorem cap_limit (t : ℝ) :
    Tendsto (fun r => cap r t) atTop (𝓝 (exp (-(1/2 : ℝ) * t ^ 2))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-(t ^ 2))).sqrt
  have heq : √(exp (-(t ^ 2))) = exp (-(1/2 : ℝ) * t ^ 2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [sq (exp _), ← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  refine h.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (t ^ 2 + 1)] with r hr
  have hr' : (0 : ℝ) < r := by nlinarith
  have hy : 0 ≤ 1 - t ^ 2 / (r : ℝ) :=
    sub_nonneg.mpr ((div_le_one hr').mpr (by linarith))
  unfold cap
  rw [neg_div, ← sub_eq_add_neg]
  apply (Real.sqrt_eq_iff_eq_sq (pow_nonneg hy _) (by positivity)).mpr
  rw [pow_right_comm, Real.sq_sqrt hy]

private theorem cap_bound {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    ‖cap r t‖ ≤ exp (-(1/2 : ℝ) * t ^ 2) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hs : √(1 - t ^ 2 / (r : ℝ)) ≤ exp (-(t ^ 2) / (2 * (r : ℝ))) := by
    refine Real.sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
    rw [sq (exp _), ← Real.exp_add]
    exact le_trans (by field_simp; linarith) (Real.add_one_le_exp _)
  unfold cap
  rw [Real.norm_of_nonneg (by positivity)]
  apply le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs r)
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  field_simp

private theorem cap_integral :
    Tendsto (fun r => ∫ t, cap r t) atTop (𝓝 (√(π / (1/2 : ℝ)))) := by
  rw [← integral_gaussian]
  apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => exp (-(1/2 : ℝ) * t ^ 2))
  · refine Eventually.of_forall fun r => Continuous.aestronglyMeasurable ?_
    unfold cap
    fun_prop
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact Eventually.of_forall (cap_bound hr)
  · exact integrable_exp_neg_mul_sq (by norm_num)
  · exact Eventually.of_forall cap_limit

private theorem rescale {r : ℕ} (hr : 0 < r) :
    √(r : ℝ) * (∫ y in (-1 : ℝ)..1, width y ^ r) =
      2 ^ r * (∫ t, cap r t) := by
  let φ : ℝ → ℝ := fun y => (√(1 - y ^ 2)) ^ r
  have he : cap r = fun t => φ (t / √(r : ℝ)) := by
    funext t
    simp only [cap, φ, div_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  have hi : (∫ t, cap r t) = √(r : ℝ) * (∫ y in (-1 : ℝ)..1, φ y) := by
    rw [he, Measure.integral_comp_div φ, abs_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have h : 1 - y ^ 2 ≤ 0 := by
      by_contra! hp
      exact hy ⟨by nlinarith, by nlinarith⟩
    simp [φ, Real.sqrt_eq_zero_of_nonpos h, zero_pow hr.ne']
  rw [hi]
  simp only [width, mul_pow, intervalIntegral.integral_const_mul, φ]
  ring

private theorem ratio_limit :
    Tendsto (fun r : ℕ => (r : ℝ) / ((r : ℝ) - 3)) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℕ => (3 : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := (h.const_sub 1).inv₀ (by norm_num)
  rw [sub_zero, inv_one] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with r hr
  have hr' : (3 : ℝ) < r := by exact_mod_cast (show 3 < r by omega)
  have hp : (0 : ℝ) < r := by linarith
  rw [show (1 : ℝ) - 3 / r = ((r : ℝ) - 3) / r by field_simp, inv_div]

/-- The unnormalized chord integral above two, rescaled by r√r. -/
theorem edge_constant :
    Tendsto (fun r : ℕ => (r : ℝ) * √(r : ℝ) *
      ((r : ℝ) / ((r : ℝ) - 3) - K r 2)) atTop (𝓝 (8 * √(2 / π))) := by
  have h := (ratio_limit.mul cap_integral).const_mul (8 / π)
  have hc : (8 / π) * (1 * √(π / (1/2 : ℝ))) = 8 * √(2 / π) := by
    have ht : √(π / (1/2 : ℝ)) = π * √(2 / π) := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [ht]
    field_simp
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with r hr
  have hr₃ : 3 < r := by omega
  have hd : 0 < (r : ℝ) - 3 := by
    have : (3 : ℝ) < r := by exact_mod_cast hr₃
    linarith
  have hi := rescale (r := r) (by omega)
  have hp : (2 : ℝ) ^ r = 2 ^ (r - 3) * 2 ^ (3 : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hr₃.le]
  rw [hp] at hi
  rw [K_tail_integral hr₃ le_rfl, mul_assoc (r : ℝ), ← mul_div_assoc, hi]
  field_simp
  ring

end GrossCrossings.Directional.SignFiberEdgeConstant
