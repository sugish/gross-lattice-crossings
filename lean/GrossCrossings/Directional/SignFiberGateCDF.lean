import GrossCrossings.Directional.SignFiberShape
import GrossCrossings.Directional.SignFiberCDF

/-!
# Uniform errors for the geometric conditional law

The CDF takes values in the unit interval by SignFiberShape.F_mem.
Its density controls additive changes of the cutoff. Its compact
support also gives a bound for multiplicative changes on the whole
nonnegative half-line.
-/

namespace GrossCrossings.Directional.SignFiberGateCDF

open MeasureTheory Real SignFiberClipped SignFiberProfile SignFiberCDF

noncomputable section

variable {a b A B L ε : ℝ}

/-- The square root vanishes beyond the support. -/
theorem density_le (x : ℝ) : density x ≤ 8 / π := by
  unfold density
  by_cases hx : x ^ 2 ≤ 4
  · have hs : √(1 - x ^ 2 / 4) ≤ 1 :=
      Real.sqrt_le_one.mpr (sub_le_self _ (by positivity))
    refine (mul_le_of_le_one_right (by positivity) hs).trans ?_
    exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 / π)).trans_eq (by ring)
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith : 1 - x ^ 2 / 4 ≤ 0), mul_zero]
    positivity

/-- Uniform in the cutoff, including both endpoints of the support. -/
theorem F_lipschitz (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |F a - F b| ≤ 8 / π * |a - b| := by
  have hc : Continuous density := by unfold density; fun_prop
  rw [F_eq_integral ha, F_eq_integral hb,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 b (μ := volume)) (hc.intervalIntegrable b a),
    add_sub_cancel_left, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x _
  rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg x)]
  exact density_le x

/-- A relative perturbation near a dyadic endpoint costs uniformly
little even for arbitrarily large cutoffs. -/
theorem F_dilation (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    |F ((1 + ε) * a) - F a| ≤ 16 / π * ε := by
  rcases le_total 2 a with h | h
  · have hm : 2 ≤ (1 + ε) * a := h.trans (le_mul_of_one_le_left ha (by linarith))
    rw [F_of_two_le hm, F_of_two_le h, sub_self, abs_zero]
    positivity
  · refine (F_lipschitz (by positivity : 0 ≤ (1 + ε) * a) ha).trans ?_
    rw [add_mul, one_mul, add_sub_cancel_left, abs_of_nonneg (mul_nonneg hε ha)]
    calc
      _ ≤ 8 / π * (ε * 2) := by gcongr
      _ = _ := by ring

/-- A near-unit denominator is positive. -/
theorem denominator_pos (hε' : ε ≤ 1 / 2) (hB : |B - 1| ≤ ε) : 0 < B := by
  linarith [(abs_le.mp hB).1]

/-- Normalize two estimates on a common scale. -/
theorem conditional (ha : 0 ≤ a) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hA : |A - F a| ≤ ε) (hB : |B - 1| ≤ ε) :
    |A / B - F a| ≤ 4 * ε := by
  have hpos := denominator_pos hε' hB
  have hhalf : 1 / 2 ≤ B := by linarith [(abs_le.mp hB).1]
  have hf := SignFiberShape.F_mem ha
  have hsmall : |F a * (B - 1)| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hf.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hf.2).trans hB
  have he : A / B - F a = ((A - F a) - F a * (B - 1)) / B := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  refine (abs_sub _ _).trans ((add_le_add hA hsmall).trans ?_)
  nlinarith

/-- The numerator and denominator may first have been divided by
a common positive reference mass L. -/
theorem conditional_scaled (ha : 0 ≤ a) (hL : 0 < L) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 2) (hA : |A / L - F a| ≤ ε) (hB : |B / L - 1| ≤ ε) :
    |A / B - F a| ≤ 4 * ε := by
  have h := conditional ha hε hε' hA hB
  rwa [div_div_div_cancel_right₀ hL.ne'] at h

end

end GrossCrossings.Directional.SignFiberGateCDF
