import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hyperbolic area along circular arcs

For an arc of diameter c, integrating the hyperbolic density vertically
leaves the kernel 1 / √(t(c-t)).  The primitive is continuous even when
the interval reaches either endpoint of the diameter.  In particular
the strip formula includes the limiting case r = 1/4.
-/

open Real MeasureTheory

namespace GrossCrossings.Directional.MarkedRegion

private theorem arc_deriv {a b c t : ℝ} (ha : 0 ≤ a) (hb : b ≤ c)
    (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun x : ℝ => 2 * arcsin √(x / c))
      (1 / √(t * (c - t))) t := by
  have ht0 := ha.trans_lt ht.1
  have htc := ht.2.trans_le hb
  have hc := ht0.trans htc
  have h0 := div_pos ht0 hc
  have h1 : √(t / c) < 1 :=
    (Real.sqrt_lt h0.le (by norm_num)).mpr (by simpa using (div_lt_one hc).mpr htc)
  have h2 : √(t / c) ≠ -1 := by linarith [Real.sqrt_nonneg (t / c)]
  have hs := ((hasDerivAt_id' t).div_const c).sqrt h0.ne'
  have hd := ((Real.hasDerivAt_arcsin h2 h1.ne).comp t hs).const_mul 2
  have hrad : √(t * (c - t)) = c * (√(1 - √(t / c) ^ 2) * √(t / c)) := by
    rw [Real.sq_sqrt h0.le]
    calc
      _ = √(c ^ 2 * ((1 - t / c) * (t / c))) := by
        congr 1
        field_simp
      _ = _ := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le,
          Real.sqrt_mul (sub_nonneg.mpr ((div_lt_one hc).mpr htc).le)]
  rw [show 1 / √(t * (c - t)) =
      2 * (1 / √(1 - √(t / c) ^ 2) * (1 / c / (2 * √(t / c)))) by
    rw [hrad]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring]
  exact hd

private theorem arc_continuous {a b c : ℝ} :
    ContinuousOn (fun t : ℝ => 2 * arcsin √(t / c)) (Set.Icc a b) :=
  (continuous_const.mul (continuous_id.div_const c).sqrt.arcsin).continuousOn

/-- Integrability allows either or both endpoints of the diameter. -/
theorem area_integrable {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ c) :
    IntervalIntegrable (fun t : ℝ => 1 / √(t * (c - t))) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  exact intervalIntegral.integrableOn_deriv_of_nonneg arc_continuous
    (fun _ ht => arc_deriv ha hb ht) (fun _ _ => by positivity)

/-- Exact area above any subarc, in coordinates measured from the left endpoint. -/
theorem interval_area_eq {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ c) :
    (∫ t : ℝ in a..b, 1 / √(t * (c - t))) =
      2 * arcsin √(b / c) - 2 * arcsin √(a / c) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab arc_continuous
    (fun _ ht => arc_deriv ha hb ht) (area_integrable ha hab hb)

/-- Area for the two symmetric half-strips of a marked lattice. -/
theorem area_eq {r : ℝ} (hr : 1 / 4 ≤ r) :
    2 * (∫ t : ℝ in (0 : ℝ)..(1 / 2), 1 / √(t * (2 * r - t))) =
      4 * arcsin √(1 / (4 * r)) := by
  rw [interval_area_eq le_rfl (by norm_num) (by linarith)]
  have he : (1 / 2 : ℝ) / (2 * r) = 1 / (4 * r) := by
    rw [div_div]
    ring
  rw [he, zero_div, Real.sqrt_zero, Real.arcsin_zero]
  ring

end GrossCrossings.Directional.MarkedRegion
