import GrossCrossings.Directional.TriangleOnsetLimit
import GrossCrossings.Directional.TriangleOnsetRaw
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Fourth-order appearance of a short triangle and a completion

The input here is the **explicit integral** in the three squared
lengths of a triangle. No volume asymptotic is assumed. The geometric
identification of this integral with the mean of unlabelled copies of
the triangle plus an independent line is a separate question.
-/

noncomputable section

namespace GrossCrossings.Directional.TriangleOnset

open MeasureTheory Set Filter
open scoped Topology
open scoped Real

theorem height_continuous {B : ℝ} (hB : 0 < B) : Continuous (height B) := by
  let d := 1 - 4/(3*B^3)
  have hd : 1-d = 4/(3*B^3) := sub_sub_cancel _ _
  have hd' : d < 1 := sub_pos.mp (by rw [hd]; positivity)
  have he : height B = fun a => 2 / Real.sqrt 3 * kernel d (a / (3/4*B^2)) := by
    funext a
    rw [← height_eq hB hd, mul_div_cancel₀ a (by positivity : 3/4*B^2 ≠ 0)]
  rw [he]
  exact continuous_const.mul ((kernel_continuous hd').comp (continuous_id.div_const _))

/-- The unnormalized integral on the positive Gram locus. This also
checks the use of iterated integrals and extension by zero in `raw`. -/
theorem raw_setIntegral {B : ℝ} (hB : 0 < B) :
    raw B = ∫ p in cube B ∩ {p | 0 < uncurried areaSq p},
      max (B - (uncurried areaSq p)⁻¹) 0 / Real.sqrt (uncurried areaSq p) := by
  have ha : Continuous (uncurried areaSq) := by unfold uncurried areaSq; fun_prop
  have hf : Continuous (uncurried (fun u v w => height B (areaSq u v w))) :=
    (height_continuous hB).comp ha
  have hs : MeasurableSet {p | 0 < uncurried areaSq p} :=
    (isOpen_lt continuous_const ha).measurableSet
  rw [raw, triple_eq hB.le hf, ← setIntegral_indicator hs]
  apply setIntegral_congr_fun (compact_cube B).measurableSet
  intro p _
  by_cases h : 0 < uncurried areaSq p
  · rw [Set.indicator_of_mem (show p ∈ {p | 0 < uncurried areaSq p} from h)]
    exact if_pos h
  · rw [Set.indicator_of_notMem (show p ∉ {p | 0 < uncurried areaSq p} from h)]
    exact if_neg h

theorem coefficient_pos : 0 < Real.sqrt 3 * π / (riemannZeta 3).re := by
  have h3 : 0 < (riemannZeta 3).re := by
    simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
  positivity

/-- The original squared-length integral including the factor for the
twelve ordered choices of an acute pair and a positive completion. -/
def mass (b : ℝ) : ℝ :=
  π^3 / (12 * (riemannZeta 2).re * (riemannZeta 3).re) * raw (b^2)

/-- Radius specified by log-volume relative to the triangular endpoint. -/
def radius (t : ℝ) := Real.exp ((Real.log (4/3) + 2*t)/6)

theorem radius_pos (t : ℝ) : 0 < radius t := Real.exp_pos _

theorem radius_power (t : ℝ) : (radius t ^ 2)^3 = 4/3 * Real.exp (2*t) := by
  rw [← pow_mul, radius, ← Real.exp_nat_mul]
  norm_num
  rw [show 6 * ((Real.log (4/3) + 2*t)/6) = Real.log (4/3) + 2*t by ring,
    Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 4/3)]

theorem radius_log (t : ℝ) : Real.log (Real.sqrt 3 * radius t^3 / 2) = t := by
  have hr := radius_pos t
  have he : (Real.sqrt 3 * radius t^3 / 2)^2 = Real.exp t ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      show (radius t ^ 3)^2 = (radius t^2)^3 by ring, radius_power, two_mul,
      Real.exp_add]
    ring
  have hx : Real.sqrt 3 * radius t ^ 3 / 2 = Real.exp t := by
    nlinarith [Real.exp_pos t, show 0 < Real.sqrt 3 * radius t^3 / 2 by positivity]
  rw [hx, Real.log_exp]

theorem mass_eq (t : ℝ) :
    mass (radius t) = (π / (2 * (riemannZeta 3).re) * (4/3 * Real.exp (2*t)) *
      (2 / Real.sqrt 3)) * normalized (deficit t) := by
  have hz : riemannZeta 2 = ((π^2 / 6 : ℝ) : ℂ) := by simp [riemannZeta_two]
  have hd : 1 - deficit t = 4 / (3 * (radius t ^ 2)^3) := by
    rw [deficit, sub_sub_cancel, radius_power, neg_mul, Real.exp_neg]
    field_simp
  have hc : π^3 / (12 * (riemannZeta 2).re * (riemannZeta 3).re) =
      π / (2 * (riemannZeta 3).re) := by
    rw [hz, Complex.ofReal_re]
    have hp := Real.pi_pos
    have h3 : 0 < (riemannZeta 3).re := by
      simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
    field_simp
    ring
  rw [mass, hc, raw_eq (sq_pos_of_pos (radius_pos t)) hd, radius_power, normalized]
  ring

theorem mass_zero {t : ℝ} (ht : t ≤ 0) : mass (radius t) = 0 := by
  have hd : deficit t ≤ 0 := sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by linarith))
  have h : normalized (deficit t) = 0 := by
    unfold normalized triple
    have h0 (x y z : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
        (hz : z ∈ Icc (0:ℝ) 1) : kernel (deficit t) (shape x y z) = 0 := by
      have hs : 0 ≤ x+y+z := by linarith [hx.1, hy.1, hz.1]
      have hu : x+y+z ≤ 3 := by linarith [hx.2, hy.2, hz.2]
      have he : shape x y z ≤ 1 := by
        unfold shape
        nlinarith [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (y-z),
          mul_nonneg hs (sub_nonneg.mpr hu)]
      rw [kernel, max_eq_right (by linarith : shape x y z - (1-deficit t) ≤ 0), zero_div]
    have he : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
        kernel (deficit t) (shape x y z)) =
        (∫ _ in (0:ℝ)..1, ∫ _ in (0:ℝ)..1, ∫ _ in (0:ℝ)..1, (0:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      apply intervalIntegral.integral_congr
      intro y hy
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le zero_le_one] at hx hy hz
      exact h0 x y z hx hy hz
    rw [he]
    simp
  rw [mass_eq, h, mul_zero]

/-- The one-sided limit of the integral divided by the fourth power
of the log-volume excess, with its exact positive coefficient. -/
theorem fourth_order :
    Tendsto (fun t => mass (radius t) / t^4) (𝓝[>] 0)
      (𝓝 (Real.sqrt 3 * π / (riemannZeta 3).re)) := by
  let c := fun t : ℝ => π / (2 * (riemannZeta 3).re) * (4/3 * Real.exp (2*t)) *
      (2 / Real.sqrt 3)
  have hc : Continuous c := by unfold c; fun_prop
  have hi := ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (hc.tendsto 0))).mul scaled_limit
  have h3 : 0 < (riemannZeta 3).re := by
    simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
  have e : c 0 * (9/4) = Real.sqrt 3 * π / (riemannZeta 3).re := by
    simp only [c, mul_zero, Real.exp_zero]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [e] at hi
  apply hi.congr'
  apply Eventually.of_forall
  intro t
  simp only [c, mass_eq, mul_div_assoc]

end GrossCrossings.Directional.TriangleOnset

end
