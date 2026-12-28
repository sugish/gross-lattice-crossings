import GrossCrossings.Directional.TriangleOnsetCube
import GrossCrossings.Directional.TriangleOnsetKernel

/-! # Exact change from three squared lengths to normalized deficits -/

noncomputable section

namespace GrossCrossings.Directional.TriangleOnset

open MeasureTheory Set Filter
open scoped Topology

/-- Squared area of the parallelogram spanned by the first two vectors.
The three arguments are the squared lengths of those vectors and their difference. -/
def areaSq (u v w : ℝ) := u*v - (u+v-w)^2 / 4

/-- Height correction, extended by zero outside the positive Gram locus.
Here `B` is the squared cutoff, so the height test uses `B - a⁻¹`. -/
def height (B a : ℝ) := if 0 < a then max (B - a⁻¹) 0 / Real.sqrt a else 0

def raw (B : ℝ) := triple B (fun u v w => height B (areaSq u v w))

theorem area_deficits (B x y z : ℝ) :
    areaSq (B - B*x) (B - B*y) (B - B*z) = 3/4 * B^2 * shape x y z := by
  unfold areaSq shape
  ring

theorem height_eq {B d : ℝ} (hB : 0 < B) (hd : 1-d = 4/(3*B^3)) (r : ℝ) :
    height B (3/4*B^2*r) = 2 / Real.sqrt 3 * kernel d r := by
  have hpos : 0 < 1-d := by rw [hd]; positivity
  rcases le_or_gt r (1-d) with hr|hr
  · rw [kernel, max_eq_right (sub_nonpos.mpr hr), zero_div, mul_zero]
    unfold height
    split_ifs with h
    · have hle : B ≤ (3/4 * B^2 * r)⁻¹ := by
        rw [← one_div, le_div_iff₀ h]
        rw [hd, le_div_iff₀ (by positivity)] at hr
        linarith
      rw [max_eq_right (sub_nonpos.mpr hle), zero_div]
    · rfl
  have hr0 := hpos.trans hr
  have hs : Real.sqrt (3/4 * B^2 * r) = Real.sqrt 3 * B * Real.sqrt r / 2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_sq hB.le,
      show Real.sqrt 4 = 2 by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
    ring
  have he : B - (3/4*B^2*r)⁻¹ = B * (r - (1-d)) / r := by
    rw [hd]
    field_simp
  rw [height, if_pos (by positivity), he, hs,
    max_eq_left (div_nonneg (mul_nonneg hB.le (sub_nonneg.mpr hr.le)) hr0.le), kernel,
    max_eq_left (sub_nonneg.mpr hr.le), max_eq_left hr.le]
  field_simp

theorem reverse_scale {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ) :
    (∫ x in (0:ℝ)..B, f x) = B * ∫ x in (0:ℝ)..1, f (B - B*x) := by
  rw [intervalIntegral.integral_comp_sub_mul f hB.ne' B, smul_eq_mul,
    mul_one, sub_self, mul_zero, sub_zero, mul_inv_cancel_left₀ hB.ne']

theorem triple_reverse {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ → ℝ → ℝ) :
    triple B f = B^3 * triple 1 (fun x y z => f (B - B*x) (B - B*y) (B - B*z)) := by
  unfold triple
  simp_rw [reverse_scale hB]
  simp_rw [intervalIntegral.integral_const_mul]
  ring

theorem raw_eq {B d : ℝ} (hB : 0 < B) (hd : 1-d = 4/(3*B^3)) :
    raw B = B^3 * (2 / Real.sqrt 3) * triple 1 (fun x y z => kernel d (shape x y z)) := by
  rw [raw, triple_reverse hB]
  simp_rw [area_deficits, height_eq hB hd]
  unfold triple
  simp_rw [intervalIntegral.integral_const_mul]
  ring

end GrossCrossings.Directional.TriangleOnset

end
