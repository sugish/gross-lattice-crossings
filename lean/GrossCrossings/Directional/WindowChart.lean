import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Completing the Gram matrix at the cubic lattice

The determinant-one equation determines the third squared length in
ordinary Gram coordinates. In scaled log lengths and scaled cosines the
same equation has exact slope -1 in each free length. We bound the
deviation from the limiting quadratic graph on the angular unit cube.
-/

namespace GrossCrossings.Directional.WindowChart

open Matrix
noncomputable section

/-- Raw Gram coordinates. The leading principal minor is nonzero throughout
a neighborhood of the identity and on the positive definite cone. -/
theorem complete_diagonal (a b c r s t : ℝ) (h : a * b - r ^ 2 ≠ 0) :
    (!![a, r, s; r, b, t; s, t, c] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 ↔
      c = (1 + a * t ^ 2 + b * s ^ 2 - 2 * r * s * t) / (a * b - r ^ 2) := by
  rw [eq_div_iff h]
  simp only [det_fin_three, Matrix.of_apply, Matrix.cons_val]
  constructor <;> intro H <;> linarith only [H]

/-- The correlation entries are t times the three scaled cosines. -/
def corr (t u v w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, t*u, t*v; t*u, 1, t*w; t*v, t*w, 1]

theorem corr_det (t u v w : ℝ) :
    (corr t u v w).det =
      1 + t ^ 2 * (-(u ^ 2 + v ^ 2 + w ^ 2) + 2 * t * (u * v * w)) := by
  simp only [corr, det_fin_three, Matrix.of_apply, Matrix.cons_val]
  ring

/-- The change of angular coordinates completing the square in w. -/
theorem corr_square (t u v w : ℝ) :
    (corr t u v w).det =
      (1 - (t*u) ^ 2) * (1 - (t*v) ^ 2) - (t*w - (t*u)*(t*v)) ^ 2 := by
  rw [corr_det]
  ring

/-- When h is three times the log radius, the lengths have this diagonal. -/
def lengths (h x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![Real.exp (h*(1/3-x)), Real.exp (h*(1/3-y)), Real.exp (h*(1/3-z))]

theorem lengths_det (h x y z : ℝ) :
    (lengths h x y z).det = Real.exp (h * (1-x-y-z)) := by
  simp only [lengths, det_diagonal, Fin.prod_univ_three, Matrix.cons_val, ← Real.exp_add]
  congr 1
  ring

/-- Exact completion for any correlation matrix of positive determinant. -/
theorem log_completion (h x y z : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (hh : 0 < h) (hC : 0 < C.det) :
    (lengths h x y z * C * lengths h x y z).det = 1 ↔
      z = 1 - x - y + Real.log C.det / (2*h) := by
  rw [det_mul, det_mul, lengths_det, add_comm (1 - x - y), ← sub_eq_iff_eq_add,
    eq_div_iff (by positivity)]
  have he : 0 < Real.exp (h * (1-x-y-z)) := Real.exp_pos _
  have hl := Real.log_injOn_pos (mul_pos (mul_pos he hC) he) (show (0:ℝ) < 1 by norm_num)
  rw [← (Iff.intro hl (congrArg Real.log)), Real.log_mul (mul_pos he hC).ne' he.ne',
    Real.log_mul he.ne' hC.ne',
    Real.log_exp, Real.log_one]
  constructor <;> intro H <;> linarith only [H]

private theorem log_error (d : ℝ) (hd : 1/2 ≤ d) :
    |Real.log d - (d - 1)| ≤ 2 * (d - 1)^2 := by
  have hp : 0 < d := by linarith
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.one_sub_inv_le_log_of_pos hp
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  have he : d - 1 - (1 - d⁻¹) = (d - 1)^2 / d := by
    field_simp
  have hq : (d - 1)^2 / d ≤ 2 * (d - 1)^2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (d - 1))]
  linarith only [he, hl, hq]

private theorem scalar_error (t q p : ℝ) (ht : 0 < t) (ht' : t ≤ 1/4)
    (hq : |q| ≤ 3) (hp : |p| ≤ 1) :
    let d := 1 + t ^ 2 * (-q + 2 * t * p)
    1/2 ≤ d ∧ |Real.log d / t ^ 2 + q| ≤ 10 * t := by
  let d := 1 + t ^ 2 * (-q + 2 * t * p)
  have htp : |2 * t * p| ≤ 2 * t := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * t)]
    exact mul_le_of_le_one_right (by positivity) hp
  have hy : |-q + 2 * t * p| ≤ 4 := by
    have ha := abs_add_le (-q) (2 * t * p)
    rw [abs_neg] at ha
    linarith only [ha, hq, htp, ht']
  have he : d - 1 = t ^ 2 * (-q + 2 * t * p) := by unfold d; ring
  have hb : |d - 1| ≤ t ^ 2 * 4 := by
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
  have hd : 1/2 ≤ d := by nlinarith only [(abs_le.mp hb).1, ht', ht]
  refine ⟨hd, ?_⟩
  have hlog : |(Real.log d - (d - 1)) / t ^ 2| ≤ 8 * t := by
    rw [abs_div, abs_of_nonneg (sq_nonneg t), div_le_iff₀ (by positivity)]
    refine (log_error d hd).trans ?_
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq
    nlinarith only [hsq, mul_le_mul_of_nonneg_right ht' (pow_nonneg ht.le 3)]
  have hid : Real.log d / t ^ 2 + q = (Real.log d - (d - 1)) / t ^ 2 + 2 * t * p := by
    rw [he]
    field_simp
    ring
  change |Real.log d / t ^ 2 + q| ≤ 10 * t
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith only [hlog, htp])

/-- A quantitative version of the chart equation on the angular unit cube.
The exact linear coordinates x,y have no size restrictions. -/
theorem graph_bound (h x y z u v w : ℝ) (hh : 0 < h) (hs : h ≤ 1/32)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (hd : (lengths h x y z * corr (Real.sqrt (2*h)) u v w * lengths h x y z).det = 1) :
    |z - (1 - x - y - (u ^ 2 + v ^ 2 + w ^ 2))| ≤ 10 * Real.sqrt (2*h) := by
  let t := Real.sqrt (2*h)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = 2*h := Real.sq_sqrt (by positivity)
  have ht' : t ≤ 1/4 := by nlinarith only [ht, ht2, hs]
  have hsquare (a : ℝ) (ha : |a| ≤ 1) : a ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hq : |u ^ 2 + v ^ 2 + w ^ 2| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [hsquare u hu, hsquare v hv, hsquare w hw]
  have hp : |u*v*w| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_one₀ (mul_le_one₀ hu (abs_nonneg _) hv) (abs_nonneg _) hw
  obtain ⟨hl, he⟩ := scalar_error t _ _ ht ht' hq hp
  rw [← corr_det] at hl he
  rw [ht2] at he
  have eq := (log_completion h x y z _ hh (show 0 < (corr t u v w).det by linarith)).mp hd
  rw [eq, show 1 - x - y + Real.log (corr t u v w).det / (2*h) -
      (1 - x - y - (u ^ 2 + v ^ 2 + w ^ 2)) =
      Real.log (corr t u v w).det / (2*h) + (u ^ 2 + v ^ 2 + w ^ 2) by ring]
  exact he

end
end GrossCrossings.Directional.WindowChart
