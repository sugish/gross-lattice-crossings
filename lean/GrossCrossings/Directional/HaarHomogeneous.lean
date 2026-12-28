import GrossCrossings.Directional.HaarChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Homogeneity of the first-column coordinates

Positive dilations preserve the sign correction in the transverse factor.
The coordinate row is unchanged when a frame is normalized. Its first
column and transverse frame are normalized in their respective dimensions.
-/

namespace GrossCrossings.Directional.HaarHomogeneous

open WindowBasis HaarGroup HaarCone HaarChart

variable {n : ℕ} [NeZero n]

/-- This holds for either sign of the leading entry, and also at zero. -/
theorem scale_mul {r : ℝ} (hr : 0 < r) (a : ℝ) (i : Fin n) :
    scale (r * a) i = r ^ (-(n : ℝ)⁻¹) * scale a i := by
  rw [scale, scale, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg a),
    mul_div_mul_left _ _ hr.ne', mul_assoc]

private theorem exponents {t : ℝ} (ht : 0 < t) (n : ℕ) [NeZero n] :
    (t ^ (-((↑(n + 1) : ℝ))⁻¹)) ^ (-(n : ℝ)⁻¹) * t ^ (-(n : ℝ)⁻¹) =
      t ^ (-((↑(n + 1) : ℝ))⁻¹) := by
  rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
  congr 1
  push_cast
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem fibre_zero (x : E (n + 1)) (u : ℝ) (y : E n) :
    fibre x u y 0 = x 0 * u := by simp [fibre]

private theorem fibre_succ (x : E (n + 1)) (u : ℝ) (y : E n) (i : Fin n) :
    fibre x u y i.succ = x i.succ * u + scale (x 0) i * y i := by simp [fibre]

theorem fibre_smul {r q : ℝ} (hr : 0 < r) (hq : r ^ (-(n : ℝ)⁻¹) * q = r)
    (x : E (n + 1)) (u : ℝ) (y : E n) :
    r • fibre x u y = fibre (r • x) u (q • y) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [PiLp.smul_apply, fibre_zero, fibre_zero, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  | succ i =>
    simp only [PiLp.smul_apply, fibre_succ, smul_eq_mul, scale_mul hr]
    linear_combination -(scale (x 0) i * y i) * hq

/-- Simultaneous ambient and transverse determinant normalization. -/
theorem normal_join {x : E (n + 1)} {u : Fin n → ℝ} {B : Frame n} {t : ℝ}
    (ht : 0 < t) (hB : D (axes n) B = t) (hJ : D (axes (n + 1)) (HaarChart.join x u B) = t) :
    normal (axes (n + 1)) (HaarChart.join x u B) =
      HaarChart.join (t ^ (-((↑(n + 1) : ℝ))⁻¹) • x) u (normal (axes n) B) := by
  rw [normal, normal, hJ, hB]
  funext j
  cases j using Fin.cases with
  | zero => rw [Pi.smul_apply, join_zero, join_zero]
  | succ j =>
    rw [Pi.smul_apply, join_succ, join_succ, Pi.smul_apply]
    exact fibre_smul (Real.rpow_pos_of_pos ht _) (exponents ht n) _ _ _

end GrossCrossings.Directional.HaarHomogeneous
