import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A box about the identity in three dimensions

The symmetric matrices in this box have three diagonal coordinates of
width 2h and three independent off-diagonal coordinates of width 2√h.
Cofactors preserve these two scales, even without symmetry.
-/
namespace GrossCrossings.Directional.CubicBox

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def Box (h : ℝ) (M : Mat) : Prop :=
  (∀ i, |M i i - 1| ≤ h) ∧ (∀ i j, i ≠ j → |M i j| ≤ Real.sqrt h)

variable {M : Mat} {h : ℝ}

private theorem abs_diag {a : ℝ} (hh : h ≤ 1) (ha : |a - 1| ≤ h) : |a| ≤ 2 := by
  obtain ⟨hl, hr⟩ := abs_le.mp ha
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem small_prod (h0 : 0 ≤ h) {x y : ℝ} (hx : |x| ≤ Real.sqrt h)
    (hy : |y| ≤ Real.sqrt h) : |x * y| ≤ h := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg y) (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt h0)

private theorem diag (h0 : 0 ≤ h) (h1 : h ≤ 1) {a b x y : ℝ}
    (ha : |a - 1| ≤ h) (hb : |b - 1| ≤ h)
    (hx : |x| ≤ Real.sqrt h) (hy : |y| ≤ Real.sqrt h) :
    |a * b - x * y - 1| ≤ 4 * h := by
  have hprod : |a * (b - 1)| ≤ 2 * h := by
    rw [abs_mul]
    exact mul_le_mul (abs_diag h1 ha) hb (abs_nonneg _) (by norm_num)
  rw [show a * b - x * y - 1 = a * (b - 1) + (a - 1) - x * y by ring]
  exact (abs_sub _ _).trans (by
    linarith only [abs_add_le (a * (b - 1)) (a - 1), hprod, ha, small_prod h0 hx hy])

private theorem off (h0 : 0 ≤ h) (h1 : h ≤ 1) {a x y z : ℝ}
    (hx : |x| ≤ Real.sqrt h) (hy : |y| ≤ Real.sqrt h)
    (hz : |z| ≤ Real.sqrt h) (ha : |a - 1| ≤ h) :
    |x * y - z * a| ≤ 3 * Real.sqrt h := by
  have hprod : |z * a| ≤ Real.sqrt h * 2 := by
    rw [abs_mul]
    exact mul_le_mul hz (abs_diag h1 ha) (abs_nonneg _) (Real.sqrt_nonneg _)
  have hle : h ≤ Real.sqrt h := by
    simpa only [Real.mul_self_sqrt h0, mul_one] using
      mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr h1) (Real.sqrt_nonneg h)
  exact (abs_sub _ _).trans (by linarith only [hle, hprod, small_prod h0 hx hy])

theorem cofactor_bounds (h0 : 0 ≤ h) (h1 : h ≤ 1) (hm : Box h M) :
    (∀ i, |M.adjugate i i - 1| ≤ 4 * h) ∧
    (∀ i j, i ≠ j → |M.adjugate i j| ≤ 3 * Real.sqrt h) := by
  obtain ⟨d, o⟩ := hm
  rw [Matrix.adjugate_fin_three]
  constructor
  · intro i
    fin_cases i <;> simp only [Matrix.of_apply] <;>
      exact diag h0 h1 (d _) (d _) (o _ _ (by decide)) (o _ _ (by decide))
  · have rev {a x y z : ℝ} (hx : |x| ≤ Real.sqrt h) (hy : |y| ≤ Real.sqrt h)
        (ha : |a - 1| ≤ h) (hz : |z| ≤ Real.sqrt h) :
        |x * y - a * z| ≤ 3 * Real.sqrt h := by
      rw [mul_comm a]
      exact off h0 h1 hx hy hz ha
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | skip
    all_goals simp only [Matrix.of_apply, neg_add_eq_sub]
    all_goals first
      | apply off h0 h1 <;> first | exact d _ | exact o _ _ (by decide)
      | apply rev <;> first | exact d _ | exact o _ _ (by decide)

theorem adjugate_box (h0 : 0 ≤ h) (h1 : h ≤ 1) (hm : Box h M) : Box (9 * h) M.adjugate := by
  obtain ⟨d, o⟩ := cofactor_bounds h0 h1 hm
  constructor
  · intro i
    linarith only [d i, h0]
  · intro i j hij
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show Real.sqrt 9 = 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]]
    exact o i j hij

theorem inverse_box (h0 : 0 ≤ h) (h1 : h ≤ 1) (hm : Box h M) (hd : M.det = 1) :
    Box (9 * h) M⁻¹ := by
  rw [Matrix.inv_def, hd, Ring.inverse_one, one_smul]
  exact adjugate_box h0 h1 hm

theorem scaled_adjugate_box {t : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hm : Box h (t⁻¹ • M)) : Box (9 * h) ((t ^ 2)⁻¹ • M.adjugate) := by
  simpa only [Matrix.adjugate_smul, Fintype.card_fin, inv_pow] using adjugate_box h0 h1 hm

end GrossCrossings.Directional.CubicBox
