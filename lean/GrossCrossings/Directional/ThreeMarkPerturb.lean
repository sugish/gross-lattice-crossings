import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

/-!
# Stability of the angle mark under a small linear distortion

The comparison is for the images of the given pair. Reidentifying these
images as the new shortest pair requires separate gap conditions.
-/

namespace GrossCrossings.Directional.ThreeMarkPerturb

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The sign-invariant coordinate of a frame. -/
def mark (v z : E) : ℝ := 2 * |⟪v,z⟫| / ‖v‖^2

variable (A : E →ₗ[ℝ] F) {v z : E} {c ε : ℝ}
  (hA : ∀ x, (1-ε)*‖x‖^2 ≤ ‖A x‖^2 ∧ ‖A x‖^2 ≤ (1+ε)*‖x‖^2)

include hA

/-- Polarization controls the numerator by the sum of the two squared lengths. -/
theorem numerator (v z : E) :
    abs (2 * |⟪A v,A z⟫| - 2 * |⟪v,z⟫|) ≤ ε * (‖v‖^2 + ‖z‖^2) := by
  have hp := hA (v+z)
  have hm := hA (v-z)
  rw [map_add,norm_add_sq_real,norm_add_sq_real] at hp
  rw [map_sub,norm_sub_sq_real,norm_sub_sq_real] at hm
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul, abs_le]
  constructor <;> linarith only [hp.1,hp.2,hm.1,hm.2]

/-- A bound before the short length is compared to the companion. -/
theorem relative (he' : ε ≤ 1/2)
    (hv : 0 < ‖v‖) (hu : mark v z ≤ 1) :
    |mark (A v) (A z) - mark v z| * ‖v‖^2 ≤ 2*ε*(2*‖v‖^2 + ‖z‖^2) := by
  have h₀ : 0 ≤ mark v z := by unfold mark; positivity
  have hm : mark v z * ‖v‖^2 = 2 * |⟪v,z⟫| := div_mul_cancel₀ _ (by positivity)
  have hh := hA v
  have hd : |‖v‖^2 - ‖A v‖^2| ≤ ε*‖v‖^2 := by
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2]
  have hb : ‖v‖^2 ≤ 2*‖A v‖^2 := by
    linarith only [hh.1,mul_le_mul_of_nonneg_right he' (sq_nonneg ‖v‖)]
  have ha : 0 < ‖A v‖^2 := by linarith only [hb,pow_pos hv 2]
  have ha' : mark (A v) (A z) * ‖A v‖^2 = 2 * |⟪A v,A z⟫| :=
    div_mul_cancel₀ _ ha.ne'
  have hsplit :
      (mark (A v) (A z) - mark v z) * ‖A v‖^2 =
        (2 * |⟪A v,A z⟫| - 2 * |⟪v,z⟫|) + mark v z * (‖v‖^2 - ‖A v‖^2) := by
    rw [← hm,← ha']
    ring
  have herr : |mark v z * (‖v‖^2 - ‖A v‖^2)| ≤ ε*‖v‖^2 := by
    rw [abs_mul,abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hd
  calc
    _ ≤ |mark (A v) (A z) - mark v z| * (2*‖A v‖^2) :=
      mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = 2 * |(mark (A v) (A z) - mark v z) * ‖A v‖^2| := by
      rw [abs_mul,abs_of_pos ha]
      ring
    _ ≤ _ := by
      rw [hsplit]
      have h := (abs_add_le _ _).trans (add_le_add (numerator A hA v z) herr)
      linarith only [h]

/-- Uniform stability on the truncated range c ≤ ‖v‖ / ‖z‖.
The formula still holds if z vanishes. -/
theorem bound (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hc : 0 < c) (hc' : c ≤ 1) (hv : 0 < ‖v‖) (hz : c*‖z‖ ≤ ‖v‖)
    (hu : mark v z ≤ 1) :
    |mark (A v) (A z) - mark v z| ≤ 6/c^2 * ε := by
  have hb := (sq_le_sq₀ (by positivity) hv.le).mpr hz
  rw [mul_pow] at hb
  have hsmall := pow_le_one₀ (n := 2) hc.le hc'
  have hsize : c^2 * (2*‖v‖^2 + ‖z‖^2) ≤ 3 * ‖v‖^2 := by
    linarith only [hb,mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖v‖)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc 2)]
  apply (mul_le_mul_iff_left₀ (pow_pos hv 2)).mp
  linarith only [mul_le_mul_of_nonneg_left hsize he,
    mul_le_mul_of_nonneg_left (relative A hA he' hv hu) (sq_nonneg c)]

end
end GrossCrossings.Directional.ThreeMarkPerturb
