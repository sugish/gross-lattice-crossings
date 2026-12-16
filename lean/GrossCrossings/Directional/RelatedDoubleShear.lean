import GrossCrossings.Directional.Related
import GrossCrossings.Directional.AxisBound

/-!
# Centering both lifts of a binary block

Subtract the two chosen integral multiples of the first two basis vectors
from the last one, then orient the latter by a common sign. This changes
the two lift parameters by independent multiples of the discriminant,
up to the final simultaneous change of sign.
-/

open Matrix

namespace GrossCrossings.Directional

private def centerMove (i j s : ℤ) : Mat :=
  !![1, 0, 0; 0, 1, 0; -s*i, -s*j, s]

set_option maxHeartbeats 800000 in
private theorem centerMove_eq (c k W b v u i j s : ℤ) (hs : s = 1 ∨ s = -1) :
    polar (c - v*i - u*j + k*i^2 + W*i*j + b*j^2) k W b
      (s*(v - 2*k*i - W*j)) (s*(u - W*i - 2*b*j)) =
    centerMove i j s * polar c k W b v u * (centerMove i j s)ᵀ := by
  ext a r
  rcases hs with rfl | rfl <;>
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl | rfl | rfl <;>
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl | rfl | rfl <;>
    simp [centerMove, polar, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem orient_center {x d : ℤ} (hl : -d ≤ 2*x) (hr : 2*x ≤ d) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 ≤ s*x ∧ 2*(s*x) ≤ d := by
  by_cases hx : 0 ≤ x
  · exact ⟨1, Or.inl rfl, by simpa using hx, by simpa using hr⟩
  · exact ⟨-1, Or.inr rfl, by linarith only [hx], by linarith only [hl]⟩

private theorem center_sq {x d : ℤ} (hl : -d ≤ 2*x) (hr : 2*x ≤ d) :
    4*x^2 ≤ d^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

/-- Given any lift of a binary block with positive discriminant magnitude,
center both lifts and make the first nonnegative, preserving the determinant
and the integral isometry class of the adjugate. -/
theorem center_two_lifts_related (c k W b v u : ℤ) (hd : 0 < 4*k*b-W^2) :
    ∃ c' v' u' : ℤ, (polar c' k W b v' u').det = (polar c k W b v u).det ∧
    Related (polar c' k W b v' u') (polar c k W b v u) ∧
    0 ≤ W*v'-2*k*u' ∧ 2*(W*v'-2*k*u') ≤ 4*k*b-W^2 ∧
    4*(W*u'-2*b*v')^2 ≤ (4*k*b-W^2)^2 := by
  obtain ⟨i, hL, hR⟩ := axis_center hd (W*u-2*b*v)
  obtain ⟨j, hl, hr⟩ := axis_center hd (W*v-2*k*u)
  let X := v - 2*k*i - W*j
  let Y := u - W*i - 2*b*j
  have h₁ : W*X-2*k*Y = (4*k*b-W^2)*j+(W*v-2*k*u) := by dsimp [X,Y]; ring
  have h₂ : W*Y-2*b*X = (4*k*b-W^2)*i+(W*u-2*b*v) := by dsimp [X,Y]; ring
  rw [← h₁] at hl hr
  rw [← h₂] at hL hR
  obtain ⟨s, hs, hs₀, hs₁⟩ := orient_center hl hr
  have hu : IsUnit (centerMove i j s).det := by
    rw [show (centerMove i j s).det = s by simp [centerMove, det_fin_three]]
    exact Int.isUnit_iff.mpr hs
  obtain ⟨hdet, hrelated⟩ := Related.polar_count hu (centerMove_eq c k W b v u i j s hs)
  refine ⟨_, s*X, s*Y, hdet, hrelated, ?_, ?_, ?_⟩
  · linarith only [hs₀]
  · linarith only [hs₁]
  · rw [show W*(s*Y)-2*b*(s*X) = s*(W*Y-2*b*X) by ring, mul_pow,
        show s^2 = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
    exact center_sq hL hR

end GrossCrossings.Directional
