import GrossCrossings.Directional.SignFiberWindow

/-!
# Strict monotonicity of the dyadic slope

The tangent bound for log at 1, applied once to a ratio and once to
a reciprocal, suffices. The entropy equation identifies the value at
the critical point with the exponent of the rounded moment window.
-/

namespace GrossCrossings.Directional.SignFiberDyadicSlope

open Real SignFiberLocation SignFiberWindow

theorem strict {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a * log (1 + 1 / a) < b * log (1 + 1 / b) := by
  have hb := ha.trans hab
  have hx : 0 < 1 + 1 / a := by positivity
  have hy : 0 < 1 + 1 / b := by positivity
  have h₁ : a * (log (1 + 1 / a) - log (1 + 1 / b)) ≤ (b - a) * (1 / (1 + b)) := by
    rw [← log_div hx.ne' hy.ne']
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) ha.le).trans_eq ?_
    field_simp
    ring
  have h₂ : 1 / (1 + b) < log (1 + 1 / b) := by
    have hn : (1 + 1 / b)⁻¹ ≠ 1 := by
      rw [inv_ne_one]
      exact ne_of_gt (lt_add_of_pos_right _ (by positivity))
    have h := log_lt_sub_one_of_pos (inv_pos.mpr hy) hn
    rw [log_inv, show (1 + 1 / b)⁻¹ - 1 = -(1 / (1 + b)) by field_simp; ring] at h
    exact neg_lt_neg_iff.mp h
  linarith only [h₁, mul_lt_mul_of_pos_left h₂ (sub_pos.mpr hab)]

theorem at_star : dStar * log (1 + 1 / dStar) = θ := by
  have hd := dStar_pos
  rw [show 1 + 1 / dStar = (1 + dStar) / dStar by field_simp; ring,
    log_div (by positivity) hd.ne', θ, ← f_dStar, SignTransition.f]
  ring

theorem lt_theta_iff {a : ℝ} (ha : 0 < a) :
    a * log (1 + 1 / a) < θ ↔ a < dStar := by
  rw [← at_star]
  refine ⟨fun h => ?_, strict ha⟩
  rcases lt_trichotomy a dStar with hlt | he | hgt
  · exact hlt
  · rw [he] at h
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (strict dStar_pos hgt)).elim

theorem theta_lt_iff {a : ℝ} (ha : 0 < a) :
    θ < a * log (1 + 1 / a) ↔ dStar < a := by
  rw [← at_star]
  refine ⟨fun h => ?_, strict dStar_pos⟩
  rcases lt_trichotomy dStar a with hlt | he | hgt
  · exact hlt
  · rw [he] at h
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (strict ha hgt)).elim

theorem eq_theta_iff {a : ℝ} (ha : 0 < a) :
    a * log (1 + 1 / a) = θ ↔ a = dStar := by
  constructor
  · intro h
    exact le_antisymm (le_of_not_gt (fun h' => (ne_of_gt ((theta_lt_iff ha).mpr h')) h))
      (le_of_not_gt (fun h' => (ne_of_lt ((lt_theta_iff ha).mpr h')) h))
  · rintro rfl
    exact at_star

end GrossCrossings.Directional.SignFiberDyadicSlope
