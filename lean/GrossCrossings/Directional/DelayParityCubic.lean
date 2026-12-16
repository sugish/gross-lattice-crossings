import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Cubic coefficient on the parity-restricted branch

Here w is the odd integer 8σ and t is even. The two lower estimates
are hypotheses. We prove the discrete minimum, the constraints near
it and the equality criterion for the maximum of the two expressions.
-/

namespace GrossCrossings.Directional.DelayCorrection

variable {w t : ℤ} {E D' : ℝ}

/-- Below the next discrete threshold the two integers are fixed,
and three times the excess bounds the nonnegative parameter. -/
theorem parity_cubic_near (hw : w % 2 = 1) (ht : t % 2 = 0) (hD : 0 ≤ D')
    (h₁ : (w : ℝ) / 8 ≤ E)
    (h₂ : -(w : ℝ) / 24 + D' / 3 + 13 / 6 * |(t : ℝ) - 9 / 8| ≤ E)
    (hE : E < 73 / 48) :
    w = 11 ∧ t = 2 ∧ 23 / 16 + D' / 3 ≤ E := by
  have hw₀ : (w : ℝ) < 13 := by linarith
  have htl : (0 : ℝ) < (t : ℝ) := by linarith [neg_le_abs ((t : ℝ) - 9 / 8)]
  have htu : (t : ℝ) < 4 := by linarith [le_abs_self ((t : ℝ) - 9 / 8)]
  have htl' : (0 : ℤ) < t := by exact_mod_cast htl
  have htu' : t < (4 : ℤ) := by exact_mod_cast htu
  have ht' : t = 2 := by omega
  rw [ht'] at h₂
  norm_num at h₂
  have hw₁ : (9 : ℝ) < (w : ℝ) := by linarith
  have hw₀' : w < (13 : ℤ) := by exact_mod_cast hw₀
  have hw₁' : (9 : ℤ) < w := by exact_mod_cast hw₁
  have hw' : w = 11 := by omega
  rw [hw'] at h₂
  norm_num at h₂
  exact ⟨hw', ht', by linarith⟩

/-- Any common upper bound has the stated minimum and equality forces
the unique triple of parameters. -/
theorem parity_cubic_minimum (hw : w % 2 = 1) (ht : t % 2 = 0) (hD : 0 ≤ D')
    (h₁ : (w : ℝ) / 8 ≤ E)
    (h₂ : -(w : ℝ) / 24 + D' / 3 + 13 / 6 * |(t : ℝ) - 9 / 8| ≤ E) :
    23 / 16 ≤ E ∧ (E = 23 / 16 → w = 11 ∧ t = 2 ∧ D' = 0) := by
  rcases lt_or_ge E (73 / 48) with hE | hE
  · obtain ⟨hw', ht', h⟩ := parity_cubic_near hw ht hD h₁ h₂ hE
    exact ⟨by linarith, fun he => ⟨hw', ht', by linarith⟩⟩
  · exact ⟨by linarith, fun he => by exfalso; linarith⟩

/-- For the maximum itself the equality conditions are sufficient. -/
theorem parity_cubic_envelope (hw : w % 2 = 1) (ht : t % 2 = 0) (hD : 0 ≤ D') :
    let E := max ((w : ℝ) / 8)
      (-(w : ℝ) / 24 + D' / 3 + 13 / 6 * |(t : ℝ) - 9 / 8|)
    23 / 16 ≤ E ∧ (E = 23 / 16 ↔ w = 11 ∧ t = 2 ∧ D' = 0) := by
  intro E
  obtain ⟨hE, he⟩ := parity_cubic_minimum (E := E) hw ht hD (le_max_left _ _) (le_max_right _ _)
  refine ⟨hE, he, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  norm_num [E, max_def]

end GrossCrossings.Directional.DelayCorrection
