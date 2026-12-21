import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Supported dyadic weight for the zero row

Only boxes satisfying both restrictions of the zero branch contribute.
-/

namespace GrossCrossings.Directional.FrobeniusSupport

variable {ι : Type*} [Fintype ι]

open scoped Classical

/-- The dyadic weight, extended by zero outside the admissible boxes. -/
noncomputable def W (Y : ℝ) (k : ℕ) (j : ι → ℕ) : ℝ :=
  if (∀ i, 2 ^ j i ≤ k) ∧
      ∃ i, (k : ℝ) * 2 ^ j i ≤ Y * 2 ^ ((↑(∑ a, j a) : ℝ) / Fintype.card ι) then
    (k : ℝ) / (Y * 2 ^ ((↑(∑ a, j a) : ℝ) / Fintype.card ι))
  else 0

theorem W_nonneg {Y : ℝ} (hY : 0 ≤ Y) (k : ℕ) (j : ι → ℕ) : 0 ≤ W Y k j := by
  unfold W
  split
  · positivity
  · exact le_rfl

theorem W_eq {Y : ℝ} {k : ℕ} {j : ι → ℕ} (hb : ∀ i, 2 ^ j i ≤ k)
    (hi : ∃ i, (k : ℝ) * 2 ^ j i ≤ Y * 2 ^ ((↑(∑ a, j a) : ℝ) / Fintype.card ι)) :
    W Y k j = (k : ℝ) / (Y * 2 ^ ((↑(∑ a, j a) : ℝ) / Fintype.card ι)) :=
  if_pos ⟨hb, hi⟩

end GrossCrossings.Directional.FrobeniusSupport
