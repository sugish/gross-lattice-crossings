import GrossCrossings.Directional.LensOpt46
import Mathlib.Algebra.BigOperators.Intervals

/-! # Splitting and reversing finite windows of natural numbers -/

namespace GrossCrossings.Directional.LensGamma60

open Finset

theorem split_window (f : ℕ → ℕ) {t a : ℕ} (ha : a < t) :
    (∑ b ∈ range t, f b) = (∑ b ∈ range a, f b) + f a +
      ∑ b ∈ range (t - 1 - a), f (a + 1 + b) := by
  have h : t = a + 1 + (t - 1 - a) := by omega
  conv_lhs => rw [h, sum_range_add, sum_range_succ]

theorem reverse_window (f : ℕ → ℕ) (t : ℕ) :
    (∑ b ∈ range t, f (t - b)) = ∑ b ∈ range t, f (b + 1) := by
  rw [← sum_range_reflect]
  refine sum_congr rfl fun b hb => ?_
  have h := mem_range.mp hb
  exact congrArg f (by omega)

#print axioms split_window
#print axioms reverse_window

end GrossCrossings.Directional.LensGamma60
