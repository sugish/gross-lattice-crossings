import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The shifted lattice in the central strip

For the shift by 5 modulo 12, the two neighbours with n = ±1 and m = 0
cut out the entire region.  Completing the square at the edge of the strip
leaves an odd integer, even for the more distant translates.
-/

namespace GrossCrossings.Directional.RatioRegion

private theorem strip_bound {A b t : ℝ} (hA : 5 ≤ A) (hb : 1 ≤ b)
    (hgap : 1 ≤ |A - 6 * b|) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    25 ≤ A ^ 2 + 24 * b * t * (5 * b - A) := by
  rcases le_total A (5 * b) with h | h
  · have hpos := mul_nonneg (show 0 ≤ 24 * b * t by positivity) (sub_nonneg.mpr h)
    nlinarith only [hpos, hA]
  · have hedge := mul_nonneg (mul_nonneg (show 0 ≤ b by linarith)
      (sub_nonneg.mpr ht')) (sub_nonneg.mpr h)
    have hsq : 1 ≤ (A - 6 * b) ^ 2 := by
      rw [← sq_abs]
      nlinarith only [hgap]
    nlinarith only [hedge, hsq, hb]

private theorem shift_bound {x y a n : ℝ} (hx : |x| ≤ 1 / 2)
    (hy : |x| * (5 / 6 - |x|) ≤ y ^ 2) (ha : 5 ≤ |a|) (hn : 1 ≤ |n|)
    (hgap : 1 ≤ abs (|a| - 6 * |n|)) :
    25 ≤ (a + 12 * n * x) ^ 2 + (12 * n * y) ^ 2 := by
  have hc := neg_le_abs (a * n * x)
  rw [abs_mul, abs_mul] at hc
  have hv := mul_le_mul_of_nonneg_left hy (sq_nonneg |n|)
  calc
    25 ≤ |a| ^ 2 + 24 * |n| * |x| * (5 * |n| - |a|) :=
      strip_bound ha hn hgap (abs_nonneg _) hx
    _ ≤ (a + 12 * n * x) ^ 2 + (12 * n * y) ^ 2 := by
      have hnx : |n| ^ 2 * |x| ^ 2 = n ^ 2 * x ^ 2 := by rw [sq_abs, sq_abs]
      have hny : |n| ^ 2 * y ^ 2 = n ^ 2 * y ^ 2 := by rw [sq_abs]
      linarith only [hc, hv, sq_abs a, hnx, hny]

/-- In the strip, every translate has squared length at least 25 precisely
above the circular boundaries.  The criterion also holds for y = 0 and y < 0. -/
theorem all_shifts_iff {x y : ℝ} (hx : |x| ≤ 1 / 2) :
    (∀ m n : ℤ, 25 ≤ (5 + 12 * (m : ℝ) + 12 * (n : ℝ) * x) ^ 2 +
      (12 * (n : ℝ) * y) ^ 2) ↔ |x| * (5 / 6 - |x|) ≤ y ^ 2 := by
  constructor
  · intro h
    rcases le_total 0 x with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have hn := h 0 (-1)
      norm_num at hn
      linarith
    · rw [abs_of_nonpos hneg]
      have hn := h 0 1
      norm_num at hn
      linarith
  · intro hy m n
    have hm : 5 ≤ |5 + 12 * (m : ℝ)| := by
      exact_mod_cast (show 5 ≤ |5 + 12 * m| by simp only [abs_eq_max_neg]; omega)
    by_cases hn : n = 0
    · subst n
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)]
      rw [← sq_abs]
      nlinarith
    apply shift_bound hx hy hm
    · exact_mod_cast (show 1 ≤ |n| by simp only [abs_eq_max_neg]; omega)
    · exact_mod_cast (show 1 ≤ abs (|5 + 12 * m| - 6 * |n|) by
        simp only [abs_eq_max_neg]
        omega)

end GrossCrossings.Directional.RatioRegion
