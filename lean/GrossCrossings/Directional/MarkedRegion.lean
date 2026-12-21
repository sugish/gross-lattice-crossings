import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shortest horizontal representatives for shifts between 1/4 and 1/2

Subtracting the circular boundary term leaves an affine function of
the horizontal coordinate on each half of the central strip. At the outer
edge the relevant horizontal translations are half-integers.
-/

namespace GrossCrossings.Directional.MarkedRegion

private theorem centre {r : ℝ} (hlo : 1 / 4 ≤ r) (hhi : r ≤ 1 / 2) (m : ℤ) :
    r ^ 2 ≤ (r + (m : ℝ)) ^ 2 := by
  have h : r ≤ |r + (m : ℝ)| := by
    rcases (show 0 ≤ m ∨ m ≤ -1 by omega) with h | h
    · have hm : 0 ≤ (m : ℝ) := by exact_mod_cast h
      linarith [le_abs_self (r + (m : ℝ))]
    · have hm : (m : ℝ) ≤ -1 := by exact_mod_cast h
      linarith [neg_le_abs (r + (m : ℝ))]
  rw [← sq_abs (r + (m : ℝ))]
  exact pow_le_pow_left₀ (by linarith) h 2

private theorem edge {r : ℝ} (hlo : 1 / 4 ≤ r) (hhi : r ≤ 1 / 2) (m n : ℤ) :
    r ^ 2 ≤ (r + (m : ℝ) + (n : ℝ) / 2) ^ 2 + (n : ℝ) ^ 2 * (r - 1 / 4) := by
  by_cases hn : n = 0
  · subst n
    simpa using centre hlo hhi m
  have gap : 1 / 2 - r ≤ |r + (m : ℝ) + (n : ℝ) / 2| := by
    rcases (show 0 ≤ 2 * m + n ∨ 2 * m + n ≤ -1 by omega) with h | h
    · have hz : 0 ≤ 2 * (m : ℝ) + (n : ℝ) := by exact_mod_cast h
      linarith [le_abs_self (r + (m : ℝ) + (n : ℝ) / 2)]
    · have hz : 2 * (m : ℝ) + (n : ℝ) ≤ -1 := by exact_mod_cast h
      linarith [neg_le_abs (r + (m : ℝ) + (n : ℝ) / 2)]
  have hg := pow_le_pow_left₀ (sub_nonneg.mpr hhi) gap 2
  rw [sq_abs] at hg
  have habs : 1 ≤ |(n : ℝ)| := by
    exact_mod_cast (show 1 ≤ |n| by simp only [abs_eq_max_neg]; omega)
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) habs 2
  rw [sq_abs, one_pow] at hsq
  linarith only [hg, mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hlo)]

private theorem interpolate {r t : ℝ} (hlo : 1 / 4 ≤ r) (hhi : r ≤ 1 / 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (m n : ℤ) :
    r ^ 2 ≤ (r + (m : ℝ) + (n : ℝ) * t) ^ 2 + (n : ℝ) ^ 2 * (t * (2 * r - t)) := by
  have h0 := mul_le_mul_of_nonneg_left (centre hlo hhi m) (show 0 ≤ 1 - 2 * t by linarith)
  have h1 := mul_le_mul_of_nonneg_left (edge hlo hhi m n) (show 0 ≤ 2 * t by linarith)
  linarith only [h0, h1]

/-- The signed margin above the boundary controls every translate. -/
theorem shift_margin {r x y : ℝ} (hlo : 1 / 4 ≤ r) (hhi : r ≤ 1 / 2)
    (hx : |x| ≤ 1 / 2) (m n : ℤ) :
    r ^ 2 + (n : ℝ) ^ 2 * (y ^ 2 - |x| * (2 * r - |x|)) ≤
      (r + (m : ℝ) + (n : ℝ) * x) ^ 2 + ((n : ℝ) * y) ^ 2 := by
  rcases le_total 0 x with h | h
  · have h' := interpolate hlo hhi (abs_nonneg _) hx m n
    rw [abs_of_nonneg h] at h' ⊢
    linarith only [h']
  · have h' := interpolate hlo hhi (abs_nonneg _) hx m (-n)
    rw [abs_of_nonpos h] at h' ⊢
    rw [Int.cast_neg] at h'
    linarith only [h']

/-- The horizontal representative is shortest precisely on or above the arcs. -/
theorem all_shifts_iff {r x y : ℝ} (hlo : 1 / 4 ≤ r) (hhi : r ≤ 1 / 2)
    (hx : |x| ≤ 1 / 2) :
    (∀ m n : ℤ, r ^ 2 ≤ (r + (m : ℝ) + (n : ℝ) * x) ^ 2 + ((n : ℝ) * y) ^ 2) ↔
      |x| * (2 * r - |x|) ≤ y ^ 2 := by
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
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy)))
      (shift_margin hlo hhi hx m n)

/-- Strictly above the arcs, no translate with nonzero height minimizes. -/
theorem strict_shift {r x y : ℝ} (hlo : 1 / 4 ≤ r) (hhi : r ≤ 1 / 2)
    (hx : |x| ≤ 1 / 2) (hy : |x| * (2 * r - |x|) < y ^ 2) (m n : ℤ) (hn : n ≠ 0) :
    r ^ 2 < (r + (m : ℝ) + (n : ℝ) * x) ^ 2 + ((n : ℝ) * y) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (sq_pos_of_ne_zero hn')
    (sub_pos.mpr hy))) (shift_margin hlo hhi hx m n)

end GrossCrossings.Directional.MarkedRegion
