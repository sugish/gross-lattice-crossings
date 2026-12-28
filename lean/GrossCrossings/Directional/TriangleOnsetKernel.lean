import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The moving support at the triangular threshold

We work with the normalized deficits from the three equal squared
lengths. The small positive parameter is `1 - exp (-2t)`, so the
integral can be bracketed by tangent planes on an unchanged unit cube.
-/

noncomputable section

namespace GrossCrossings.Directional.TriangleOnset

open MeasureTheory Set Filter
open scoped Topology

/-- Normalized squared area in the three squared-length deficits. -/
def shape (x y z : ℝ) : ℝ :=
  1 - 2/3 * (x+y+z) + ((x+y+z)^2 - 2 * (x^2+y^2+z^2)) / 3

/-- Clipping the denominator does not affect the positive part. -/
def kernel (d r : ℝ) : ℝ :=
  max (r - (1-d)) 0 / (max r (1-d) * Real.sqrt (max r (1-d)))

theorem kernel_continuous {d : ℝ} (hd : d < 1) :
    Continuous (kernel d) := by
  have h : 0 < 1-d := sub_pos.mpr hd
  unfold kernel
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro r
    have : 0 < max r (1-d) := lt_max_of_lt_right h
    positivity

/-- Only a corner of the cube contributes. The quadratic remainder can
be absorbed by changing the slope of a linear positive part on that corner. -/
theorem squeezed {d x y z : ℝ} (hd : 0 < d) (hd' : d < 1/4)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    max (d - (2/3+d)*(x+y+z)) 0 ≤ kernel d (shape x y z) ∧
      kernel d (shape x y z) ≤ max (d - (2/3-d)*(x+y+z)) 0 / (1-d)^2 := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  obtain ⟨hz,hz'⟩ := hz
  set s := x+y+z with hs
  set r := shape x y z with hr
  have hs0 : 0 ≤ s := by linarith
  have hs3 : s ≤ 3 := by linarith
  have hlo : 1 - 2/3*s - s^2/3 ≤ r := by
    rw [hr, hs, shape]
    nlinarith [mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz]
  have hhi : r ≤ 1 - 2/3*s + s^2/9 := by
    rw [hr, hs, shape]
    nlinarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (x-z)]
  have hr1 : r ≤ 1 - s/3 := by nlinarith
  have h1 : 0 < 1-d := by linarith
  have h2 : 1-d ≤ max r (1-d) := le_max_right _ _
  have h3 : max r (1-d) ≤ 1 := max_le (by linarith) (by linarith)
  have hp : 0 < max r (1-d) := h1.trans_le h2
  have h4 : 1-d ≤ Real.sqrt (max r (1-d)) := by
    nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (max r (1-d))]
  have h5 : Real.sqrt (max r (1-d)) ≤ 1 := by
    nlinarith [Real.sq_sqrt hp.le]
  have h6 : (1-d)^2 ≤ max r (1-d) * Real.sqrt (max r (1-d)) := by
    rw [sq]
    exact mul_le_mul h2 h4 h1.le hp.le
  have h7 : max r (1-d) * Real.sqrt (max r (1-d)) ≤ 1 :=
    (mul_le_of_le_one_right hp.le h5).trans h3
  have h8 : max (d-(2/3+d)*s) 0 ≤ max (r-(1-d)) 0 ∧
      max (r-(1-d)) 0 ≤ max (d-(2/3-d)*s) 0 := by
    by_cases h : s ≤ 3*d
    · exact ⟨max_le_max (by nlinarith) le_rfl, max_le_max (by nlinarith) le_rfl⟩
    · rw [max_eq_right (show d-(2/3+d)*s ≤ 0 by nlinarith),
        max_eq_right (show r-(1-d) ≤ 0 by linarith)]
      exact ⟨le_rfl, le_max_right _ _⟩
  unfold kernel
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact (mul_le_of_le_one_right (le_max_right _ _) h7).trans h8.1
  · exact div_le_div₀ (le_max_right _ _) h8.2 (sq_pos_of_pos h1) h6

end GrossCrossings.Directional.TriangleOnset

end
