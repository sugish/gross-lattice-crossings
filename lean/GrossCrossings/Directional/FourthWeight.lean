import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The weighted fourth moment for the fixed-diagonal estimate

Two weighted Cauchy inequalities give the finite Hölder step. The
fourth-moment count and the Fourier coefficient bounds are inputs.
-/

namespace GrossCrossings.Directional.FourthWeight

open Finset

variable {ι : Type*}

private lemma weighted_cauchy (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) :
    (∑ j ∈ s, w j * f j)^2 ≤ (∑ j ∈ s, w j) * ∑ j ∈ s, w j * (f j)^2 := by
  have h₁ : (∑ j ∈ s, Real.sqrt (w j) ^ 2) = ∑ j ∈ s, w j :=
    sum_congr rfl fun j hj => Real.sq_sqrt (hw j hj)
  have h₂ : (∑ j ∈ s, (Real.sqrt (w j) * f j)^2) = ∑ j ∈ s, w j * (f j)^2 := by
    apply sum_congr rfl
    intro j hj
    rw [mul_pow, Real.sq_sqrt (hw j hj)]
  have h₃ : (∑ j ∈ s, Real.sqrt (w j) * (Real.sqrt (w j) * f j)) =
      ∑ j ∈ s, w j * f j := by
    apply sum_congr rfl
    intro j hj
    rw [← mul_assoc, Real.mul_self_sqrt (hw j hj)]
  have h := sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt (w j))
    (fun j => Real.sqrt (w j) * f j)
  rwa [h₁, h₂, h₃] at h

/-- Finite estimate for a nonnegative measure with bounded atoms.
In the application the weights are squared Fourier magnitudes. -/
theorem fourth_bound (s : Finset ι) (w z : ι → ℝ) {A M B : ℝ}
    (hM : 0 ≤ M) (hw : ∀ j ∈ s, 0 ≤ w j) (hm : ∀ j ∈ s, w j ≤ M)
    (hA : ∑ j ∈ s, w j ≤ A) (hB : ∑ j ∈ s, z j ^ 4 ≤ B) :
    (∑ j ∈ s, w j * |z j|)^4 ≤ A^3 * M * B := by
  have hA₀ : 0 ≤ A := (sum_nonneg hw).trans hA
  have h₁ := weighted_cauchy s w (fun j => |z j|) hw
  simp only [sq_abs] at h₁
  have h₂ := weighted_cauchy s w (fun j => z j ^ 2) hw
  simp only [← pow_mul, show 2 * 2 = (4 : ℕ) by decide] at h₂
  have h₃ : ∑ j ∈ s, w j * (z j)^4 ≤ M * B := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hB hM)
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hm j hj) (by positivity)
  calc
    _ = ((∑ j ∈ s, w j * |z j|)^2)^2 := by ring
    _ ≤ (A * ∑ j ∈ s, w j * (z j)^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (h₁.trans (mul_le_mul_of_nonneg_right hA
        (sum_nonneg fun j hj => mul_nonneg (hw j hj) (sq_nonneg _)))) _
    _ = A^2 * (∑ j ∈ s, w j * (z j)^2)^2 := mul_pow _ _ _
    _ ≤ A^2 * (A * (M * B)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply h₂.trans
      apply mul_le_mul hA h₃ _ hA₀
      exact sum_nonneg fun j hj => mul_nonneg (hw j hj) (by positivity)
    _ = _ := by ring

/-- The final exponent is negative throughout the open range in the note. -/
theorem final_exponent {β ε τ : ℝ} (hb : 4/5 < β) (ht : 0 < τ)
    (he : ε < (5*β-4)/100) (hu : τ < (5*β-4)/100) :
    4*ε + 3*τ*(1-β) - (5*β-4)/4 < 0 := by
  have hp := mul_pos ht (sub_pos.mpr hb)
  linarith

end GrossCrossings.Directional.FourthWeight
