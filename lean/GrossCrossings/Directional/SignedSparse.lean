import GrossCrossings.Directional.SignedDistinct

/-! Absolute cost of discarding a symmetric sparse set of frequency pairs. -/
namespace GrossCrossings.Directional.SignedGap
open Finset
open scoped ComplexConjugate
noncomputable section

theorem sparse_cost {ι : Type*} (L : Finset ι) (a : ι → ℂ) (W : ι → ι → ℝ)
    {K : ℝ} (hn : ∀ i ∈ L, ∀ j ∈ L, 0 ≤ W i j)
    (hs : ∀ i ∈ L, ∀ j ∈ L, W i j = W j i)
    (hd : ∀ i ∈ L, ∑ j ∈ L, W i j ≤ K) :
    (∑ i ∈ L, ∑ j ∈ L, W i j * |(a i * conj (a j)).re|) ≤
      K * ∑ i ∈ L, ‖a i‖ ^ 2 := by
  have h (i j : ι) :
      |(a i * conj (a j)).re| ≤ (‖a i‖ ^ 2 + ‖a j‖ ^ 2) / 2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖a i‖ - ‖a j‖)]
  have row : (∑ i ∈ L, ∑ j ∈ L, W i j * ‖a i‖ ^ 2) ≤
      K * ∑ i ∈ L, ‖a i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg _)
  have col : (∑ i ∈ L, ∑ j ∈ L, W i j * ‖a j‖ ^ 2) ≤
      K * ∑ i ∈ L, ‖a i‖ ^ 2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) row
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hs j hj i hi]
  refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (h i j) (hn i hi j hj)) ?_
  simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  linarith

end
end GrossCrossings.Directional.SignedGap
