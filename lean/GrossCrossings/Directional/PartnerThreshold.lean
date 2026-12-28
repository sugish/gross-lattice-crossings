import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Integer obstruction below half a count

The finite estimates hold independently of how the nonnegative integer
counts were obtained. The main term need not be nonnegative in the basic
bound. The stronger bound keeps the contribution of occupied cells.
-/

namespace GrossCrossings.Directional.PartnerThreshold

open Finset

variable {ι κ : Type*}

/-- Zero is a nearest nonnegative integer for every real m ≤ 1/2. -/
theorem single (n : ℕ) {m : ℝ} (hm : m ≤ 1/2) : m ≤ |(n : ℝ) - m| := by
  cases n with
  | zero => simpa using neg_le_abs ((0 : ℝ) - m)
  | succ n =>
    apply le_trans _ (le_abs_self _)
    rw [Nat.cast_succ]
    linarith only [hm, Nat.cast_nonneg (α := ℝ) n]

/-- An absolute error smaller than the weighted main term is impossible. -/
theorem weighted (s : Finset ι) (n : ι → ℕ) (m w : ι → ℝ)
    (hm : ∀ i ∈ s, m i ≤ 1/2) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * m i) ≤ ∑ i ∈ s, w i * |(n i : ℝ) - m i| :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (single (n i) (hm i hi)) (hw i hi)

/-- The same obstruction after summing any finite family of counts in each cell. -/
theorem grouped (s : Finset ι) (t : ι → Finset κ) (n : ι → κ → ℕ) (m w : ι → ℝ)
    (hm : ∀ i ∈ s, m i ≤ 1/2) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * m i) ≤
      ∑ i ∈ s, w i * |(∑ j ∈ t i, (n i j : ℝ)) - m i| := by
  simpa only [Nat.cast_sum] using weighted s (fun i => ∑ j ∈ t i, n i j) m w hm hw

/-- The line through the errors at counts zero and one is a lower bound
for nonnegative main terms. For m ≤ 1/2 its slope is nonnegative. -/
theorem single_refined (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    m + (1 - 2*m) * (n : ℝ) ≤ |(n : ℝ) - m| := by
  cases n with
  | zero => simpa using neg_le_abs ((0 : ℝ) - m)
  | succ n =>
    apply le_trans _ (le_abs_self _)
    rw [Nat.cast_succ]
    linarith only [mul_nonneg hm (Nat.cast_nonneg (α := ℝ) n)]

theorem weighted_refined (s : Finset ι) (n : ι → ℕ) (m w : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * m i) + (∑ i ∈ s, w i * ((1 - 2*m i) * (n i : ℝ))) ≤
      ∑ i ∈ s, w i * |(n i : ℝ) - m i| := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (single_refined (n i) (hm i hi)) (hw i hi)

end GrossCrossings.Directional.PartnerThreshold
