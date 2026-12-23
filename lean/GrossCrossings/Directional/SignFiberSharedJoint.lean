import GrossCrossings.Directional.SignFiberSharedRows

/-!
# Joint collision and distinctness in a shared vertical prime

For an external row, use the joint probability under independent sampling.
The normalization here is `N^r`, so no assumption `r ≤ N` is needed and a
row with fewer than `r` labels contributes zero.
-/

namespace GrossCrossings.Directional.SignFiberSharedJoint

open Finset SignFiberSharedRows

variable {ι : Type*} (s : Finset ι) (n : ι → ℕ)

/-- The probability that all sampled labels are distinct and all their
vertical positions coincide. -/
noncomputable def joint (r : ℕ) : ℝ :=
  ((∑ v ∈ s, (n v).descFactorial r : ℕ) : ℝ) / ((∑ v ∈ s, n v : ℕ) : ℝ)^r

theorem joint_zero {r : ℕ} (hr : ∑ v ∈ s, n v < r) : joint s n r = 0 := by
  have h : ∑ v ∈ s, (n v).descFactorial r = 0 := by
    exact sum_eq_zero fun v hv => Nat.descFactorial_eq_zero_iff_lt.mpr
      (lt_of_le_of_lt (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hv) hr)
  rw [joint, h, Nat.cast_zero, zero_div]

theorem joint_upper (r : ℕ) : joint s n r ≤ C s n r := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact Nat.cast_le.mpr (sum_le_sum fun v _ => Nat.descFactorial_le_pow (n v) r)

/-- The cost of excluding repeats is bounded by the sum over pairs of slots. -/
theorem loss (r : ℕ) :
    C s n (r+1) - joint s n (r+1) ≤
      ((r+1).choose 2 : ℝ) * (C s n r / ((∑ v ∈ s, n v : ℕ) : ℝ)) := by
  unfold C joint
  rw [← sub_div, div_div, ← pow_succ, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  rw [sub_le_iff_le_add']
  exact_mod_cast discarded s n r

theorem joint_bounds {r : ℕ} (hr : 0 < r) (hN : 0 < ∑ v ∈ s, n v) :
    (1 - (r.choose 2 : ℝ) * s.card / ((∑ v ∈ s, n v : ℕ) : ℝ)) * C s n r ≤
      joint s n r ∧ joint s n r ≤ C s n r := by
  refine ⟨?_, joint_upper s n r⟩
  rcases r with _ | r
  · omega
  have h := (loss s n r).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (adjacent_C s n r hN) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _))
  rw [sub_mul, one_mul, sub_le_comm]
  exact h.trans_eq (by ring)

end GrossCrossings.Directional.SignFiberSharedJoint
