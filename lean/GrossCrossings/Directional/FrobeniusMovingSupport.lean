import GrossCrossings.Directional.FrobeniusMovingCount
import GrossCrossings.Directional.FrobeniusSupport

/-!
# Supported weights over a moving dyadic threshold

The grouped estimate for a divisor k is needed only when
1 ≤ Y/2^i ≤ k². Counting those indices costs one logarithm.
-/

namespace GrossCrossings.Directional.FrobeniusMovingSupport

open Finset FrobeniusSupport

noncomputable def K (n : ℕ) : ℝ := FrobeniusMovingCount.K * FrobeniusGrouped.C n

theorem K_nonneg (n : ℕ) : 0 ≤ K n :=
  mul_nonneg FrobeniusMovingCount.K_nonneg (FrobeniusGrouped.C_nonneg n)

/-- A uniform total over N successive thresholds with the dyadic box set fixed. -/
theorem total {ι : Type*} [Fintype ι] {Y : ℝ} {k : ℕ}
    (hn : 2 ≤ Fintype.card ι) (hY : 0 < Y) (hk : 0 < k)
    (S : Finset (ι → ℕ)) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ S, W (Y / 2 ^ i) k j) ≤
      N * (2 * (Fintype.card ι : ℝ)) ^ Fintype.card ι +
        K (Fintype.card ι) * (1 + Real.log k) ^ (Fintype.card ι - 1) := by
  let n := Fintype.card ι
  let P := fun i : ℕ => 1 ≤ Y / 2 ^ i ∧ Y / 2 ^ i ≤ (k : ℝ) ^ 2
  let a := (2 * (n : ℝ)) ^ n
  let b := FrobeniusGrouped.C n * (1 + Real.log k) ^ (n - 2)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b :=
    mul_nonneg (FrobeniusGrouped.C_nonneg n)
      (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hk')) _)
  have hcount := FrobeniusMovingCount.count hY hk ((range N).filter P)
    (fun _ hi => (mem_filter.mp hi).2)
  calc
    _ ≤ ∑ i ∈ range N, (a + if P i then b else 0) := by
      apply sum_le_sum
      intro i _
      have hpos : 0 < Y / 2 ^ i := by positivity
      rcases FrobeniusSupport.sum_le hn hpos hk S with hs | ⟨hlo, hhi, hs⟩
      · exact hs.trans (le_add_of_nonneg_right (by split <;> first | exact hb | exact le_rfl))
      · have hp : P i := by
          refine ⟨le_of_not_gt ?_, hhi⟩
          intro hlt
          exact (pow_lt_one₀ hpos.le hlt (show Fintype.card ι ≠ 0 by omega)).not_ge
            (hk'.trans hlo)
        rw [if_pos hp]
        exact hs.trans (le_add_of_nonneg_left ha)
    _ = N * a + (((range N).filter P).card : ℝ) * b := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, card_range]
    _ ≤ N * a + FrobeniusMovingCount.K * (1 + Real.log k) * b :=
      add_le_add_right (mul_le_mul_of_nonneg_right hcount hb) _
    _ = _ := by
      change _ = N * a + K n * (1 + Real.log k) ^ (n - 1)
      rw [show n - 1 = n - 2 + 1 by unfold n; omega, pow_succ]
      unfold K b
      ring

end GrossCrossings.Directional.FrobeniusMovingSupport
