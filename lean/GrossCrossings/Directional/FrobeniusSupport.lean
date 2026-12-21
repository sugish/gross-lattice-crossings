import GrossCrossings.Directional.FrobeniusBoxSum
import GrossCrossings.Directional.FrobeniusBudget
import GrossCrossings.Directional.FrobeniusGrouped
import GrossCrossings.Directional.FrobeniusRows
import GrossCrossings.Directional.FrobeniusWeight

/-!
# Uniform estimates on the supported dyadic weight

Apply the ungrouped geometric bound to small divisors. For large
divisors, even one supported box forces the cutoff, and grouping by
total exponent loses only n - 2 logarithms.
-/

namespace GrossCrossings.Directional.FrobeniusSupport

variable {ι : Type*} [Fintype ι]

/-- A fixed divisor costs either an absolute dimensional constant or
a logarithmic factor in the restricted range √Y ≤ k ≤ Y^n. -/
theorem sum_le (hn : 2 ≤ Fintype.card ι) {Y : ℝ} {k : ℕ}
    (hY : 0 < Y) (hk : 0 < k) (S : Finset (ι → ℕ)) :
    (∑ j ∈ S, W Y k j) ≤ (2 * (Fintype.card ι : ℝ)) ^ Fintype.card ι ∨
    ((k : ℝ) ≤ Y ^ Fintype.card ι ∧ Y ≤ (k : ℝ) ^ 2 ∧
      (∑ j ∈ S, W Y k j) ≤
        FrobeniusGrouped.C (Fintype.card ι) * (1 + Real.log k) ^ (Fintype.card ι - 2)) := by
  classical
  have hn' : 0 < Fintype.card ι := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp hn'
  let P := fun j : ι → ℕ => (∀ i, 2 ^ j i ≤ k) ∧
    ∃ i, (k : ℝ) * 2 ^ j i ≤ Y * 2 ^ ((↑(∑ a, j a) : ℝ) / Fintype.card ι)
  have he : (∑ j ∈ S, W Y k j) =
      ∑ j ∈ S.filter P, (k : ℝ) / (Y * 2 ^ ((↑(∑ a, j a) : ℝ) / Fintype.card ι)) := by
    rw [Finset.sum_filter]
    rfl
  rw [he]
  by_cases hsmall : (k : ℝ) ^ 2 ≤ Y
  · exact Or.inl (FrobeniusBoxSum.small_divisor_bound _ hk hsmall)
  by_cases h : (S.filter P).Nonempty
  · obtain ⟨j, hj⟩ := h
    obtain ⟨hb, hi⟩ := (Finset.mem_filter.mp hj).2
    exact Or.inr ⟨FrobeniusRows.divisor_cutoff hk hn hY.le
      (FrobeniusBudget.J_pow hn'.ne' Y j) hb hi, le_of_not_ge hsmall,
      FrobeniusGrouped.sum_le hn hY hk _ (fun _ ha => (Finset.mem_filter.mp ha).2)⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    positivity

end GrossCrossings.Directional.FrobeniusSupport
