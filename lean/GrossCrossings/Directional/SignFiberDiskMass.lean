import GrossCrossings.Directional.SignFiberDiskEvent
import GrossCrossings.Directional.SignFiberAverageRows
import GrossCrossings.Directional.SignFiberMultiplicity

/-!
# Averaging actual disk counts over the primitive tuples of a pattern

The external rows are a fixed finite set U. Its cardinality suffices
for the normalization identity. That identity alone does not certify
that U contains a representative of every external class. Everything
here is at a fixed shape and shift, before any integration in s.
-/

namespace GrossCrossings.Directional.SignFiberDiskMass

open Finset SignFiberDiskEvent SignFiberAverageRows SignFiberAssembly
  SignFiberVerticalPattern SignFiberMultiplicity

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → ℕ} {J : Finset ι} {r : ℕ}

/-- The factor converting normalized disk fractions to actual counts is
M W^j. The sum over external orientations has already become an average.
There is no geometric separation condition for this finite identity. -/
theorem disk_average (U : Finset (↥Jᶜ → Bool))
    (hU : U.card = 2 ^ ((univ : Finset ι).card - J.card - 1))
    (hJ : J ≠ univ) (hr : 0 < r) (hN : ∀ i, 3 ≤ N i) (s β u t₁ t₂ : ℝ) :
    (∑ q : ↥(event N J), ∑ σ ∈ U,
        ((diskHits N J σ q.val s β u t₁ t₂).card.descFactorial r : ℝ)) /
      ((event N J).card : ℝ) =
    M (univ : Finset ι) * w r ^ J.card *
      avg U (fun σ => diskMean N J σ s β u t₁ t₂ r) := by
  have hj : J.card < (univ : Finset ι).card :=
    card_lt_card ⟨subset_univ J, fun h => hJ (Finset.Subset.antisymm (subset_univ J) h)⟩
  have hs := power_scale (I := (univ : Finset ι)) (R := U) (j := J.card) hr
    (by rw [hU, ← pow_add, show (univ : Finset ι).card - J.card - 1 + J.card =
      (univ : Finset ι).card - 1 by omega])
  have hU' : 0 < (U.card : ℝ) := by rw [hU]; positivity
  have he : 0 < ((event N J).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (event_nonempty N hN J)
  rw [← hs, Finset.sum_comm, avg]
  unfold diskMean
  simp_rw [← Finset.sum_div]
  field_simp

/-- One all-free fiber has at most M hits. The paper's upper bound
holds for any finite sample space, including the empty one, and r=0. -/
theorem all_free_average {α : Type*} [Fintype α] (m r : ℕ) (n : α → ℕ)
    (hn : ∀ x, n x ≤ 2 ^ (m - 1)) :
    (∑ x, ((n x).descFactorial r : ℝ)) / (Fintype.card α : ℝ) ≤
      (2 : ℝ) ^ (m - 1) * w r ^ m := by
  have hp : 0 ≤ (2 : ℝ) ^ (m - 1) * w r ^ m := by unfold w; positivity
  by_cases h : Fintype.card α = 0
  · rw [h, Nat.cast_zero, div_zero]
    exact hp
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  apply (div_le_iff₀ hc).mpr
  rw [mul_comm _ (Fintype.card α : ℝ), ← card_univ, ← nsmul_eq_mul, ← sum_const]
  apply Finset.sum_le_sum
  intro x _
  have hb := SignFiberMultiplicity.sum_le (I := range m) (R := ({()} : Finset Unit))
    (j := m - 1) (fun _ => n x) r (by simp) (fun _ _ => hn x)
  rw [sum_singleton, M, card_range] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by unfold w; exact one_le_pow₀ (by norm_num)) (Nat.sub_le m 1))
    (by positivity))

/-- The all-free probability is averaged over its own primitive event. -/
theorem all_free_event (N : ι → ℕ) (r : ℕ) (n : ↥(event N univ) → ℕ)
    (hn : ∀ x, n x ≤ 2 ^ ((univ : Finset ι).card - 1)) :
    (∑ x, ((n x).descFactorial r : ℝ)) / ((event N univ).card : ℝ) ≤
      M (univ : Finset ι) * w r ^ (univ : Finset ι).card := by
  simpa only [Fintype.card_coe, M] using all_free_average (univ : Finset ι).card r n hn

end
end GrossCrossings.Directional.SignFiberDiskMass
