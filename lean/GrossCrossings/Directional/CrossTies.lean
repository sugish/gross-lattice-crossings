import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity

/-!
# Weighting choices in the lowest occupied prime cell

The finite set S represents the distinct primes in the lowest cell.
The choices of higher primes and all the other cuts must be fixed.
Boundary errors and the cost of repetitions in S are analytic inputs.
-/

open Finset

namespace GrossCrossings.Directional.CrossTies

noncomputable section

theorem weighted_choose {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    (m.choose k : ℝ) * ((k : ℝ) / m) = ((m-1).choose (k-1) : ℝ) := by
  rw [← mul_div_assoc, div_eq_iff (show (m:ℝ) ≠ 0 by positivity), mul_comm _ (m:ℝ)]
  cases m with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ k =>
      exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm

/-- The order condition for a chosen set A and its complementary cell. -/
def ordered (S : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard k).filter fun A => ∃ p ∈ A, ∀ q ∈ S \ A, p ≤ q

theorem ordered_eq (S : Finset ℕ) (k : ℕ) (hS : S.Nonempty) :
    ordered S k = (S.powersetCard k).filter ({S.min' hS} ⊆ ·) := by
  ext A
  simp only [ordered, mem_filter, singleton_subset_iff]
  constructor
  · rintro ⟨ha,p,hp,hord⟩
    refine ⟨ha, ?_⟩
    by_contra h
    have hmin : S.min' hS ≤ p := min'_le S p ((mem_powersetCard.mp ha).1 hp)
    have hmax := hord (S.min' hS) (mem_sdiff.mpr ⟨min'_mem S hS,h⟩)
    exact h ((le_antisymm hmax hmin) ▸ hp)
  · rintro ⟨ha,h⟩
    exact ⟨ha, S.min' hS, h, fun q hq => min'_le S q (mem_sdiff.mp hq).1⟩

theorem ordered_card (S : Finset ℕ) (k : ℕ) (hS : S.Nonempty) (hk : 0 < k) :
    (ordered S k).card = (S.card-1).choose (k-1) := by
  rw [ordered_eq S k hS]
  have hsub : {S.min' hS} ⊆ S := singleton_subset_iff.mpr (min'_mem S hS)
  simpa using card_filter_powersetCard_subset {S.min' hS} S k hsub (by rw [card_singleton]; omega)

/-- Both halves contain a prime precisely in the range used by the extra boxes. -/
theorem both_occupied {S A : Finset ℕ} {k : ℕ} (hk : 0 < k) (hks : k < S.card)
    (ha : A ∈ S.powersetCard k) : A.Nonempty ∧ (S \ A).Nonempty := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  rw [← card_pos, ← card_pos, card_sdiff_of_subset hs, hc]
  exact ⟨hk,Nat.sub_pos_of_lt hks⟩

/-- Summing the actual multiplicity weights counts exactly the choices
satisfying the least-prime order test. -/
theorem tied_cell_count (S : Finset ℕ) (k : ℕ) (hk : 0 < k) (hks : k < S.card) :
    (∑ A ∈ S.powersetCard k, (A.card : ℝ) / ((A.card : ℝ) + (S \ A).card)) =
      ((ordered S k).card : ℝ) := by
  have hm : 0 < S.card := lt_trans hk hks
  calc
    _ = ∑ _A ∈ S.powersetCard k, (k : ℝ) / S.card := by
      refine sum_congr rfl ?_
      intro A ha
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
      rw [← Nat.cast_add, card_sdiff_of_subset hs, Nat.add_sub_of_le (card_le_card hs), hc]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_powersetCard, weighted_choose hm hk,
          ordered_card S k (card_pos.mp hm) hk]

end
end GrossCrossings.Directional.CrossTies
