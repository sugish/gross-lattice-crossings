import GrossCrossings.Directional.SignFiberDiskEvent
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Count normalized signed disk hits on an arbitrary finite index type

Pinning one coordinate gives a uniform finite bound. The hit count is
measurable as a function of the height even outside the reduced domain.
The latter assertion uses the totalized division operation on the reals.
-/

namespace GrossCrossings.Directional.SignFiberAllHits

open Finset MeasureTheory SignFiberGrid SignFiberDiskEvent
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] (N : ι → ℕ) (i : ι) (x : ∀ j, Point (N j))

/-- Each normalized sign row is counted once, even if its location coincides
with that of another row. -/
def allHits (s β u t₁ t₂ : ℝ) : Finset (ι → Bool) :=
  univ.filter fun τ => τ i = true ∧ signedHit N x s β u t₁ t₂ τ

/-- Delete the pinned coordinate to inject the hits into the remaining labels. -/
theorem card_le (s β u t₁ t₂ : ℝ) :
    (allHits N i x s β u t₁ t₂).card ≤ 2 ^ ((univ : Finset ι).card - 1) := by
  let J := (univ : Finset ι).erase i
  let forget (τ : ι → Bool) (j : ↥J) := τ j.val
  have h : (allHits N i x s β u t₁ t₂).card ≤ (univ : Finset (↥J → Bool)).card := by
    refine card_le_card_of_injOn forget (fun _ _ => mem_univ _) ?_
    intro τ hτ σ hσ he
    funext j
    by_cases hj : j = i
    · rw [hj, (mem_filter.mp hτ).2.1, (mem_filter.mp hσ).2.1]
    · exact congrFun he ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩⟩
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    show J.card = (univ : Finset ι).card - 1 from card_erase_of_mem (mem_univ i)] at h
  exact h

/-- A countable union over integral translates, valid for every real height. -/
theorem hit_measurable (u : ℝ) {β t₁ t₂ : ℝ → ℝ}
    (hβ : Measurable β) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) (τ : ι → Bool) :
    MeasurableSet {s : ℝ | signedHit N x s (β s) u (t₁ s) (t₂ s) τ} := by
  unfold signedHit SignFiberMetric.Hit
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hx := (ht₁.add (measurable_const (a := signed τ (fun l => a (x l))))).sub
    (measurable_const (a := (j : ℝ)))
  have hy := (ht₂.add (measurable_const (a := signed τ (fun l => b (x l))))).sub
    (measurable_const (a := (k : ℝ)))
  have h₁ := (measurable_id.mul (hx.add (hβ.mul hy))).pow_const 2
  have h₂ := (hy.div measurable_id).pow_const 2
  exact measurableSet_le (h₁.add h₂).sqrt measurable_const

/-- The integer-valued statistic on all heights. -/
theorem card_measurable (u : ℝ) {β t₁ t₂ : ℝ → ℝ}
    (hβ : Measurable β) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) :
    Measurable (fun s => (allHits N i x s (β s) u (t₁ s) (t₂ s)).card) := by
  simp only [allHits, card_filter]
  apply Finset.measurable_fun_sum
  intro τ _
  apply Measurable.ite _ measurable_const measurable_const
  by_cases hτ : τ i = true
  · simp only [hτ, true_and]
    exact hit_measurable N x u hβ ht₁ ht₂ τ
  · simp [hτ]

end

end GrossCrossings.Directional.SignFiberAllHits
