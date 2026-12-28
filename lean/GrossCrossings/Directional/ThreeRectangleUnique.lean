import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniqueness from the ordered lower rectangles

The measures need only be finite on a sequence of diagonal lower
rectangles. No global finiteness or hypothesis about atoms is needed.
-/

namespace GrossCrossings.Directional.ThreeRectangleUnique

open MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {μ ν : Measure (ℝ × ℝ)}

/-- The cone of ordered nonnegative lengths. Both boundaries are retained. -/
theorem measurable_cone :
    MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd)

/-- On the cone, the second cutoff already bounds the first length. -/
theorem clip (hμ : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ p.1 ≤ p.2) (a b : ℝ) :
    μ (Iic (a, b)) = μ (Iic (min a b, b)) := by
  apply measure_congr
  filter_upwards [hμ] with p hp
  apply propext
  change (p.1 ≤ a ∧ p.2 ≤ b) ↔ (p.1 ≤ min a b ∧ p.2 ≤ b)
  exact ⟨fun h => ⟨le_min h.1 (hp.2.trans h.2), h.2⟩,
    fun h => ⟨h.1.trans (min_le_left _ _), h.2⟩⟩

theorem left_negative (hμ : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ p.1 ≤ p.2)
    {a : ℝ} (ha : a < 0) (b : ℝ) : μ (Iic (a, b)) = 0 := by
  rw [← measure_empty (μ := μ)]
  apply measure_congr
  filter_upwards [hμ] with p hp
  apply propext
  exact ⟨fun h => (ha.not_ge (hp.1.trans h.1)).elim, fun h => h.elim⟩

/-- From ordered nonnegative endpoints to all lower rectangles. -/
theorem all_rectangles (hμ : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ p.1 ≤ p.2)
    (hν : ∀ᵐ p ∂ν, 0 ≤ p.1 ∧ p.1 ≤ p.2)
    (heq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → μ (Iic (a, b)) = ν (Iic (a, b)))
    (a b : ℝ) : μ (Iic (a, b)) = ν (Iic (a, b)) := by
  rw [clip hμ a b, clip hν a b]
  rcases lt_or_ge (min a b) 0 with h | h
  · rw [left_negative hμ h, left_negative hν h]
  exact heq _ _ h (min_le_right _ _)

/-- One finite diagonal exhaustion suffices to identify both measures.
The lower rectangles form a generating π-system for the plane. -/
theorem ext_of_diagonal
    (hfin : ∀ n : ℕ, μ (Iic ((n : ℝ), (n : ℝ))) ≠ ∞)
    (heq : ∀ a b : ℝ, μ (Iic (a, b)) = ν (Iic (a, b))) : μ = ν := by
  let C : Set (Set ℝ) := range Iic
  have hC : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Iic ℝ).symm
  have hs : IsCountablySpanning C := by
    refine ⟨fun n : ℕ => Iic (n : ℝ), fun n => ⟨n, rfl⟩, iUnion_eq_univ_iff.mpr ?_⟩
    intro x
    exact exists_nat_ge x
  refine Measure.ext_of_generateFrom_of_iUnion _
    (fun n : ℕ => Iic ((n : ℝ), (n : ℝ)))
    (generateFrom_eq_prod hC hC hs hs).symm (isPiSystem_Iic.prod isPiSystem_Iic)
    (iUnion_eq_univ_iff.mpr ?_) ?_ hfin ?_
  · intro p
    obtain ⟨n, hn⟩ := exists_nat_ge (max p.1 p.2)
    exact ⟨n, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn⟩
  · intro n
    exact ⟨_, ⟨n, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact heq a b

/-- For ordered lengths, only cutoffs with `0 ≤ a ≤ b` need to be tested. -/
theorem ext (hμ : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ p.1 ≤ p.2)
    (hν : ∀ᵐ p ∂ν, 0 ≤ p.1 ∧ p.1 ≤ p.2)
    (hfin : ∀ a b : ℝ, 0 ≤ a → a ≤ b → μ (Iic (a, b)) ≠ ∞)
    (heq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → μ (Iic (a, b)) = ν (Iic (a, b))) :
    μ = ν :=
  ext_of_diagonal (fun n => hfin n n (Nat.cast_nonneg n) le_rfl)
    (all_rectangles hμ hν heq)

end

end GrossCrossings.Directional.ThreeRectangleUnique
