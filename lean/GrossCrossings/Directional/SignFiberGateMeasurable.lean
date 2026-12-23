import GrossCrossings.Directional.SignFiberDyadicThreshold
import GrossCrossings.Directional.SignFiberAllHits
import GrossCrossings.Directional.SignFiberPins

/-!
# Measurable disk tail tests

All tests include equality, including at threshold zero. Measurability
holds on the entire real line, before imposing geometric separation.
The single-row average and the indicator applied to a sum over pinned
rows are distinct functions.
-/

namespace GrossCrossings.Directional.SignFiberGateMeasurable

open Finset MeasureTheory SignFiberGrid SignFiberVerticalPattern SignFiberVerticalSection
  SignFiberDiskEvent SignFiberDyadicThreshold SignFiberPins

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ) (J : Finset ι)
  (σ : ↥Jᶜ → Bool) (o : ↥Jᶜ) {β t₁ t₂ : ℝ → ℝ}

/-- A closed integer threshold, with no exceptional level. -/
theorem gate_measurable {f : ℝ → ℕ} (n : ℕ) (hf : Measurable f) :
    Measurable (fun s => if n ≤ f s then (1:ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_const hf) measurable_const measurable_const

theorem measurable_diskHits (q : ∀ i, Point (N i)) (u : ℝ)
    (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂) :
    Measurable (fun s => (diskHits N J σ q s (β s) u (t₁ s) (t₂ s)).card) := by
  simp only [diskHits, card_filter]
  apply Finset.measurable_fun_sum
  intro τ _
  exact Measurable.ite (SignFiberAllHits.hit_measurable N q u hβ h₁ h₂ _)
    measurable_const measurable_const

/-- The pinned external rows are added before applying the threshold. -/
theorem pins_measurable (q : ∀ i, Point (N i)) (u : ℝ) (n : ℕ)
    (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂) :
    Measurable (fun s => if n ≤ ∑ τ ∈ pins o,
      (diskHits N J τ q s (β s) u (t₁ s) (t₂ s)).card then (1:ℝ) else 0) := by
  apply gate_measurable
  apply Finset.measurable_fun_sum
  intro τ _
  exact measurable_diskHits N J τ q u hβ h₁ h₂

/-- A single pinned sign row, averaged over the original event. -/
theorem eventFreq_measurable (u : ℝ) (n : ℕ)
    (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂) :
    Measurable (fun s => (∑ q : ↥(event N J),
      if n ≤ (diskHits N J σ q.val s (β s) u (t₁ s) (t₂ s)).card then (1:ℝ) else 0) /
        (event N J).card) := by
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro q _
  exact gate_measurable n (measurable_diskHits N J σ q.val u hβ h₁ h₂)

/-- Average over the possible horizontal resamplings of a fixed inside
point, with the outside point fixed. -/
theorem measurable_diskTail (y : Inside (orders N J)) (x : ↥(outside (orders N Jᶜ)))
    (u : ℝ) (n : ℕ) (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂) :
    Measurable (fun s => diskTail N J σ y x s (β s) u (t₁ s) (t₂ s) n) := by
  unfold diskTail
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro w _
  apply gate_measurable
  unfold SignFiberDyadicThreshold.count
  exact measurable_diskHits N J σ _ u hβ h₁ h₂

/-- The denominator is allowed to vanish. Real division then returns zero. -/
theorem twoMean_measurable
    {f : ℝ → Inside (orders N J) → ↥(outside (orders N Jᶜ)) → ℝ}
    (hf : ∀ y x, Measurable (fun s => f s y x)) :
    Measurable (fun s => (∑ y, (∑ x, f s y x) / (outside (orders N Jᶜ)).card) /
        Fintype.card (Inside (orders N J))) := by
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro y _
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro x _
  exact hf y x

theorem twoMean_diskTail (u : ℝ) (n : ℕ)
    (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂) :
    Measurable (fun s => (∑ y : Inside (orders N J),
      (∑ x : ↥(outside (orders N Jᶜ)), diskTail N J σ y x s (β s) u (t₁ s) (t₂ s) n) /
        (outside (orders N Jᶜ)).card) / Fintype.card (Inside (orders N J))) :=
  twoMean_measurable N J (f := fun s y x => diskTail N J σ y x s (β s) u (t₁ s) (t₂ s) n)
    (fun y x => measurable_diskTail N J σ y x u n hβ h₁ h₂)

theorem twoMean_pins (u : ℝ) (n : ℕ)
    (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂) :
    Measurable (fun s => (∑ y : Inside (orders N J),
      (∑ x : ↥(outside (orders N Jᶜ)), if n ≤ ∑ τ ∈ pins o,
        (diskHits N J τ (eventEquiv N J (y,x)).val s (β s) u (t₁ s) (t₂ s)).card
          then (1:ℝ) else 0) / (outside (orders N Jᶜ)).card) /
            Fintype.card (Inside (orders N J))) :=
  twoMean_measurable N J (f := fun s y x => if n ≤ ∑ τ ∈ pins o,
    (diskHits N J τ (eventEquiv N J (y,x)).val s (β s) u (t₁ s) (t₂ s)).card
      then (1:ℝ) else 0) (fun y x =>
        pins_measurable N J o (eventEquiv N J (y,x)).val u n hβ h₁ h₂)

end
end GrossCrossings.Directional.SignFiberGateMeasurable
