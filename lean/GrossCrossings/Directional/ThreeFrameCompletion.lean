import GrossCrossings.Directional.ThreeNull
import Mathlib.Probability.ConditionalProbability

/-!
# Completing the sample space for marked frame events

A choice of shortest vectors may fail to be Borel measurable on the
exceptional null set. The Borel mean formula for primitive frames passes
to the completion. Conditioning on an originally measurable event then
gives the same mass to every set in either space.
-/

namespace GrossCrossings.Directional.ThreeFrameCompletion

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The completion changes neither the frame counts nor their integrals. -/
theorem frameMean_completion {frames : Ω → Set (ThreeNull.E × ThreeNull.E)}
    {κ : ℝ≥0∞} (hm : ThreeNull.FrameMean μ frames κ) :
    ThreeNull.FrameMean μ.completion frames κ := by
  let e : NullMeasurableSpace Ω μ → Ω := id
  have he : Measurable e := fun _ ht => ht.nullMeasurableSet
  have heq : μ.completion.map e = μ := by
    ext s hs
    rw [Measure.map_apply he hs]
    rfl
  intro s hs
  obtain ⟨hm', hi⟩ := hm s hs
  refine ⟨hm'.comp he, ?_⟩
  have h := lintegral_map hm' he (μ := μ.completion)
  rw [heq] at h
  exact h.symm.trans hi

theorem finite_completion (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsFiniteMeasure μ.completion := ⟨measure_lt_top μ Set.univ⟩

theorem probability_completion (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨measure_univ (μ := μ)⟩

/-- Only the conditioning set needs to be measurable before completion. -/
theorem cond_completion {D : Set Ω} (hD : MeasurableSet D) (A : Set Ω) :
    μ.completion[|D] A = μ[|D] A := by
  rw [cond_apply (Ω := NullMeasurableSpace Ω μ) (hD.nullMeasurableSet (μ := μ))
    μ.completion A, cond_apply hD μ A]
  rfl

theorem cond_real_completion {D : Set Ω} (hD : MeasurableSet D) (A : Set Ω) :
    (μ.completion[|D]).real A = (μ[|D]).real A :=
  congrArg ENNReal.toReal (cond_completion (μ := μ) hD A)

end GrossCrossings.Directional.ThreeFrameCompletion
