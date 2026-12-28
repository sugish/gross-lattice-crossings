import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Observables on a countably supported arithmetic sample

The sample weights can be unequal. Its support may include ties, and
off the support the observable can be specified arbitrarily.
-/

namespace GrossCrossings.Directional.ThreeFiniteSupport

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} {S : Set Ω}

/-- The zero extension from a countable set is measurable because
each preimage or its complement is countable. -/
theorem of_countable {E : Type*} [MeasurableSpace E] [Zero E]
    (h : S.Countable) (ha : ∀ᵐ x ∂μ, x ∈ S) (f : Ω → E) :
    AEMeasurable f μ := by
  refine ⟨S.indicator f, ?_, ?_⟩
  · intro t _
    by_cases ht : (0 : E) ∈ t
    · rw [← compl_compl (S.indicator f ⁻¹' t)]
      apply MeasurableSet.compl
      apply Set.Countable.measurableSet
      apply h.mono
      intro x hx
      by_contra hxs
      exact hx (show S.indicator f x ∈ t by rw [indicator_of_notMem hxs]; exact ht)
    · apply Set.Countable.measurableSet
      apply h.mono
      intro x hx
      by_contra hxs
      change S.indicator f x ∈ t at hx
      rw [indicator_of_notMem hxs] at hx
      exact ht hx
  · filter_upwards [ha] with x hx
    exact (indicator_of_mem hx f).symm

/-- Countably supported laws for the three coordinates of a box. -/
theorem aemeasurable (h : S.Countable) (ha : ∀ᵐ x ∂μ, x ∈ S)
    (f : Ω → Fin 3 → ℝ) : AEMeasurable f μ :=
  of_countable h ha f

/-- The finite case includes both arithmetic weighting schemes. -/
theorem aemeasurable_finite (h : S.Finite) (ha : ∀ᵐ x ∂μ, x ∈ S)
    (f : Ω → Fin 3 → ℝ) : AEMeasurable f μ :=
  aemeasurable h.countable ha f

end GrossCrossings.Directional.ThreeFiniteSupport
