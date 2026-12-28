import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Transferring an invariant event from shape convergence

Only the pushforwards to the quotient converge weakly. If the event is
saturated, the inverse images of the interior and the closure of its
image are the interior and the closure of the event. These two Borel
sets downstairs suffice for Portmanteau, even if the original event
itself is not assumed measurable. The values on arbitrary sets are the
outer measures used by Mathlib.
-/

namespace GrossCrossings.Directional.ThreeShapeEvent

open MeasureTheory Set Filter Topology

variable {Ω X ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [HasOuterApproxClosed X] {π : Ω → X} {L : Filter ι}
  {νs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω} {A : Set Ω}

/-- Shape convergence suffices for the real masses of saturated events
whose boundary has zero limiting mass upstairs. -/
theorem tendsto_real (hπ : IsOpenQuotientMap π) (hπm : Measurable π)
    (h : Tendsto (fun i => (νs i).map hπm.aemeasurable) L (𝓝 (μ.map hπm.aemeasurable)))
    (hsat : ∀ a b, π a = π b → (a ∈ A ↔ b ∈ A))
    (hA : (μ : Measure Ω) (frontier A) = 0) :
    Tendsto (fun i => (νs i : Measure Ω).real A) L (𝓝 ((μ : Measure Ω).real A)) := by
  let B := π '' A
  have he : π ⁻¹' B = A := by
    ext b
    constructor
    · rintro ⟨a, ha, e⟩
      exact (hsat a b e).mp ha
    · exact fun hb => ⟨b, hb, rfl⟩
  have hb : (μ.map hπm.aemeasurable : Measure X) (frontier B) = 0 := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hπm isClosed_frontier.measurableSet,
      hπ.isOpenMap.preimage_frontier_eq_frontier_preimage hπ.continuous, he]
    exact hA
  have lower := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (measure_mono_null frontier_interior_subset hb)
  have upper := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (measure_mono_null frontier_closure_subset hb)
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hπm isOpen_interior.measurableSet,
    hπ.isOpenMap.preimage_interior_eq_interior_preimage hπ.continuous, he,
    measure_congr (interior_ae_eq_of_null_frontier hA)] at lower
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hπm isClosed_closure.measurableSet,
    hπ.isOpenMap.preimage_closure_eq_closure_preimage hπ.continuous, he,
    measure_congr (closure_ae_eq_of_null_frontier hA)] at upper
  have ht : Tendsto (fun i => (νs i : Measure Ω) A) L (𝓝 ((μ : Measure Ω) A)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
      (fun _ => measure_mono interior_subset) (fun _ => measure_mono subset_closure)
  exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure Ω) A)).comp ht

end GrossCrossings.Directional.ThreeShapeEvent
