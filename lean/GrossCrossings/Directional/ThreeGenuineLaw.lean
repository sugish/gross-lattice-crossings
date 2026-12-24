import GrossCrossings.Directional.ThreeWeakLaws

/-!
# Independence from the default probability measure

For countably supported samples the positive conditioning mass in the
box limit eventually selects the genuine pushforward. No convention at
earlier indices affects weak convergence.
-/

namespace GrossCrossings.Directional.ThreeGenuineLaw

open MeasureTheory ProbabilityTheory Filter Topology
open ThreeConditionalVector
variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ν : ι → ProbabilityMeasure Ω} {l : Filter ι} {D : Set Ω}
    {p : ℝ} {F : Fin 3 → Ω → ℝ}

/-- Eventually the entire measure equals the pushforward, simultaneously
for every Borel test set. -/
theorem actual_eventually
    (hsupp : ∀ᶠ i in l, ∃ S : Set Ω, S.Countable ∧ ∀ᵐ ω ∂(ν i : Measure Ω), ω ∈ S)
    (h : ThreeWeakLaws.Result ν l D p F) :
    ∀ᶠ i in l, 0 < (ν i : Measure Ω).real D ∧
      AEMeasurable (vector F) ((ν i : Measure Ω)[|D]) ∧
      (law (ν i) D F : Measure (Fin 3 → ℝ)) = ((ν i : Measure Ω)[|D]).map (vector F) := by
  filter_upwards [hsupp, h.1.2.1] with i hi hpos
  obtain ⟨S,hS,hmem⟩ := hi
  have hf : AEMeasurable (vector F) ((ν i : Measure Ω)[|D]) :=
    (ThreeFiniteSupport.aemeasurable hS hmem (vector F)).mono_ac cond_absolutelyContinuous
  exact ⟨hpos, hf, law_eq_map hpos hf⟩

/-- A replacement may use any probability measure at invalid indices,
even one depending on the index. -/
theorem arbitrary_default
    (hsupp : ∀ᶠ i in l, ∃ S : Set Ω, S.Countable ∧ ∀ᵐ ω ∂(ν i : Measure Ω), ω ∈ S)
    (h : ThreeWeakLaws.Result ν l D p F)
    (ρ : ι → ProbabilityMeasure (Fin 3 → ℝ))
    (hρ : ∀ i, 0 < (ν i : Measure Ω).real D →
      AEMeasurable (vector F) ((ν i : Measure Ω)[|D]) →
      (ρ i : Measure (Fin 3 → ℝ)) = ((ν i : Measure Ω)[|D]).map (vector F)) :
    Tendsto ρ l (𝓝 ThreeUniformCube.law) := by
  refine h.2.congr' ?_
  filter_upwards [actual_eventually hsupp h] with i hi
  exact Subtype.ext (hi.2.2.trans (hρ i hi.1 hi.2.1).symm)

end GrossCrossings.Directional.ThreeGenuineLaw
