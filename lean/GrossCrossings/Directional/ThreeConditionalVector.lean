import GrossCrossings.Directional.ThreeConditionalPortmanteau
import GrossCrossings.Directional.ThreePoweredBox

/-!
# The conditional distribution of three observables

The fallback at the origin makes the law total even when a finite sample
misses the conditioning event. Positive mass and almost-everywhere
measurability on the event suffice to recover the conditional pushforward.
-/

namespace GrossCrossings.Directional.ThreeConditionalVector

open MeasureTheory ProbabilityTheory Set ThreeConditionalPortmanteau

noncomputable section

variable {Ω : Type*}

/-- Assemble the three coordinates at one sample. -/
def vector (F : Fin 3 → Ω → ℝ) (x : Ω) : Fin 3 → ℝ := fun j => F j x

theorem preimage_box (F : Fin 3 → Ω → ℝ) (a b : Fin 3 → ℝ) :
    vector F ⁻¹' Icc a b = box F a b := by
  ext x
  change (a ≤ vector F x ∧ vector F x ≤ b) ↔ ∀ j, F j x ∈ Icc (a j) (b j)
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

variable [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω} {D : Set Ω} {F : Fin 3 → Ω → ℝ}

/-- Only the conditional pushforward is used when it is defined. -/
def law (ν : ProbabilityMeasure Ω) (D : Set Ω) (F : Fin 3 → Ω → ℝ) :
    ProbabilityMeasure (Fin 3 → ℝ) := by
  classical
  exact if h : 0 < (ν : Measure Ω).real D ∧
      AEMeasurable (vector F) ((ν : Measure Ω)[|D]) then
    let _ := cond_isProbabilityMeasure ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp h.1.ne')
    (⟨((ν : Measure Ω)[|D]).map (vector F), Measure.isProbabilityMeasure_map h.2⟩ :
      ProbabilityMeasure (Fin 3 → ℝ))
  else (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure (Fin 3 → ℝ))

theorem law_eq_map (hp : 0 < (ν : Measure Ω).real D)
    (hf : AEMeasurable (vector F) ((ν : Measure Ω)[|D])) :
    (law ν D F : Measure (Fin 3 → ℝ)) = ((ν : Measure Ω)[|D]).map (vector F) := by
  erw [law, dif_pos (And.intro hp hf)]
  rfl

theorem law_eq_dirac (h : ¬ (0 < (ν : Measure Ω).real D ∧
    AEMeasurable (vector F) ((ν : Measure Ω)[|D]))) :
    (law ν D F : Measure (Fin 3 → ℝ)) = Measure.dirac 0 := by
  erw [law, dif_neg h]
  rfl

/-- The law agrees with the sample-space conditional ratio on every closed box. -/
theorem real_Icc (hD : MeasurableSet D) (hp : 0 < (ν : Measure Ω).real D)
    (hf : AEMeasurable (vector F) ((ν : Measure Ω)[|D])) (a b : Fin 3 → ℝ) :
    (law ν D F : Measure (Fin 3 → ℝ)).real (Icc a b) = conditional ν D (box F a b) := by
  rw [law_eq_map hp hf]
  have h : (((ν : Measure Ω)[|D]).map (vector F)).real (Icc a b) =
      ((ν : Measure Ω)[|D]).real (box F a b) := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hf measurableSet_Icc,
      preimage_box, Measure.real]
  exact h.trans (ThreePoweredBox.conditional_real _ hD _)

/-- Lower boxes of the vector law, with measurability on the original sample space. -/
theorem real_box (hD : MeasurableSet D) (hp : 0 < (ν : Measure Ω).real D)
    (hf : AEMeasurable (vector F) (ν : Measure Ω)) (b : Fin 3 → ℝ) :
    (law ν D F : Measure (Fin 3 → ℝ)).real (Icc 0 b) =
      conditional ν D (box F (fun _ => 0) b) :=
  real_Icc hD hp (hf.mono_ac cond_absolutelyContinuous) 0 b

end

end GrossCrossings.Directional.ThreeConditionalVector
