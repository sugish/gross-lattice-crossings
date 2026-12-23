import GrossCrossings.Directional.ThreePrimitiveLaw

/-! # Measurable plane counts from the ordered primitive-pair formula

A bounded reduction sector contains finitely many frames of a discrete
lattice. Its count is measurable, and the plane count agrees almost
everywhere with its quotient by four. Completeness is needed only to
promote the almost-everywhere statement to measurability of the actual
plane count. All ordered real cutoffs are covered at once.
-/

namespace GrossCrossings.Directional.ThreePlaneMeasurable

noncomputable section

open MeasureTheory Filter ThreeIncidence ThreePrimitiveLaw ThreeFrameRealization
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] {μ : Measure Ω} {c : ℝ≥0∞}

/-- A closed reduction sector is a Borel test for the primitive formula. -/
theorem measurable_frames (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) c) (a b : ℝ) :
    Measurable (fun ω => (frames (Λ ω) a b).ncard) := by
  let f := fun ω => Measure.count (primitive (Λ ω) ∩ sector a b)
  have hf : Measurable f := (hm _ (sector_closed a b).measurableSet).1
  have he (ω : Ω) : f ω = ((frames (Λ ω) a b).ncard : ℝ≥0∞) := by
    dsimp only [f]
    rw [← frames_eq, Measure.count_apply_finite _ (finite_frames _ _ _),
      Set.ncard_eq_toFinset_card _ (finite_frames _ _ _)]
  apply measurable_to_countable'
  intro n
  have hs : (fun ω => (frames (Λ ω) a b).ncard) ⁻¹' {n} = f ⁻¹' {(n : ℝ≥0∞)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, he, Nat.cast_inj]
  rw [hs]
  exact hf (measurableSet_singleton _)

/-- This part does not require a complete measure. -/
theorem aemeasurable_planes (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) c)
    {a b : ℝ} (hab : a ≤ b) :
    AEMeasurable (fun ω => (ThreePlaneUnique.planes (Λ ω) a b).ncard) μ := by
  have hf : Measurable (fun ω => (frames (Λ ω) a b).ncard / 4) :=
    (measurable_of_countable (fun n : ℕ => n / 4)).comp (measurable_frames Λ hm a b)
  refine hf.aemeasurable.congr ?_
  filter_upwards [ae_regular Λ hm a b] with ω hω
  rw [count_frames hab hω.1, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

/-- Supply the plane-measurability input to the joint distribution law
on a completed probability space. -/
theorem planeMeasurable [μ.IsComplete] (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) c) :
    ThreeJointLaw.PlaneMeasurable Λ := by
  intro a b hab
  exact (aemeasurable_planes Λ hm hab).nullMeasurable.measurable_of_complete

end

end GrossCrossings.Directional.ThreePlaneMeasurable
