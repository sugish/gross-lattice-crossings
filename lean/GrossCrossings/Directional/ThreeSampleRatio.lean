import GrossCrossings.Directional.ThreeEmpiricalBox
import GrossCrossings.Directional.ThreeMarkedTransfer

/-!
# Conditional box limits stated entirely as counts

Every input index contributes once, including repeated observations.
The sample size may vary, and the nonempty denominator conclusion
holds eventually independently of the box.
-/

namespace GrossCrossings.Directional.ThreeSampleRatio

open MeasureTheory Filter Topology Set ThreeConditionalPortmanteau ThreeEmpiricalBox

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {I : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {x : ∀ i, I i → Ω} {l : Filter ι} {D : Set Ω} {p : ℝ} {F : Fin 3 → Ω → ℝ}

/-- The unrestricted frequency, existence in the conditioning sample,
and the conditional frequencies of all fixed lower boxes. -/
theorem transfer (h : ThreeMarkedTransfer.BoxLimit (fun i => law (x i)) l D p F) :
    Tendsto (fun i => (hits (x i) D : ℝ) / Fintype.card (I i)) l (𝓝 p) ∧
    (∀ᶠ i in l, ∃ j, x i j ∈ D) ∧
    ∀ b : Fin 3 → ℝ, (∀ j, b j ∈ Icc 0 1) →
      Tendsto (fun i => (hits (x i) (D ∩ box F (fun _ => 0) b) : ℝ) / hits (x i) D)
        l (𝓝 (∏ j, b j)) := by
  refine ⟨?_, eventually_exists h.2.1, fun b hb => ?_⟩
  · simpa only [real_law] using h.1
  · exact (ThreeEmpiricalBox.transfer h.2.1 (h.2.2 b hb)).2

end

end GrossCrossings.Directional.ThreeSampleRatio
