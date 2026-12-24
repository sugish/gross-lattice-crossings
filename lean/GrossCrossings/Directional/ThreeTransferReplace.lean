import GrossCrossings.Directional.ThreeMarkReplacement
import GrossCrossings.Directional.ThreeTripleBox

/-!
# Transferring a lower-box limit from a local mark to the actual mark

Agreement on the open set G suffices. Within the conditioning event D,
the exceptional set is closed and null for the limit, even if it carries
positive mass in the approximating samples.
-/

namespace GrossCrossings.Directional.ThreeTransferReplace

open MeasureTheory Filter Topology Set ThreeConditionalPortmanteau

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {μ : ProbabilityMeasure Ω} {μs : ι → ProbabilityMeasure Ω} {L : Filter ι}
    {D G : Set Ω} {U V : Ω → ℝ}

/-- Pass to V without requiring any sample law to ignore D outside G. -/
theorem transfer (h : Tendsto μs L (𝓝 μ)) (hD : IsClosed D)
    (hfront : (μ : Measure Ω) (frontier D) = 0) (hp : 0 < (μ : Measure Ω).real D)
    (hG : IsOpen G) (hfull : ∀ᵐ ω ∂(μ : Measure Ω), ω ∈ D → ω ∈ G)
    (he : ∀ ω ∈ G, U ω = V ω) (f g : Ω → ℝ) (b : Fin 3 → ℝ)
    (hU : Tendsto (fun i => conditional (μs i) D (box ![f, g, U] (fun _ => 0) b))
      L (𝓝 (∏ j, b j))) :
    Tendsto (fun i => conditional (μs i) D (box ![f, g, V] (fun _ => 0) b))
      L (𝓝 (∏ j, b j)) := by
  have havoid : ∀ᵐ ω ∂(μ : Measure Ω), ω ∉ D ∩ Gᶜ :=
    hfull.mono fun _ hw hmem => hmem.2 (hw hmem.1)
  have hn : (μ : Measure Ω) (D ∩ Gᶜ) = 0 := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using havoid
  have hagree : ∀ᶠ i in L, ∀ᵐ ω ∂(μs i : Measure Ω), ω ∈ D → ω ∉ D ∩ Gᶜ → V ω = U ω := by
    refine Eventually.of_forall fun _ => Eventually.of_forall fun ω hd hnot => (he ω ?_).symm
    by_contra hng
    exact hnot ⟨hd, hng⟩
  have hd := (ThreeMarkReplacement.difference (U := fun _ => V) (V := fun _ => U)
    h hfront hp (hD.inter hG.isClosed_compl) hn hagree f g (b 0) (b 1) (b 2)).2
  simp only [ThreeTripleBox.box_eq] at hU ⊢
  simpa only [sub_add_cancel, zero_add] using hd.add hU

end

end GrossCrossings.Directional.ThreeTransferReplace
