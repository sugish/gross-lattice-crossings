import GrossCrossings.Directional.ThreeCompletedLaw
import GrossCrossings.Directional.ThreeTripleBox
import GrossCrossings.Directional.ThreeMarkContinuity
import GrossCrossings.Directional.ThreeMarkReplacement

/-!
# Lower distribution functions for the marked frame laws

Use a mark agreeing almost surely with the frame mark on the product
cutoff. This single condition suffices also on every second-length
cutoff at most one.
-/

namespace GrossCrossings.Directional.ThreeMarkedCdf

open MeasureTheory ProbabilityTheory Set ThreeIncidence ThreeMarkPerturb
open ThreeZetaIntensity ThreeFrameRealization ThreeConditionalLower ThreeMarkContinuity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : ProbabilityMeasure Ω} (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (primitive ∘ Λ) primitiveIntensity)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    {f g : Ω → Space} (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω))
    {U : Ω → ℝ} (hu : ∀ᵐ ω ∂(μ : Measure Ω),
      ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 → U ω = mark (f ω) (g ω))

include hm hc hf hu

/-- A lower-box law for the squared ratio, squared product and the supplied mark. -/
theorem product :
    LowerLaw μ {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1}
      (productCoords (fun ω => ‖f ω‖) (fun ω => ‖g ω‖) U) := by
  have hD := ThreeCompletedLaw.product_measurable Λ hm hf
  unfold productCoords
  refine ThreeTripleBox.lowerLaw hD ?_
  intro X hX Y hY c hC
  have he : ∀ᵐ ω ∂(μ : Measure Ω), ω ∈ {w | ‖f w‖ * ‖g w‖ ^ 2 ≤ 1} →
      U ω = (fun w => mark (f w) (g w)) ω := hu
  rw [ThreeMarkReplacement.closedBox_congr hD he]
  exact (ThreeCompletedLaw.product Λ hm hc hf hX hY hC).2

/-- Fourth and sixth powers give the corresponding law at any second-length cutoff. -/
theorem second {B : ℝ} (hB : B ∈ Ioc (0 : ℝ) 1) :
    LowerLaw μ {ω | ‖g ω‖ ≤ B}
      (secondCoords (fun ω => ‖f ω‖) (fun ω => ‖g ω‖) U B) := by
  have hD := ThreeCompletedLaw.second_measurable Λ hm hf B
  unfold secondCoords
  refine ThreeTripleBox.lowerLaw hD ?_
  intro X hX Y hY c hC
  have he : ∀ᵐ ω ∂(μ : Measure Ω), ω ∈ {w | ‖g w‖ ≤ B} →
      U ω = (fun w => mark (f w) (g w)) ω := by
    filter_upwards [hu] with ω hω
    intro hg
    have ht : ‖g ω‖ ≤ 1 := le_trans hg hB.2
    exact hω (mul_le_one₀ ((hf ω).ordered.trans ht) (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) ht))
  rw [ThreeMarkReplacement.closedBox_congr hD he]
  exact (ThreeCompletedLaw.second Λ hm hc hf hB.1 hB.2 hX hY hC).2

end GrossCrossings.Directional.ThreeMarkedCdf
