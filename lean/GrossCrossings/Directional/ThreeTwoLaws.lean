import GrossCrossings.Directional.ThreeObservation
import GrossCrossings.Directional.ThreeMarkedTransfer

/-! # Both conditional limits on the space of lattices

A point is represented by a linear image of one fixed lattice. The
projection is an open quotient map onto actual lattices. All probability
measures, including the one in the primitive mean formula, live downstairs.
Only the lengths and the observed mark enter the conclusion.
-/

namespace GrossCrossings.Directional.ThreeTwoLaws

open MeasureTheory Set Filter Topology ThreeIncidence ThreeFrameRealization
open ThreeZetaIntensity ThreeMarkedTransfer ThreeMarkContinuity

noncomputable section

/-- This is the last coordinate of the observation in the shrinking-box
theorem. It is zero when the two unoriented lines are ambiguous. -/
def angle (L : Lattice) (x y : Space) : ℝ :=
  (ThreeBoxLattice.observed 1 L x y).2.2

variable {Ω R ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω] [TopologicalSpace R]
    {ν : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω} {l : Filter ι}

/-- Fixed closed lower boxes in Theorem 1.2. No hypothesis about the
frequency of ties, the conditional masses or the angle law of the
approximating samples is required. The weak convergence and primitive
mean formula are inputs. -/
theorem limits (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)]
    [∀ ω, IsZLattice ℝ (Λ ω)]
    (π : R → Ω) (hπ : IsOpenQuotientMap π)
    (L : Lattice) (e : R → (Space ≃L[ℝ] Space))
    (he : Continuous (fun r => (e r).toContinuousLinearMap))
    (hΛ : ∀ r v, v ∈ Λ (π r) ↔ (e r).symm v ∈ L)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hm : ThreeNull.FrameMean (μ : Measure Ω) (primitive ∘ Λ) primitiveIntensity)
    (h : Tendsto ν l (𝓝 μ))
    {f g : Ω → Space} (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) :
    let s := fun ω => ‖f ω‖
    let t := fun ω => ‖g ω‖
    let V := fun ω => angle (Λ ω) (f ω) (g ω)
    BoxLimit ν l {ω | s ω * t ω ^ 2 ≤ 1} (1 / zetaThree) (productCoords s t V) ∧
    ∀ B ∈ Ioc (0 : ℝ) 1, BoxLimit ν l {ω | t ω ≤ B}
      (B^6 / (2 * zetaThree)) (secondCoords s t V B) := by
  intro s t V
  obtain ⟨hs, ht, U, hU, hu, G, hG, hfull, hagree⟩ :=
    ThreeObservation.facts Λ π hπ L e he hΛ hc hm hf
  exact ⟨ThreeMarkedTransfer.product Λ h hm hc hf hs ht hU hu hG hfull hagree,
    fun _ hB => ThreeMarkedTransfer.second Λ h hm hc hf hs ht hU hu hG hfull hagree hB⟩

end

end GrossCrossings.Directional.ThreeTwoLaws
