import GrossCrossings.Directional.ThreeMovingFrame
import GrossCrossings.Directional.ThreeOpenStrict
import GrossCrossings.Directional.ThreeMarkedUniqueLines

/-! # Continuous lengths and the angle recorded on samples

The auxiliary angle is measurable everywhere and agrees pointwise with
the observed angle throughout an open set. Only the limiting ensemble
uses the primitive-pair mean formula. No regularity of the choice of
a shortest pair is imposed on any sample.
-/

namespace GrossCrossings.Directional.ThreeObservation

open MeasureTheory ThreeIncidence ThreeFrameRealization ThreeMarkPerturb
open scoped ENNReal

variable {Ω R : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [TopologicalSpace R] {μ : Measure Ω} {κ : ℝ≥0∞}

/-- Data shared by the two conditional limit arguments. The pointwise
comparison on G applies even to samples outside the limiting full
measure set used to construct G. -/
theorem facts (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)]
    [∀ ω, IsZLattice ℝ (Λ ω)]
    (π : R → Ω) (hπ : IsOpenQuotientMap π)
    (L : Lattice) (e : R → (Space ≃L[ℝ] Space))
    (he : Continuous (fun r => (e r).toContinuousLinearMap))
    (hΛ : ∀ r v, v ∈ Λ (π r) ↔ (e r).symm v ∈ L)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    {f g : Ω → Space} (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) :
    Continuous (fun ω => ‖f ω‖) ∧ Continuous (fun ω => ‖g ω‖) ∧
    ∃ U : Ω → ℝ, Measurable U ∧
      (∀ᵐ ω ∂μ, ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 →
        U ω = mark (f ω) (g ω) ∧ ContinuousAt U ω) ∧
      ∃ G : Set Ω, IsOpen G ∧
        (∀ᵐ ω ∂μ, ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 → ω ∈ G) ∧
        ∀ ω ∈ G, U ω = (ThreeBoxLattice.observed 1 (Λ ω) (f ω) (g ω)).2.2 := by
  obtain ⟨hs, ht⟩ := ThreeMovingFrame.lengths Λ π hπ L e he hΛ hf
  have H := ThreeMovingFrame.labels Λ π L e he hΛ
  let v := ThreeMovingLabels.left L (fun r => (e r).toLinearEquiv)
  let w := ThreeMovingLabels.right L (fun r => (e r).toLinearEquiv)
  obtain ⟨G,hG,hfull,hstrict⟩ := ThreeOpenStrict.exists_open Λ π v w hc H hπ hm hf
  refine ⟨hs, ht, ThreeOpenAngle.U π v w hπ, ThreeOpenAngle.measurable_U Λ π v w hc H hπ,
    ThreeOpenAngle.ae_U Λ π v w hc H hπ hm hf, G, hG, hfull, ?_⟩
  intro ω hω
  obtain ⟨x,y,hxy,hlt,hp,hr,heq⟩ := hstrict ω hω
  exact heq.trans (ThreeMarkedUniqueLines.observed (hc ω) hxy hlt hp hr (hf ω) 1).symm

end GrossCrossings.Directional.ThreeObservation
