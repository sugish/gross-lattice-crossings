import GrossCrossings.Directional.ThreeMovingLabels
import GrossCrossings.Directional.ThreeMinimaContinuous
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Frames over an open quotient

An operator-norm continuous family of deformations on the parameter
space supplies labels for every primitive pair upstairs. The two
successive lengths descend even if the chosen vectors jump at ties.
-/

namespace GrossCrossings.Directional.ThreeMovingFrame

open ThreeIncidence ThreeSaturation Topology

variable {R Ω : Type*} [TopologicalSpace R]

/-- Evaluate a continuous family of operators at each fixed label. -/
theorem labels (Λ : Ω → Lattice) (π : R → Ω) (L : Lattice)
    (e : R → (Space ≃L[ℝ] Space))
    (he : Continuous (fun r => (e r).toContinuousLinearMap))
    (hΛ : ∀ r v, v ∈ Λ (π r) ↔ (e r).symm v ∈ L) :
    ThreeChartAngle.Labelling (Λ ∘ π)
      (ThreeMovingLabels.left L (fun r => (e r).toLinearEquiv))
      (ThreeMovingLabels.right L (fun r => (e r).toLinearEquiv)) :=
  ThreeMovingLabels.labelling L (Λ ∘ π) (fun r => (e r).toLinearEquiv)
    (fun v => he.clm_apply (continuous_const (y := v))) hΛ

/-- Only the lengths, not the chosen minimizing vectors, must be
continuous. The quotient criterion applies to each length separately. -/
theorem lengths [TopologicalSpace Ω] (Λ : Ω → Lattice) (π : R → Ω)
    (hπ : IsOpenQuotientMap π) (L : Lattice) (e : R → (Space ≃L[ℝ] Space))
    (he : Continuous (fun r => (e r).toContinuousLinearMap))
    (hΛ : ∀ r v, v ∈ Λ (π r) ↔ (e r).symm v ∈ L)
    {f g : Ω → Space} (hf : ∀ ω, Frame (Λ ω) (f ω) (g ω)) :
    Continuous (fun ω => ‖f ω‖) ∧ Continuous (fun ω => ‖g ω‖) := by
  obtain ⟨hs, ht⟩ := ThreeMinimaContinuous.continuous_lengths
    (Λ := Λ ∘ π) (L := L) (e := e) (f := f ∘ π) (g := g ∘ π)
    he hΛ (fun r => hf (π r))
  exact ⟨hπ.continuous_comp_iff.mp hs, hπ.continuous_comp_iff.mp ht⟩

end GrossCrossings.Directional.ThreeMovingFrame
