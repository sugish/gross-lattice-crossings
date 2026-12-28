import GrossCrossings.Directional.PlaneExcessMean
import GrossCrossings.Directional.ExcessCount

/-! # The plane excess term of the five-transition formula

The event count and the six-dimensional integral now refer to the same
lattice sample. Saturation is imposed before taking the shear strip.
The result holds at all radii, including beyond the finite classification.
-/
namespace GrossCrossings.Directional.PlaneExcess
open MeasureTheory ThreeZetaIntensity ThreeFrameRealization ThreeIncidence HaarUnfold
open HaarGroup (surfaceSL)
noncomputable section

theorem mean_of_frameMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)]
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) primitiveIntensity)
    {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun ω => (ExcessCount.excess (Λ ω) b : ℝ)) μ ∧
      (∫ ω, (ExcessCount.excess (Λ ω) b : ℝ) ∂μ) = 11 * (b^3)^2 / (12 * zetaThree) :=
  excess_mean Λ hm hb (fun ω => ExcessCount.excess (Λ ω) b)
    (fun ω => ExcessCount.finite_pairs (Λ ω) b) (ExcessCount.count_ae Λ hm b)

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}

/-- The mean of the sum of N_P - 1 over all planes spanned by short lines. -/
theorem mean (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3)) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun g => (ExcessCount.excess (lattice g) b : ℝ)) (HaarLaw.probability D) ∧
      (∫ g, (ExcessCount.excess (lattice g) b : ℝ) ∂HaarLaw.probability D) =
        11 * (b^3)^2 / (12 * zetaThree) :=
  mean_of_frameMean lattice (HaarPair.frameMean hD) hb

end
end GrossCrossings.Directional.PlaneExcess
