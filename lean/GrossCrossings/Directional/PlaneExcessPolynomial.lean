import GrossCrossings.Directional.PlaneExcessLines

/-! # The polynomial part of the five-transition identities

This is the expectation of the lower-rank incidence expression. At full
rank it must still be corrected by the spanning configurations. No
small-radius cutoff is needed for either of the expectations here.
-/
namespace GrossCrossings.Directional.PlaneExcess
open MeasureTheory HaarUnfold ThreeZetaIntensity
open HaarGroup (surfaceSL)
open scoped Real
noncomputable section

/-- Take a difference of real counts, without truncating the subtraction. -/
def first (b : ℝ) (g : G 3) : ℝ :=
  ((Five.shortLines (lattice g) b).ncard : ℝ) - (ExcessCount.excess (lattice g) b : ℝ)

def second (b : ℝ) (g : G 3) : ℝ :=
  (ThreePlaneUnique.planes (lattice g) b b).ncard

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}

/-- The first two components in equation (1) before full-rank corrections. -/
theorem polynomial (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))
    {b : ℝ} (hb : 0 < b) :
    let μ := HaarLaw.probability D
    let x := b^3
    Integrable (first b) μ ∧ Integrable (second b) μ ∧
    (∫ g, first b g ∂μ) = (2 * π * x / 3 - 11 * x^2 / 12) / zetaThree ∧
    (∫ g, second b g ∂μ) = (x^2/2) / zetaThree := by
  obtain ⟨hi,hl⟩ := line_mean hD hb
  obtain ⟨hj,he⟩ := mean hD hb.le
  obtain ⟨hk,hp⟩ := plane_mean hD hb
  refine ⟨hi.sub hj,hk,?_,?_⟩
  · unfold first
    rw [integral_sub hi hj,hl,he]
    ring
  · unfold second
    rw [hp]
    ring

end
end GrossCrossings.Directional.PlaneExcess
