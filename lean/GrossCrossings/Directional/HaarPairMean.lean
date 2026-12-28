import GrossCrossings.Directional.HaarPairUnfold
import GrossCrossings.Directional.HaarFiberSlice
import GrossCrossings.Directional.HaarTwoOrbit

/-!
# The ordered primitive-pair mean for unimodular three-dimensional lattices

A primitive pair spans the full lattice section of its real plane.
Both signs and both orderings are counted. The basis extension, unit
strip volume and normalizing zeta product are proved independently.
-/

namespace GrossCrossings.Directional.HaarPair

open MeasureTheory HaarUnfold ThreeZetaIntensity
open HaarGroup (surfaceSL)
open ThreeFrameRealization (primitive)
noncomputable section

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}

/-- Every Borel set of pairs, including sets of infinite volume. -/
theorem frameMean (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3)) :
    ThreeNull.FrameMean (HaarLaw.probability D) (primitive ∘ lattice) primitiveIntensity := by
  intro s hs
  exact strip_mean hD (HaarFiber.measurable_slice hs) (HaarFiber.surface_slice hs)
    (fun g => HaarTwoOrbit.count_orbit g s)

/-- Existence does not require a choice of fundamental domain as input. -/
theorem exists_frameMean :
    ∃ D : Set (G 3), MeasurableSet D ∧ IsFundamentalDomain (Γ 3).op D (surfaceSL 3) ∧
      IsProbabilityMeasure (HaarLaw.probability D) ∧
      ThreeNull.FrameMean (HaarLaw.probability D) (primitive ∘ lattice) primitiveIntensity := by
  obtain ⟨D, h, hD⟩ := HaarAverage.domain 3
  exact ⟨D, h, hD, HaarLaw.isProbability hD, frameMean hD⟩

end
end GrossCrossings.Directional.HaarPair
