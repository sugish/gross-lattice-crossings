import GrossCrossings.Directional.HaarFiberSection
import GrossCrossings.Directional.HaarPairCone

/-! # Pair marginal of Haar measure on a section of the completions

The square is half-open, so no boundary convention for completion
representatives is needed. The pivot chart need only be conull for
Lebesgue integration, not for the integral-orbit argument.
-/
namespace GrossCrossings.Directional.HaarFiber
open MeasureTheory Set HaarGroup HaarCone WindowBasis
open scoped ENNReal
noncomputable section

theorem surface_slice {s : Set (E 3 × E 3)} (hs : MeasurableSet s) :
    HaarCone.surface (axes 3) (slice s) = volume s := by
  rw [surface_apply _ (measurable_slice hs), Nat.cast_ofNat]
  change (3 : ℝ≥0∞) * volume (cone s) = _
  rw [← lintegral_indicator_one (measurable_cone hs),
    triple (measurable_one.indicator (measurable_cone hs))]
  refine Eq.trans ?_ (HaarPairCone.scaled s hs)
  refine congrArg ((3 : ℝ≥0∞) * ·) (lintegral_congr_ae ?_)
  filter_upwards [HaarTorus.ae_first 3] with x hx
  exact lintegral_congr_ae ((ae_minor x hx).mono fun _ h => section_lintegral hs h)

end
end GrossCrossings.Directional.HaarFiber
