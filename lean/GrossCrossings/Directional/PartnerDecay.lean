import GrossCrossings.Directional.PartnerShell
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Fourier decay on partner shells
-/
noncomputable section
namespace GrossCrossings.Directional.PartnerDecay
open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

/-- Match the sign and the factor 2π of the shell coefficient. -/
theorem hat_eq (ψ : ℝ → ℝ) (ξ : ℝ) :
    PartnerShell.hat ψ ξ = 𝓕 (fun x : ℝ => (ψ x : ℂ)) ξ := by
  rw [PartnerShell.hat, Real.fourier_real_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm (ψ x : ℂ)]
  push_cast
  congr 2
  ring

end GrossCrossings.Directional.PartnerDecay
