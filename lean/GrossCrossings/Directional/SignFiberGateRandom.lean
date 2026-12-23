import GrossCrossings.Directional.SignFiberGateAverage
import GrossCrossings.Directional.SignFiberGateLaw

/-!
# Averaging the restricted prime-grid statistic over random paths

The shear and both shifts use the same sample at every length. Joint
measurability suffices for the two integrations to commute. This step
requires no uniformity, independence or two-torsion hypotheses.
-/

namespace GrossCrossings.Directional.SignFiberGateRandom

open MeasureTheory SignFiberPrime SignFiberGateAverage SignFiberGateSplit
  SignFiberGateCutSum SignFiberGateLaw

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (i : Fin m) (k n : ℕ) (u Z : ℝ)
  {β t₁ t₂ : ℝ → Ω → ℝ}

theorem test_integrable (hβ : Measurable (Function.uncurry β))
    (ht₁ : Measurable (Function.uncurry t₁)) (ht₂ : Measurable (Function.uncurry t₂))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun w => test i k n u (fun s => β s w) (fun s => t₁ s w)
      (fun s => t₂ s w) Z) μ :=
  Process.average_integrable (O m) i u Z n k hβ ht₁ ht₂ μ

theorem test_swap (hβ : Measurable (Function.uncurry β))
    (ht₁ : Measurable (Function.uncurry t₁)) (ht₂ : Measurable (Function.uncurry t₂))
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Icut u Z (fun s => ∫ w, layer (O m) i s (β s w) u (t₁ s w) (t₂ s w) n k ∂μ) =
      ∫ w, test i k n u (fun s => β s w) (fun s => t₁ s w) (fun s => t₂ s w) Z ∂μ :=
  Process.average_swap (O m) i u Z n k hβ ht₁ ht₂ μ

end

end GrossCrossings.Directional.SignFiberGateRandom
