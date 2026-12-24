import GrossCrossings.Directional.ThreeMarkedMeasure
import GrossCrossings.Directional.ThreeRectangleUnique
import GrossCrossings.Directional.ThreeAngleSlice
import GrossCrossings.Directional.ThreeAngleVolume
import GrossCrossings.Directional.ThreeLengthDensity

/-! # The marked length density on the full ordered cone

Closed rectangles identify the whole pushforward, including unbounded
Borel regions and both endpoints of the angle parameter.
-/

namespace GrossCrossings.Directional.ThreeMarkedDensity

noncomputable section

open MeasureTheory ThreeMarkedMeasure ThreeLengthDensity
open scoped ENNReal

theorem rectangle {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    lengthMeasure c (Set.Iic (a,b)) =
      ENNReal.ofReal (c * Real.pi ^ 2 * (a ^ 4 * b ^ 2 - 2 * a ^ 6 / 3)) := by
  rw [lengthMeasure_Iic]
  exact ThreeAngleVolume.sector_volume ha hab hc.1 hc.2
    (fun _ hx hb h0 h1 => ThreeAngleSlice.volume_slice hx hb h0 h1)

/-- The angular cutoff scales the length law on arbitrary Borel regions. -/
theorem eq_density {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ThreeMarkedMeasure.lengthMeasure c =
      (ENNReal.ofReal (8 * Real.pi ^ 2 * c)) • ThreeLengthDensity.density := by
  refine ThreeRectangleUnique.ext (lengthMeasure_ae c) (Measure.ae_smul_measure density_ae _) ?_ ?_
  · intro a b ha hab
    rw [rectangle ha hab hc]
    exact ENNReal.ofReal_ne_top
  intro a b ha hab
  have h : (∫ s in (0 : ℝ)..a, s ^ 3 * ∫ t in s..b, t) =
      (a ^ 4 * b ^ 2 - 2 * a ^ 6 / 3) / 8 := by
    have hi := ThreeFrameIntegral.joint_eq a b 1
    unfold ThreeFrameIntegral.joint at hi
    linarith only [hi]
  have hnn : 0 ≤ 8 * Real.pi ^ 2 * c :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hc.1
  rw [rectangle ha hab hc, Measure.smul_apply, smul_eq_mul, density_Iic ha hab, h,
    ← ENNReal.ofReal_mul hnn]
  congr 1
  ring

end

end GrossCrossings.Directional.ThreeMarkedDensity
