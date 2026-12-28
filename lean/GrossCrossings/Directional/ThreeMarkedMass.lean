import GrossCrossings.Directional.ThreeZetaIntensity
import GrossCrossings.Directional.ThreeProductDensity
import GrossCrossings.Directional.ThreeSecondDensity
import GrossCrossings.Directional.ThreeMarkedMeasure

/-!
# Marked masses after identifying the length measure

The intensity counts ordered primitive pairs. Dividing by four removes
the independent signs on the two vectors. The equality of the length
measures is the input shared by the two regions.
-/

namespace GrossCrossings.Directional.ThreeMarkedMass

open MeasureTheory ThreeZetaIntensity ThreeMarkedMeasure

private theorem mass {c m : ℝ} {S : Set (ℝ × ℝ)}
    (hd : lengthMeasure c = ENNReal.ofReal (8 * Real.pi ^ 2 * c) • ThreeLengthDensity.density)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (hS : ThreeLengthDensity.density S = ENNReal.ofReal m) :
    (primitiveIntensity * lengthMeasure c S).toReal / 4 = 12 / zetaThree * c * m := by
  have ha : 0 ≤ 8 * Real.pi ^ 2 * c := by positivity
  rw [hd, Measure.smul_apply, smul_eq_mul, hS, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hm, ← mul_assoc, ← mul_assoc, intensity]
  ring

/-- Mass for the ratio and product cutoffs, including the endpoints. -/
theorem product {c x y : ℝ}
    (hd : lengthMeasure c = ENNReal.ofReal (8 * Real.pi ^ 2 * c) • ThreeLengthDensity.density)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    (primitiveIntensity * lengthMeasure c (productRegion x y)).toReal / 4 =
      ThreeUniformBox.event c x y zetaThree := by
  rw [productRegion, mass hd hc.1 (by positivity) (ThreeProductDensity.density_box hx hy),
    ThreeUniformBox.event_eq hc hx hy]
  ring

/-- Mass for the second length and ratio cutoffs, including the endpoints. -/
theorem second {c t x : ℝ}
    (hd : lengthMeasure c = ENNReal.ofReal (8 * Real.pi ^ 2 * c) • ThreeLengthDensity.density)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (primitiveIntensity * lengthMeasure c (lengthRegion t x)).toReal / 4 =
      ThreeFrameIntegral.box t x c zetaThree := by
  rw [lengthRegion, mass hd hc.1 (by positivity) (ThreeSecondDensity.ratio hx.1 hx.2 ht.1),
    ThreeFrameIntegral.box_eq]
  ring

end GrossCrossings.Directional.ThreeMarkedMass
