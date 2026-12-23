import GrossCrossings.Directional.ThreePrimitiveLaw
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # The scalar in the ordered primitive-pair mean

The real numbers used here are the real values of the Riemann zeta
function. The Borel mean formula itself remains an external input.
-/

namespace GrossCrossings.Directional.ThreeZetaIntensity

noncomputable section

open MeasureTheory ThreePrimitiveLaw
open scoped ENNReal

def zetaTwo : ℝ := (riemannZeta 2).re

def zetaThree : ℝ := (riemannZeta 3).re

theorem zetaTwo_eq : zetaTwo = Real.pi ^ 2 / 6 := by
  have h : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    simp [riemannZeta_two]
  exact congrArg Complex.re h

theorem zetaTwo_pos : 0 < zetaTwo := by
  rw [zetaTwo_eq]
  positivity

theorem zetaThree_pos : 0 < zetaThree := by
  simpa only [zetaThree, Complex.ofReal_ofNat] using
    (riemannZeta_re_pos_of_one_lt (x := 3) (by norm_num))

theorem ofReal_zetaTwo : (zetaTwo : ℂ) = riemannZeta 2 := by
  simp [zetaTwo_eq, riemannZeta_two]

theorem ofReal_zetaThree : (zetaThree : ℂ) = riemannZeta 3 := by
  have h : (riemannZeta 3).im = 0 := by
    simpa only [Complex.ofReal_ofNat] using
      (riemannZeta_im_eq_zero_of_one_lt (x := 3) (by norm_num))
  exact Complex.ext rfl h.symm

/-- The density for ordered pairs, before any sign quotient. -/
def primitiveIntensity : ℝ≥0∞ := ENNReal.ofReal (1 / (zetaTwo * zetaThree))

theorem primitiveIntensity_pos : 0 < primitiveIntensity :=
  ENNReal.ofReal_pos.mpr (one_div_pos.mpr (mul_pos zetaTwo_pos zetaThree_pos))

theorem primitiveIntensity_ne_top : primitiveIntensity ≠ ∞ := ENNReal.ofReal_ne_top

theorem primitiveIntensity_real :
    primitiveIntensity.toReal = 1 / (zetaTwo * zetaThree) :=
  ENNReal.toReal_ofReal (one_div_pos.mpr (mul_pos zetaTwo_pos zetaThree_pos)).le

theorem primitiveIntensity_complex :
    (primitiveIntensity.toReal : ℂ) = 1 / (riemannZeta 2 * riemannZeta 3) := by
  rw [primitiveIntensity_real, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    ofReal_zetaTwo, ofReal_zetaThree]

/-- The factor four for signs is still present at this stage. -/
theorem intensity : primitiveIntensity.toReal * (8 * Real.pi ^ 2) = 48 / zetaThree := by
  rw [primitiveIntensity_real, zetaTwo_eq]
  have h := zetaThree_pos
  field_simp
  ring

/-- The only geometric input remaining in the scalar evaluation. -/
theorem sectorVolume
    (polar : ∀ a b : ℝ, 0 < a → a ≤ b →
      (volume (sector a b)).toReal =
        8 * Real.pi ^ 2 * ∫ x in (0 : ℝ)..a, x^3 * ∫ y in x..b, y) :
    SectorVolume primitiveIntensity zetaThree :=
  ⟨intensity, polar⟩

end

end GrossCrossings.Directional.ThreeZetaIntensity
