import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import GrossCrossings.SplitCriterion

/-! Hensel lifting an actual square root of -15 at the dyadic place. -/

namespace GrossCrossings.DyadicSplit

open Polynomial

/-- The equation y²+y+4=0 has a simple root modulo 2.  Lifting it
gives (2y+1)²=-15 without dividing a derivative by 2. -/
theorem integral_sqrt_neg_fifteen : ∃ s : ℤ_[2], s^2 = -15 := by
  let F : Polynomial ℤ := X^2 + X + C 4
  have ev (z : ℤ_[2]) : F.aeval z = z^2+z+4 := by
    simp only [F, map_add, map_pow, aeval_X, map_ofNat]
  have der : F.derivative.aeval (0 : ℤ_[2]) = 1 := by simp [F, derivative_pow]
  have n4 : ‖(4 : ℤ_[2])‖ < 1 :=
    (PadicInt.norm_natCast_lt_one_iff (p := 2) (n := 4)).mpr (by decide)
  have hnorm : ‖F.aeval (0 : ℤ_[2])‖ < ‖F.derivative.aeval (0 : ℤ_[2])‖^2 := by
    simpa [ev, der] using n4
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  rw [ev] at hz
  refine ⟨2*z+1, ?_⟩
  linear_combination 4*hz

/-- The first Hilbert parameter is an actual square in the dyadic field. -/
theorem sqrt_neg_fifteen : ∃ s : ℚ_[2], s^2 = -15 := by
  obtain ⟨s, hs⟩ := integral_sqrt_neg_fifteen
  exact ⟨(s : ℚ_[2]), congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hs⟩

/-- A dyadic point on the Hilbert conic for every second parameter. -/
theorem conic (b : ℚ_[2]) :
    ∃ x y : ℚ_[2], (-15)*x^2+b*y^2=1 := by
  obtain ⟨s, hs⟩ := sqrt_neg_fifteen
  have hn : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  refine ⟨s⁻¹, 0, ?_⟩
  rw [← hs]
  simp [inv_pow, hn]

/-- A matrix-algebra realization at the prime two for every nonzero
second parameter. The isomorphism uses the Hensel root constructed above. -/
noncomputable def matrixEquiv (b : ℚ_[2]) (hb : b ≠ 0) :
    QuaternionAlgebra ℚ_[2] (-15) 0 b ≃ₐ[ℚ_[2]] Matrix (Fin 2) (Fin 2) ℚ_[2] :=
  GrossCrossings.SplitCriterion.of_conic (by norm_num) hb (conic b).choose_spec.choose_spec

end GrossCrossings.DyadicSplit
