import GrossCrossings.Directional.LensSphere31
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace GrossCrossings.Directional.LensSum37

open LensSphere31

/-- Combine two vectors with the same scalar action into one vector.
The chosen map is a continuous complex-linear equivalence. -/
theorem pair (n m : ℕ) :
    ∃ J : E n × E m → E (n + m), Continuous J ∧
      (∀ (z : ℂ) x y, J (z • x, z • y) = z • J (x, y)) ∧
      ∀ x y, J (x, y) = 0 → x = 0 ∧ y = 0 := by
  have h : Module.finrank ℂ (E n × E m) = Module.finrank ℂ (E (n + m)) := by
    simp only [Module.finrank_prod, E, finrank_euclideanSpace_fin]
  let J := ContinuousLinearEquiv.ofFinrankEq h
  refine ⟨J, J.continuous, fun z x y => map_smul J z (x, y), ?_⟩
  intro x y hxy
  have hz : (x, y) = (0, 0) := J.injective (hxy.trans (map_zero J).symm)
  exact Prod.mk.inj hz

#print axioms pair

end GrossCrossings.Directional.LensSum37
