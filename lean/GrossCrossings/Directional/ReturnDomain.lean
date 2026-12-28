import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The limiting cubic return domain in (H6)

The Euclidean coordinate is (X,Y,Z), the two remaining coordinates are
(A,B). All boundary inequalities are weak, as in the cofactor test.
-/

namespace GrossCrossings.Directional.ReturnDomain

abbrev Space := EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ)

def admissible (A B X Y Z : ℝ) : Prop :=
  X^2 + Y^2 - 2/3 ≤ A ∧ X^2 + Z^2 - 2/3 ≤ B ∧ A + B ≤ X^2 + 2/3

def domain : Set Space :=
  {p | admissible p.2.1 p.2.2 (p.1 0) (p.1 1) (p.1 2)}

end GrossCrossings.Directional.ReturnDomain
