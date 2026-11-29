import GrossCrossings.Lines
import GrossCrossings.Plane

/-! Positive ternary Clifford input gives an actual finite representation
shell for its integral Gross Gram matrix, without an additional bound
or a finiteness hypothesis on the shell. -/

namespace GrossCrossings.Bounds

open Matrix

/-- Multiplication by the adjugate transfers positivity of a form to
positivity of its adjugate when the determinant is positive. -/
theorem grossForm_positive (M : Plane.Mat) (hdet : 0 < M.det)
    (hpos : ∀ y : Plane.Vec, y ≠ 0 → 0 < M.toBilin' y y)
    (x : Plane.Vec) (hx : x ≠ 0) : 0 < Plane.grossForm M x x := by
  let z := M.adjugate *ᵥ x
  have hSc : M *ᵥ z = M.det • x := by
    dsimp [z]
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, mulVec_zero] at hSc
    have hz' := smul_eq_zero.mp hSc.symm
    exact hz'.elim (ne_of_gt hdet) hx
  have h := hpos z hz
  rw [Matrix.toBilin'_apply', hSc, dotProduct_smul, smul_eq_mul,
    dotProduct_comm z x] at h
  change 0 < M.adjugate.toBilin' x x
  rw [Matrix.toBilin'_apply']
  exact pos_of_mul_pos_right h hdet.le

/-- The datum used by the line argument, constructed from a positive
symmetric ternary matrix and a distinguished coordinate vector. -/
noncomputable def datum (M : Plane.Mat) (hs : M.IsSymm) (hdet : 0 < M.det)
    (hpos : ∀ y : Plane.Vec, y ≠ 0 → 0 < M.toBilin' y y) (v : Plane.Vec) :
    Lines.Datum :=
  Lines.Datum.ofPositive (Plane.grossForm M) (Plane.grossForm_symmetric hs).eq
    (grossForm_positive M hdet hpos) v

end GrossCrossings.Bounds
