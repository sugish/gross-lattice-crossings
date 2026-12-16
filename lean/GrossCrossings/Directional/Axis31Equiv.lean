import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Ring

/-! The norm of (1+i)/4 is two for i² = −31. -/

namespace GrossCrossings.Directional.GrossBridge

/-- Keep i fixed. Send the old j to (1−i)j'/8, with inverse sending
j' to (1+i)j/4. These formulas double the second parameter. -/
def axis31Double (b : ℚ) :
    QuaternionAlgebra ℚ (-31) 0 (-b) ≃ₐ[ℚ] QuaternionAlgebra ℚ (-31) 0 (-(2*b)) where
  toFun t := ⟨t.re, t.imI, (t.imJ + 31*t.imK)/8, (t.imK - t.imJ)/8⟩
  invFun t := ⟨t.re, t.imI, (t.imJ - 31*t.imK)/4, (t.imJ + t.imK)/4⟩
  left_inv _ := by ext <;> dsimp <;> ring
  right_inv _ := by ext <;> dsimp <;> ring
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  commutes' _ := by simp [QuaternionAlgebra.algebraMap_eq]

/-- Both explicit orders can be presented in one rational algebra. -/
theorem axis31_equiv {p : ℕ} (_hp : 0 < p) :
    Nonempty (QuaternionAlgebra ℚ (-(31:ℚ)) 0 (-(4*(4*p:ℕ):ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(31:ℚ)) 0 (-(4*(8*p:ℕ):ℚ))) := by
  have h : (4*(8*p:ℕ):ℚ) = 2*(4*(4*p:ℕ):ℚ) := by push_cast; ring
  rw [h]
  exact ⟨axis31Double _⟩

end GrossCrossings.Directional.GrossBridge
