import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Ring

/-!
# Changing a rational quaternion symbol by a quadratic norm

Keep i fixed and map the second generator to (x + y i) j.
Its square is multiplied by x² + a y². The inverse uses the
conjugate divided by this norm.
-/

namespace GrossCrossings.Directional.GrossBridge

def symbolChange (a b x y : ℚ) (hn : x^2+a*y^2 ≠ 0) :
    QuaternionAlgebra ℚ (-a) 0 (-(b*(x^2+a*y^2))) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-a) 0 (-b) where
  toFun t := ⟨t.re, t.imI, x*t.imJ-a*y*t.imK, y*t.imJ+x*t.imK⟩
  invFun t := ⟨t.re, t.imI, (x*t.imJ+a*y*t.imK)/(x^2+a*y^2),
    (x*t.imK-y*t.imJ)/(x^2+a*y^2)⟩
  left_inv _ := by
    ext <;> dsimp
    all_goals
      apply (div_eq_iff hn).mpr
      ring
  right_inv _ := by
    ext <;> dsimp
    all_goals
      simp only [← mul_div_assoc, ← sub_div, ← add_div]
      apply (div_eq_iff hn).mpr
      ring
  map_mul' _ _ := by ext <;> simp <;> ring
  map_add' _ _ := by ext <;> simp <;> ring
  commutes' _ := by simp [QuaternionAlgebra.algebraMap_eq]

/-- A change of the second coefficient in the integral-axis presentation. -/
theorem symbol_change {a b b' : ℕ} {x y : ℚ}
    (_ha : 0 < a) (_hb : 0 < b) (hb' : 0 < b')
    (h : (b:ℚ)*(x^2+(a:ℚ)*y^2) = (b':ℚ)) :
    Nonempty (QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(4*b' : ℚ)) ≃ₐ[ℚ]
      QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(4*b : ℚ))) := by
  have hn : x^2+(a:ℚ)*y^2 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at h
    exact (Nat.cast_ne_zero.mpr hb'.ne' : (b':ℚ) ≠ 0) h.symm
  rw [← h, ← mul_assoc]
  exact ⟨symbolChange a (4*b) x y hn⟩

end GrossCrossings.Directional.GrossBridge

#print axioms GrossCrossings.Directional.GrossBridge.symbolChange
#print axioms GrossCrossings.Directional.GrossBridge.symbol_change
