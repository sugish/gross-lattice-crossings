import GrossCrossings.Directional.LensMVEdge58

/-! # The edge condition cannot be dropped at the first degree

At p = Q = k = 3 the mixed difference is 9 X³, outside the surviving
window. Both coordinates agree modulo 3. The first coordinate still
has a nonzero integral difference at degree two.
-/

namespace GrossCrossings.Directional.LensMV58

open Polynomial LensMV57 LensPoly56

theorem edge_needed :
    let U : Pair := (C (3:ℤ) * X^2, 0)
    let V : Pair := (0, 0)
    Agrees 3 3 (C (3:ℤ)*(X*U.1+U.2)) (C (3:ℤ)*(X*V.1+V.2)) ∧
    Same 3 3 3 U.1 V.1 ∧ Same 3 3 3 U.2 V.2 ∧
    ¬ Edge 3 3 U V ∧ ¬ Related 3 3 3 U V := by
  intro U V
  have he : ¬ Edge 3 3 U V := by
    intro h
    have htop := (h rfl).1
    change (C (3:ℤ) * X^2).coeff 2 = (0 : Polynomial ℤ).coeff 2 at htop
    rw [coeff_C_mul, coeff_X_pow_self, mul_one, coeff_zero] at htop
    exact (by decide : (3:ℤ) ≠ 0) htop
  refine ⟨?_, ?_, ?_, he, fun h => he (edge (by decide) h)⟩
  · intro n hn _ _
    change (C (3:ℤ)*(X*(C (3:ℤ)*X^2)+0)).coeff n =
      (C (3:ℤ)*(X*0+0)).coeff n
    rw [add_zero, mul_left_comm X (C (3:ℤ)), ← pow_succ',
      coeff_C_mul, coeff_C_mul, coeff_X_pow, if_neg hn.ne]
    simp
  · intro n _ _ _
    change (((C (3:ℤ)*X^2).coeff n) : ZMod 3) = (((0 : Polynomial ℤ).coeff n) : ZMod 3)
    rw [coeff_C_mul, Int.cast_mul, coeff_zero, Int.cast_zero,
      show ((3:ℤ) : ZMod 3) = 0 by decide, zero_mul]
  · intro n _ _ _
    rfl

#print axioms edge_needed

end GrossCrossings.Directional.LensMV58
