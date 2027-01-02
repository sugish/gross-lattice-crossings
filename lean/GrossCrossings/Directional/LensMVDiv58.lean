import GrossCrossings.Directional.LensMVBase57

/-! # Recovering the coefficient of an integral multiple -/

namespace GrossCrossings.Directional.LensMV58

open Polynomial LensMV57 LensPoly56

theorem scaled {p : ℕ} {x y : ℤ} (h : (x : ZMod p) = (y : ZMod p)) :
    (p:ℤ) * ((x-y)/(p:ℤ)) = x-y := by
  apply Int.mul_ediv_cancel'
  apply (CharP.intCast_eq_zero_iff (ZMod p) p (x-y)).mp
  rw [Int.cast_sub, h, sub_self]

#print axioms scaled

end GrossCrossings.Directional.LensMV58
