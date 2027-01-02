import GrossCrossings.Directional.LensMVEdge58

/-! # The second endpoint also carries independent integral information

At p = Q = k = 3, changing just the constant coefficient of G by 3
adds the constant 9 to the mixed expression. This stands for 9 y³,
which the truncation kills. Both reductions and the first endpoint
agree, while the second integral endpoint changes.
-/

namespace GrossCrossings.Directional.LensMV58

open Polynomial LensMV57 LensPoly56

theorem other_edge_needed :
    let U : Pair := (0, C (3:ℤ))
    let V : Pair := (0, 0)
    Agrees 3 3 (C (3:ℤ)*(X*U.1+U.2)) (C (3:ℤ)*(X*V.1+V.2)) ∧
    Same 3 3 3 U.1 V.1 ∧ Same 3 3 3 U.2 V.2 ∧
    ¬ Edge 3 3 U V ∧ ¬ Related 3 3 3 U V := by
  intro U V
  have he : ¬ Edge 3 3 U V := by
    intro h
    have hc := (h rfl).2
    change (C (3:ℤ)).coeff 0 = (0 : Polynomial ℤ).coeff 0 at hc
    rw [coeff_C_zero,coeff_zero] at hc
    exact (by decide : (3:ℤ) ≠ 0) hc
  refine ⟨?_,?_,?_,he,fun h => he (edge (by decide) h)⟩
  · intro n _ hd _
    have hn : n ≠ 0 := by omega
    change (C (3:ℤ)*(X*0+C (3:ℤ))).coeff n = (C (3:ℤ)*(X*0+0)).coeff n
    rw [mul_zero,zero_add,coeff_C_mul,coeff_C,if_neg hn]
    simp
  · intro n _ _ _
    rfl
  · intro n _ _ _
    change (((C (3:ℤ)).coeff n) : ZMod 3) = (((0 : Polynomial ℤ).coeff n) : ZMod 3)
    rw [coeff_C,coeff_zero]
    split
    · exact (by decide : ((3:ℤ) : ZMod 3) = ((0:ℤ) : ZMod 3))
    · rfl

#print axioms other_edge_needed

end GrossCrossings.Directional.LensMV58
