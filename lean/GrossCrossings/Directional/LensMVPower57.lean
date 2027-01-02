import GrossCrossings.Directional.LensMVBase57
import GrossCrossings.Directional.LensPolyPack56
import GrossCrossings.Directional.LensPolyPower56

/-!
# Independence of the reduced power on the coefficient window

If the output monomial survives both truncations, the j-th contribution
comes from the earlier exponent n − (p−1)j. The total degree has risen by
(p−1)a with j ≤ a, so this earlier monomial survives both truncations too.
The argument includes the zeroth power.
-/

namespace GrossCrossings.Directional.LensMV57

open Polynomial LensPoly56

theorem same_power {p Q k : ℕ} {F G : Polynomial ℤ}
    (h : Same p Q k F G) (ho : Odd p) (hk : Q ≤ k) (a : ℕ) :
    Agrees Q (k-1+(p-1)*a) (power p Q k a F) (power p Q k a G) := by
  intro n hn hw _
  have hi : Q-1-n+(p-1)*a < Q := by omega
  have hf := power_coeff (rel_unpack Q F) ho hk a (Q-1-n) hi
  have hg := power_coeff (rel_unpack Q G) ho hk a (Q-1-n) hi
  rw [show Q-1-(Q-1-n) = n by omega] at hf hg
  rw [hf, hg]
  apply congrArg ((-1 : ZMod p)^(Q-1-n) * ·)
  unfold LensAdvance54.lhs
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := Nat.mul_le_mul_left (p-1) (Finset.mem_range_succ_iff.mp hj)
  have he := h (Q-1-(Q-1-n+(p-1)*j)) (by omega) (by omega) (by omega)
  simp only [LensContradiction47.red, unpack, Int.cast_mul, he]

#print axioms same_power

end GrossCrossings.Directional.LensMV57
