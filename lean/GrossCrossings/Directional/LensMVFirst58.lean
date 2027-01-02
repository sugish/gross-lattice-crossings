import GrossCrossings.Directional.LensMVRecover58
import GrossCrossings.Directional.LensMVDiv58

/-!
# Recovery of the first coordinate in the visible window

The top coefficient can be visible outside the source only when k = Q.
There integrality of the edge equality makes the difference zero.
-/

namespace GrossCrossings.Directional.LensMV58

open Polynomial LensMV57 LensPoly56

theorem first_eq {p Q k : ℕ} {U V : Pair} (hk : Q ≤ k)
    (e : Edge Q k U V) (hf : Same p Q k U.1 V.1) :
    Agrees Q (k-1) (U.1-V.1) (C (p:ℤ) * recovered p Q k U V) := by
  intro n hn hw hd
  rw [coeff_sub, coeff_C_mul, recovered_coeff, delta]
  by_cases hs : n+1 < k
  · rw [if_pos hs, if_pos hw]
    exact (scaled (hf n hn hw hd)).symm
  · rw [if_neg hs, mul_zero, show n = Q-1 by omega, (e (by omega)).1, sub_self]

#print axioms first_eq

end GrossCrossings.Directional.LensMV58
