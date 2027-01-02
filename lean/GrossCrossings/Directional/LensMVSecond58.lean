import GrossCrossings.Directional.LensMVRecover58
import GrossCrossings.Directional.LensMVDiv58

/-! # The second component of a recovered incoming class

In an overlap the equality of the integral images identifies the two
choices of coefficient. At the lower edge use either the explicit
boundary condition or the second component alone.
-/

namespace GrossCrossings.Directional.LensMV58

open Polynomial LensMV57 LensPoly56

theorem second_eq {p Q k : ℕ} {U V : Pair} (hp : 0 < p) (hk : Q ≤ k)
    (e : Edge Q k U V) (hf : Same p Q k U.1 V.1) (hg : Same p Q k U.2 V.2)
    (hab : Agrees Q k (C (p:ℤ)*(X*U.1+U.2)) (C (p:ℤ)*(X*V.1+V.2))) :
    Agrees Q (k-1) (U.2-V.2) (-(C (p:ℤ) * (X*recovered p Q k U V))) := by
  intro n hn hd hn'
  rw [coeff_sub, coeff_neg, coeff_C_mul]
  cases n with
  | zero =>
      rw [coeff_X_mul_zero, (e (by omega)).2, sub_self, mul_zero, neg_zero]
  | succ m =>
      rw [coeff_X_mul, recovered_coeff, delta, if_pos (by omega : m+1 < k)]
      by_cases hm : k-1 < m+Q
      · have he := hab (m+1) hn (by omega) (by omega)
        rw [coeff_C_mul, coeff_C_mul, coeff_add, coeff_add, coeff_X_mul, coeff_X_mul] at he
        have ht := mul_left_cancel₀ (by omega : (p:ℤ) ≠ 0) he
        rw [if_pos hm, scaled (hf m (by omega) hm (by omega))]
        omega
      · rw [if_neg hm, mul_neg, neg_neg, scaled (hg (m+1) hn hd hn')]

#print axioms second_eq

end GrossCrossings.Directional.LensMV58
