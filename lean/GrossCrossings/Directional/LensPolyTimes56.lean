import GrossCrossings.Directional.LensPolyBase56

/-! # The right-hand polynomial in reversed signed coordinates

The range condition places every coefficient in the original window.
The signs split into the common row sign and the alternating weight.
-/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset LensAdvance54

theorem times_coeff {Q : ℕ} {F : Polynomial ℤ} {f : ℕ → ℤ} (h : Rel Q F f)
    (p a i : ℕ) (hi : i+(p-1)*a < Q) :
    (times p a F).coeff (Q-1-i) = (-1 : ZMod p)^i * rhs p f a i := by
  rw [times, mul_comm, add_pow, Finset.mul_sum, finsetSum_coeff, rhs, Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range_succ_iff.mp hj
  rw [one_pow, mul_one, ← C_eq_natCast, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow',
    if_pos (by omega : j ≤ Q-1-i), coeff_map, show Q-1-i-j = Q-1-(i+j) by omega,
    h (i+j) (by omega)]
  change (((-1:ℤ)^(i+j) * f (i+j) : ℤ) : ZMod p) * (((p-1)*a).choose j : ZMod p) = _
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add,
    LensContradiction47.red]
  ring

#print axioms times_coeff

end GrossCrossings.Directional.LensPoly56
