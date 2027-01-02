import GrossCrossings.Directional.LensPolyBase56

/-! # Coefficients of a linear polynomial raised to a natural power -/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset

/-- The same formula covers degrees above `n`, where the binomial coefficient vanishes. -/
theorem binomial {R : Type} [CommRing R] (s t : R) (n j : ℕ) :
    ((C s + C t * X)^n).coeff j = (n.choose j : R) * s^(n-j) * t^j := by
  have term (r : ℕ) :
      ((C t * X)^r * (C s)^(n-r) * (n.choose r : R[X])).coeff j =
        t^r * (if j = r then 1 else 0) * s^(n-r) * (n.choose r : R) := by
    rw [mul_pow, ← C_pow, ← C_pow, ← map_natCast (C : R →+* R[X]),
      coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  rw [add_comm, add_pow, finsetSum_coeff, sum_eq_single j]
  · rw [term, if_pos rfl, mul_one]
    ac_rfl
  · intro r _ hr
    rw [term, if_neg hr.symm, mul_zero, zero_mul, zero_mul]
  · intro hj
    have hlt : n < j := by rw [mem_range] at hj; omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, coeff_zero]

#print axioms binomial

end GrossCrossings.Directional.LensPoly56
