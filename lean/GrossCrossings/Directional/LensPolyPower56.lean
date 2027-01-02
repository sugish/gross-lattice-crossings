import GrossCrossings.Directional.LensPolyBase56

/-!
# Reading a Cartan coefficient of the polynomial power

In the j-th summand the sole possible starting exponent is
Q−1−(i+(p−1)j). Its distance from the top differs from i by an even
number, so one common sign factors out of the whole coefficient.
-/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset LensAdvance54

theorem power_coeff {p Q k : ℕ} {F : Polynomial ℤ} {f : ℕ → ℤ}
    (h : Rel Q F f) (hp : Odd p) (hk : Q ≤ k) (a i : ℕ)
    (hi : i+(p-1)*a < Q) :
    (power p Q k a F).coeff (Q-1-i) = (-1 : ZMod p)^i * lhs p Q (k-Q) f a i := by
  have hs : (-1 : ZMod p)^(p-1) = 1 := by
    obtain ⟨r, hr⟩ := hp
    rw [show p-1 = 2*r by omega, pow_mul]
    simp
  rw [power, Finset.sum_comm, finsetSum_coeff, lhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := Nat.mul_le_mul_left (p-1) (Finset.mem_range_succ_iff.mp hj)
  have ht : i+(p-1)*j < Q := by omega
  rw [finsetSum_coeff, sum_eq_single_of_mem (Q-1-(i+(p-1)*j)) (mem_range.mpr (by omega))]
  · rw [show Q-1-(i+(p-1)*j)+(p-1)*j = Q-1-i by omega, coeff_monomial_same,
      h _ ht, show k-1-(Q-1-(i+(p-1)*j)) = k-Q+i+(p-1)*j by omega]
    simp only [LensContradiction47.red, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, pow_add, pow_mul, hs, one_pow, one_mul, mul_assoc]
  · intro n _ hn
    exact coeff_monomial_of_ne _ (by omega)

#print axioms power_coeff

end GrossCrossings.Directional.LensPoly56
