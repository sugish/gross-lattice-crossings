import GrossCrossings.Directional.LensNil31

/-! The first step of the iterated vanishing argument. -/

namespace GrossCrossings.Directional.LensBase31

variable {R : Type*} [CommRing R] {x y : R} {p L P Q q C k l j : ℕ}

/-- Every term of total degree at least twice the nilpotence index minus one
has a factor of degree at least the nilpotence index in one variable. -/
theorem mixed_zero (hx : x ^ Q = 0) (hy : y ^ Q = 0) (hs : 2 * Q ≤ k + l + j + 1) :
    x ^ k * y ^ l * (x + y) ^ j = 0 := by
  induction j generalizing k l with
  | zero =>
    by_cases hk : Q ≤ k
    · rw [pow_eq_zero_of_le hk hx, zero_mul, zero_mul]
    · rw [pow_eq_zero_of_le (by omega : Q ≤ l) hy, mul_zero, zero_mul]
  | succ j ih =>
    calc
      _ = x ^ (k + 1) * y ^ l * (x + y) ^ j + x ^ k * y ^ (l + 1) * (x + y) ^ j := by
        ring
      _ = 0 := by
        rw [ih (k := k + 1) (l := l) (by omega), ih (k := k) (l := l + 1) (by omega),
          add_zero]

/-- Only the first summand must be killed by the prime. The residual power
of degree P - C can be arbitrary, so C = 0 is allowed as well. -/
theorem base (hp : p.Prime) (hP : P = p ^ L) (hq : q = Q * P) (hC : C ≤ P)
    (ht : p • x = 0) (hx : x ^ q = 0) (hy : y ^ q = 0) (hs : k + l + j + 1 = 2 * Q) :
    x ^ (k * P) * y ^ (l * P) * (x + y) ^ ((j + 1) * P - C) = 0 := by
  have hadd : (x + y) ^ P = x ^ P + y ^ P := by
    rw [hP]
    exact LensNil31.add_pow_of_nsmul_eq_zero hp ht y L
  have hxP : (x ^ P) ^ Q = 0 := by rw [← pow_mul, Nat.mul_comm P Q, ← hq, hx]
  have hyP : (y ^ P) ^ Q = 0 := by rw [← pow_mul, Nat.mul_comm P Q, ← hq, hy]
  have he : (j + 1) * P - C = P * j + (P - C) := by
    rw [Nat.succ_mul, Nat.mul_comm P j]
    omega
  rw [he, pow_add, ← mul_assoc, pow_mul (x + y), hadd, Nat.mul_comm k P, Nat.mul_comm l P,
    pow_mul x, pow_mul y, mixed_zero hxP hyP hs.ge, zero_mul]

#print axioms base

end GrossCrossings.Directional.LensBase31
