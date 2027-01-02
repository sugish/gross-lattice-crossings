import GrossCrossings.Directional.LensStop53
import GrossCrossings.Directional.LensStopCenter53
import Mathlib.Algebra.Polynomial.Coeff

/-! # The mixed congruence by finite Vandermonde convolution

In the product only the central index of the first factor survives
modulo p². The range of i ensures both exponents of this factor lie
below Q whenever the coefficient of the second factor is nonzero.
-/

namespace GrossCrossings.Directional.LensStop53

open Finset Polynomial

variable {p A s i P Q m : ℕ}

/-- Pascal's identity including the boundary where the row is cut off. -/
theorem row_pascal (P s i : ℕ) : row P (s+1) i = row P s i + row P s (i+1) := by
  unfold row
  by_cases ha : i+1 < P
  · have h := Nat.choose_succ_succ' s (P-1-(i+1))
    rw [show P-1-(i+1)+1 = P-1-i by omega] at h
    rw [if_pos (by omega : i < P), if_pos (by omega : i < P), if_pos ha]
    exact h.trans (Nat.add_comm _ _)
  by_cases hb : i < P
  · simp only [if_pos hb,if_neg ha,show P-1-i=0 by omega,Nat.choose_zero_right,Nat.add_zero]
  · simp only [if_neg hb,if_neg ha,Nat.add_zero]

/-- The calculation uses only the off-centre divisibilities in the
truncated range. The modulus and the two cutoffs may be arbitrary. -/
theorem convolve (hPQ : 2*P ≤ Q) (hi : i < 2*P-2-s)
    (hc : ∀ r : ℕ, r < Q → 2*(Q-P)-r < Q → r ≠ Q-P → m ∣ (2*(Q-P)).choose r) :
    (2*(Q-P)+(s+1)).choose (Q-1-i) ≡
      (2*(Q-P)).choose (Q-P) * row P (s+1) i [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ← coeff_X_add_one_pow,
    pow_add, coeff_mul]
  simp only [coeff_X_add_one_pow]
  have hz (u : ℕ × ℕ) (hu : u ∈ antidiagonal (Q-1-i)) (hne : u.1 ≠ Q-P) :
      ((2*(Q-P)).choose u.1 : ZMod m) * ((s+1).choose u.2 : ZMod m) = 0 := by
    have hsum := mem_antidiagonal.mp hu
    by_cases hgt : s+1 < u.2
    · rw [Nat.choose_eq_zero_of_lt hgt,Nat.cast_zero,mul_zero]
    have hd := hc u.1 (by omega) (by omega) hne
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
  by_cases h : i < P
  · have ht : (Q-P,P-1-i) ∈ antidiagonal (Q-1-i) := by
      apply mem_antidiagonal.mpr
      change Q-P+(P-1-i) = Q-1-i
      omega
    rw [sum_eq_single_of_mem _ ht]
    · rw [row, if_pos h]
    intro u hu hne
    apply hz u hu
    intro he
    have hsum := mem_antidiagonal.mp hu
    exact hne (Prod.ext he (by change u.2 = P-1-i; omega))
  · rw [row, if_neg h, Nat.cast_zero, mul_zero]
    apply sum_eq_zero
    intro u hu
    have hsum := mem_antidiagonal.mp hu
    exact hz u hu (by omega)

/-- Multiplying the central congruence by the residual power and applying
Pascal gives the unsigned right hand side of the mixed equation. -/
theorem mixed (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A)
    (hi : i < 2*p^(A-1)-2-s) :
    (2*(p^A-p^(A-1))+s+1).choose (p^A-1-i) ≡
      (2*(p^A-p^(A-1))).choose (p^A-p^(A-1)) *
        (row (p^(A-1)) s i + row (p^(A-1)) s (i+1)) [MOD p^2] := by
  have hPQ : 2*p^(A-1) ≤ p^A := by
    have h := Nat.mul_le_mul_right (p^(A-1)) hp.two_le
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ A)] at h
    exact h
  rw [Nat.add_assoc, ← row_pascal]
  exact convolve hPQ hi (fun _ => central hp h3 hA)

#print axioms convolve
#print axioms mixed

end GrossCrossings.Directional.LensStop53
