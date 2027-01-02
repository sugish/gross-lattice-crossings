import GrossCrossings.Directional.LensPolyBin56

/-! # One monomial after the total reduced-power substitution -/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset

/-- The outer coefficient records the operation index j. On the inner
variable the selected term has exponent n−j+pj for j at most n.
Beyond n both sides vanish, independently of the truncated subtraction. -/
theorem mon_coeff (p n j : ℕ) (c : ZMod p) (hp : 1 ≤ p) :
    (C (C c) * (C X + C (X^p) * X)^n : Polynomial (Polynomial (ZMod p))).coeff j =
      monomial (n+(p-1)*j) (c * (n.choose j : ZMod p)) := by
  rw [coeff_C_mul, binomial]
  by_cases hj : j ≤ n
  · have he : n-j+p*j = n+(p-1)*j := by
      have := Nat.le_mul_of_pos_left j hp
      rw [Nat.sub_mul, Nat.one_mul]
      omega
    rw [← C_mul_X_pow_eq_monomial, map_mul, C_eq_natCast, ← he, pow_add, pow_mul]
    simp only [mul_assoc]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

#print axioms mon_coeff

end GrossCrossings.Directional.LensPoly56
