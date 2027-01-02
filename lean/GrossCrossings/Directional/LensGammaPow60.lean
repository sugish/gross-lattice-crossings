import Mathlib.Data.Nat.Basic

/-! # A bound on representatives for the digit cylinders

For every integer base `p ≥ 2`, an exponent at least `1 + a / (p - 1)`
gives a modulus strictly greater than the nonnegative representative `a`.
-/

namespace GrossCrossings.Directional.LensGamma60

theorem lt_base_pow {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    a < p ^ (1 + a / (p - 1)) := by
  have grow (q : ℕ) : q + 1 ≤ p ^ q := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.pow_succ]
      exact le_trans (by omega : q.succ + 1 ≤ (q + 1) * 2) (Nat.mul_le_mul ih hp)
  have hr := Nat.mod_lt a (show 0 < p - 1 by omega)
  calc
    a = (p - 1) * (a / (p - 1)) + a % (p - 1) := (Nat.div_add_mod _ _).symm
    _ < (p - 1) * (a / (p - 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left hr _
    _ ≤ p * p ^ (a / (p - 1)) := Nat.mul_le_mul (Nat.sub_le _ _) (grow _)
    _ = _ := by rw [Nat.pow_add, Nat.pow_one]

theorem lt_modulus {p a G : ℕ} (hp : 2 ≤ p) (hG : 1 + a / (p - 1) ≤ G) :
    a < p ^ G :=
  lt_of_lt_of_le (lt_base_pow hp a) (Nat.pow_le_pow_right (by omega) hG)

#print axioms lt_base_pow
#print axioms lt_modulus

end GrossCrossings.Directional.LensGamma60
