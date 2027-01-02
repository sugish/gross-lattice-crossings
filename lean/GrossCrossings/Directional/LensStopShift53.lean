import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic

/-! # Two coefficient identities for the stopping test

Extracting a coefficient after Frobenius at p^B retains the boundary
terms, including B = 0. An explicit inequality guards natural subtraction.
-/

namespace GrossCrossings.Directional.LensStop53

open Polynomial Finset

theorem pow_select_power {p s : ℕ} (hp : p.Prime) (B a n : ℕ) :
    (∑ j ∈ range (a+1), (a.choose j : ZMod p) *
      (if p^B*j ≤ n then (s.choose (n-p^B*j) : ZMod p) else 0)) =
      ((s+p^B*a).choose n : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← coeff_X_add_one_pow (ZMod p) (s+p^B*a) n, pow_add, pow_mul, add_pow_char_pow,
    one_pow, add_pow (X^(p^B) : (ZMod p)[X]) 1 a, Finset.mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, ← pow_mul, ← C_eq_natCast, ← mul_assoc, coeff_mul_C,
    coeff_mul_X_pow', coeff_X_add_one_pow, mul_comm]

theorem pow_select {p s : ℕ} (hp : p.Prime) (a n : ℕ) :
    (∑ j ∈ range (a+1), (a.choose j : ZMod p) *
      (if p*j ≤ n then (s.choose (n-p*j) : ZMod p) else 0)) =
      ((s+p*a).choose n : ZMod p) := by
  simpa only [pow_one] using pow_select_power (s := s) hp 1 a n

theorem choose_shift {p B r m j : ℕ} (hp : p.Prime) (hm : p^B ∣ m) (hj : j < p^B) :
    ((m+r).choose j : ZMod p) = (r.choose j : ZMod p) := by
  obtain ⟨a, rfl⟩ := hm
  rw [Nat.add_comm, ← pow_select_power hp, sum_eq_single 0]
  · simp
  · intro i _ hi
    have h : j < p^B*i := hj.trans_le (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi))
    rw [if_neg h.not_ge, mul_zero]
  · simp

#print axioms pow_select_power
#print axioms pow_select
#print axioms choose_shift

end GrossCrossings.Directional.LensStop53
