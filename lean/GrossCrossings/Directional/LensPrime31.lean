import GrossCrossings.Directional.LensSphere31
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Prime orders and two central binomial coefficients

A prime order supplies a nonidentity scalar. The two divisibility tests
for the Farber–Grant bound follow from the factorial identity and Lucas's theorem.
-/

namespace GrossCrossings.Directional.LensPrime31

open GrossCrossings.Directional.LensSphere31

variable {p : ℕ}

/-- There is a nonidentity complex root of unity of prime order. -/
theorem exists_ne_one (hp : p.Prime) : ∃ w : C p, w ≠ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (C p) = p := Complex.card_rootsOfUnity p
  have : Nontrivial (C p) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]
    exact hp.one_lt)
  exact exists_ne (1 : C p)

/-- The middle coefficient in row `p - 1` is prime to `p`. -/
theorem not_dvd_choose_pred (hp : p.Prime) : ¬p ∣ Nat.choose (p - 1) ((p - 1) / 2) := by
  intro h
  have hd : p ∣ Nat.factorial (p - 1) := by
    rw [← Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self (p - 1) 2), Nat.mul_assoc]
    exact dvd_mul_of_dvd_left h _
  exact (Nat.not_le.mpr (Nat.sub_lt hp.pos Nat.one_pos)) (hp.dvd_factorial.mp hd)

/-- Lucas reduces the coefficient in row `2 * p ^ a` to the one in row two. -/
theorem not_dvd_choose_pow (hp : p.Prime) (h3 : 3 ≤ p) (a : ℕ) :
    ¬p ∣ Nat.choose (2 * p ^ a) (p ^ a) := by
  have : Fact p.Prime := ⟨hp⟩
  have h : Nat.ModEq p (Nat.choose (2 * p ^ a) (p ^ a)) 2 := by
    simpa only [mul_one, Nat.choose_one_right, mul_comm (p ^ a) 2] using
      Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := a) (a := 2) (b := 1)
  intro hd
  have h2 : p ≤ 2 := Nat.le_of_dvd (by decide) ((h.dvd_iff dvd_rfl).mp hd)
  omega

#print axioms exists_ne_one
#print axioms not_dvd_choose_pred
#print axioms not_dvd_choose_pow

end GrossCrossings.Directional.LensPrime31
