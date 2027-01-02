import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Ring

/-! # Lucas congruences for the odd-prime cubic family

The coefficients are taken in ZMod p throughout. The endpoint j = p
in the shifted family is decided by the second digit rather than the first.
-/

namespace GrossCrossings.Directional.LensLucas47

def w (p : ℕ) := p-1

def m (p : ℕ) := p^3-1

def K (p : ℕ) := 2*p^3-p^2-p+1

def L (p : ℕ) := w p * (p+2)

variable {p j : ℕ}

private theorem lucas (hp : p.Prime) (n k : ℕ) :
    (n.choose k : ZMod p) = ((n%p).choose (k%p) : ZMod p) * ((n/p).choose (k/p) : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

theorem second_digit (hp : p.Prime) (n : ℕ) :
    (n.choose p : ZMod p) = ((n/p : ℕ) : ZMod p) := by
  rw [lucas hp, Nat.mod_self, Nat.div_self hp.pos, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_mul]

theorem shift_zero (hp : p.Prime) (hj : 0 < j) (hj' : j ≤ p) :
    ((m p - w p*j).choose j : ZMod p) = 0 := by
  have hjp : j ≤ p^2 := hj'.trans (Nat.le_self_pow (by decide) _)
  have he : m p - w p*j = j-1 + p*(p^2-j) := by
    unfold m w
    rw [Nat.sub_mul, one_mul, Nat.mul_sub, show p*p^2 = p^3 by ring]
    have h₁ : j ≤ p*j := Nat.le_mul_of_pos_left j hp.pos
    have h₂ : p*j ≤ p^3 := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left p hjp
    omega
  rcases lt_or_eq_of_le hj' with h | rfl
  · rw [lucas hp, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : j-1 < p),
      Nat.mod_eq_of_lt h, Nat.choose_eq_zero_of_lt (by omega : j-1 < j),
      Nat.cast_zero, zero_mul]
  · rw [second_digit hp, he, Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (by omega : j-1 < j), zero_add, Nat.cast_sub hjp,
      Nat.cast_pow, ZMod.natCast_self, zero_pow (by decide : 2 ≠ 0), sub_zero]

private theorem second_neg (hp : p.Prime) (a : ℕ) (ha : 0 < a) :
    ((1+p*(p*a-1)).choose p : ZMod p) = -1 := by
  rw [second_digit hp, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hp.one_lt, zero_add,
    Nat.cast_sub (Nat.mul_pos hp.pos ha), Nat.cast_mul, ZMod.natCast_self,
    zero_mul, Nat.cast_one, zero_sub]

theorem mL_neg (hp : p.Prime) (h3 : 3 ≤ p) :
    ((m p-L p).choose p : ZMod p) = -1 := by
  have he : m p - L p = 1+p*(p*(p-1)-1) := by
    have hle : 1+L p+(1+p*(p*(p-1)-1)) = p^3 := by
      have hv : L p + p = p^2 + (2*p-2) := by
        unfold L w
        rw [Nat.sub_mul, one_mul, mul_add, pow_two, mul_comm p 2]
        omega
      rw [Nat.mul_sub, mul_one, Nat.mul_sub, mul_one, ← pow_two, Nat.mul_sub,
        show p*p^2 = p^3 by ring, ← pow_two]
      have hs : p ≤ p^2 := Nat.le_self_pow (by decide) _
      have ht : p^2+p ≤ p^3 := by
        calc
          _ ≤ 2*p^2 := by omega
          _ ≤ p*p^2 := Nat.mul_le_mul_right _ (by omega)
          _ = p^3 := by ring
      omega
    unfold m
    omega
  rw [he]
  exact second_neg hp _ (by omega)

theorem K_neg (hp : p.Prime) (h3 : 3 ≤ p) :
    ((K p).choose p : ZMod p) = -1 := by
  have he : K p = 1+p*(p*(2*p-1)-1) := by
    unfold K
    rw [Nat.mul_sub, mul_one, Nat.mul_sub, mul_one, Nat.mul_sub,
      show p * (p * (2*p)) = 2*p^3 by ring, ← pow_two]
    omega
  rw [he]
  exact second_neg hp _ (by omega)

theorem w_sign (hp : p.Prime) (hj : j ≤ w p) :
    ((w p).choose j : ZMod p) = (-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjp : j+1 < p := by unfold w at hj; omega
    have hzero : (p.choose (j+1) : ZMod p) = 0 := by
      rw [lucas hp, Nat.mod_self, Nat.mod_eq_of_lt hjp,
        Nat.choose_eq_zero_of_lt (Nat.succ_pos j), Nat.cast_zero, zero_mul]
    have hs : ((w p).choose j : ZMod p) + ((w p).choose (j+1) : ZMod p) = 0 := by
      rw [← Nat.cast_add, ← Nat.choose_succ_succ', show w p+1 = p by unfold w; omega]
      exact hzero
    rw [pow_succ, mul_neg_one, ← ih (by omega)]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hs)

theorem pw_zero (hp : p.Prime) (_hj : j ≤ p*w p) (hnd : ¬p ∣ j) :
    ((p*w p).choose j : ZMod p) = 0 := by
  have h : 0 < j % p := Nat.pos_of_ne_zero (fun e => hnd (Nat.dvd_of_mod_eq_zero e))
  rw [lucas hp, Nat.mul_mod_right, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

theorem pw_sign (hp : p.Prime) (hj : j ≤ w p) :
    ((p*w p).choose (p*j) : ZMod p) = (-1)^j := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← w_sign hp hj, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_mul_mul_modEq_choose_nat

#print axioms shift_zero
#print axioms mL_neg
#print axioms K_neg
#print axioms w_sign
#print axioms pw_zero
#print axioms pw_sign

end GrossCrossings.Directional.LensLucas47
