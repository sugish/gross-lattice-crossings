import GrossCrossings.Directional.LensSquareFirst55
import Mathlib.Data.Nat.Choose.Lucas

/-! # Termwise vanishing in high degrees at the square exponent

For j below p, the first factor vanishes if j exceeds the row index.
In the remaining interior case the second factor has an impossible
units digit. Both endpoints vanish already over the integers.
-/

namespace GrossCrossings.Directional.LensSquare55

private theorem low_digit_zero {p n k : ℕ} (hp : p.Prime) (hk : k < p) (h : n%p < k) :
    (n.choose k : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : (n.choose k : ZMod p) =
      ((n%p).choose (k%p) : ZMod p) * ((n/p).choose (k/p) : ZMod p) := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [he, Nat.mod_eq_of_lt hk, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

/-- All surviving rows of positive index at least p have zero summands. -/
theorem high {p : ℕ} (hp : p.Prime) (a i j : ℕ) (ha : p ≤ a)
    (hj : j ≤ a) (hi : i+(p-1)*a ≤ p^2-1) :
    (((p^2-1-(i+(p-1)*j)).choose j : ZMod p) *
      ((i+(p-1)*j).choose (a-j) : ZMod p)) = 0 := by
  have hpos := hp.two_le
  have hbase : (p-1)*p = p^2-p := by rw [Nat.sub_mul, one_mul, sq]
  have hw := Nat.mul_le_mul_left (p-1) ha
  rw [hbase] at hw
  have hi' : i < p := by omega
  by_cases hj₀ : j = 0
  · subst j
    rw [Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
      Nat.choose_eq_zero_of_lt (hi'.trans_le ha), Nat.cast_zero, mul_zero]
  rcases lt_or_ge j p with hjp | hjp
  · have hrow : i+(p-1)*j ≤ p^2-1 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left (p-1) hj) i).trans hi
    rcases lt_or_ge i j with hij | hij
    · rw [first hp i j hjp hrow, Nat.mod_eq_of_lt hi',
        Nat.choose_eq_zero_of_lt hij, Nat.cast_zero, mul_zero, zero_mul]
    have ha' : a = p := by
      by_contra hne
      have hv := Nat.mul_le_mul_left (p-1) (show p+1 ≤ a by omega)
      rw [Nat.mul_add, mul_one, hbase] at hv
      omega
    have hm : i+(p-1)*j = i-j+p*j := by
      have hj' := Nat.le_mul_of_pos_left j hp.pos
      rw [Nat.sub_mul, one_mul]
      omega
    suffices hzero : ((i+(p-1)*j).choose (a-j) : ZMod p) = 0 by rw [hzero, mul_zero]
    apply low_digit_zero hp (by omega)
    rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i-j < p)]
    omega
  · have hv := Nat.mul_le_mul_left (p-1) hjp
    rw [hbase] at hv
    rw [Nat.choose_eq_zero_of_lt (by omega : p^2-1-(i+(p-1)*j) < j), Nat.cast_zero,
      zero_mul]

#print axioms high

end GrossCrossings.Directional.LensSquare55
