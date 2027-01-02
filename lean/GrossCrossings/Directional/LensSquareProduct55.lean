import GrossCrossings.Directional.LensAdvanceSelected54
import GrossCrossings.Directional.LensStopShift53
import GrossCrossings.Directional.LensSquareFirst55

/-! # The reduced-power product at square width

When j exceeds the units digit of i, the first coefficient is zero.
Otherwise removing the high block from the second coefficient leaves
the complementary choice from that digit after j elements were taken.
-/

namespace GrossCrossings.Directional.LensSquare55

private theorem product_tail {p : ℕ} (hp : p.Prime) (a i j : ℕ) (ha : a < p) (hj : j ≤ a) :
    ((i%p).choose j : ZMod p) * ((i+(p-1)*j).choose (a-j) : ZMod p) =
      ((i%p).choose a : ZMod p) * (a.choose j : ZMod p) := by
  rw [← Nat.cast_mul ((i%p).choose a) (a.choose j), Nat.choose_mul hj, Nat.cast_mul]
  by_cases hb : j ≤ i%p
  · have hs : i+(p-1)*j = p*(i/p+j)+(i%p-j) := by
      have := Nat.mod_add_div i p
      have hle := Nat.le_mul_of_pos_left j hp.pos
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add]
      omega
    have hd : p^1 ∣ p*(i/p+j) := by rw [pow_one]; exact dvd_mul_right _ _
    rw [hs, LensStop53.choose_shift hp hd (by rw [pow_one]; omega)]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hb), Nat.cast_zero, zero_mul, zero_mul]

/-- A reduced-power coefficient with a below p factors as an alternating
binomial row times one scalar depending only on the units digit. -/
theorem product {p : ℕ} (hp : p.Prime) (a i j : ℕ) (ha : a < p) (hj : j ≤ a)
    (hi : i+(p-1)*a ≤ p^2-1) :
    ((p^2-1-(i+(p-1)*j)).choose j : ZMod p) *
      ((i+(p-1)*j).choose (a-j) : ZMod p) =
    (-1 : ZMod p)^j * ((i%p).choose a : ZMod p) * (a.choose j : ZMod p) := by
  have hi' := (Nat.add_le_add_left (Nat.mul_le_mul_left (p-1) hj) i).trans hi
  rw [first hp i j (hj.trans_lt ha) hi', mul_assoc, product_tail hp a i j ha hj, mul_assoc]

#print axioms product

end GrossCrossings.Directional.LensSquare55
