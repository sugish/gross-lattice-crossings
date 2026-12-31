import Mathlib.Data.Nat.Log

/-! # Consecutive differences at powers of a fixed base

The Farber–Grant values and the estimate of Minowa, Corollary 5.4, enter
as hypotheses on a monotone sequence. The comparison index is strictly
below the power, so its integer logarithm is at most `a - 1`.
-/

namespace GrossCrossings.Directional.LensRates31

variable {T : ℕ → ℕ} {p : ℕ}
    (hp : 3 ≤ p)
    (hFG : ∀ a : ℕ, 1 ≤ a → T (p ^ a) = 4 * p ^ a + 1)
    (hmono : Monotone T)
    (hMinowa : ∀ m : ℕ, p ^ 3 ≤ m →
      4 * m + 1 < T (m + (p ^ 2 + p + 1) * Nat.log p m + 4 * p + 1))

include hp hFG hmono hMinowa

/-- Choose the comparison index so that the shifted argument in the
lower bound is at most the predecessor of `p ^ a`. -/
theorem jump_lt {a : ℕ} (ha : 1 ≤ a)
    (hthreshold : p ^ 3 + (p ^ 2 + p + 1) * (a - 1) + 4 * p + 2 ≤ p ^ a) :
    T (p ^ a) - T (p ^ a - 1) < 4 * ((p ^ 2 + p + 1) * (a - 1) + 4 * p + 2) := by
  let m := p ^ a - ((p ^ 2 + p + 1) * (a - 1) + 4 * p + 2)
  have hm : p ^ 3 ≤ m := by unfold m; omega
  have hm0 : 0 < m := (Nat.pow_pos (by omega : 0 < p)).trans_le hm
  have hlt : m < p ^ a := by unfold m; omega
  have hlog : Nat.log p m ≤ a - 1 := by
    have := Nat.log_lt_of_lt_pow hm0.ne' hlt
    omega
  have hstep := Nat.mul_le_mul_left (p ^ 2 + p + 1) hlog
  have hidx : m + (p ^ 2 + p + 1) * Nat.log p m + 4 * p + 1 ≤ p ^ a - 1 := by
    omega
  have hlower := (hMinowa m hm).trans_le (hmono hidx)
  rw [hFG a ha]
  omega

theorem jump_le {a : ℕ} (ha : 1 ≤ a)
    (hthreshold : p ^ 3 + (p ^ 2 + p + 1) * a + 4 * p + 2 ≤ p ^ a) :
    T (p ^ a) - T (p ^ a - 1) ≤ 4 * ((p ^ 2 + p + 1) * a + 4 * p + 2) := by
  have hstep := Nat.mul_le_mul_left (p ^ 2 + p + 1) (Nat.sub_le a 1)
  have := jump_lt hp hFG hmono hMinowa ha (by omega)
  omega

/-- Below the threshold the value at the power itself bounds the difference. -/
theorem jump_lt_all {a : ℕ} (ha : 1 ≤ a) :
    T (p ^ a) - T (p ^ a - 1) <
      4 * (p ^ 3 + (p ^ 2 + p + 1) * (a - 1) + 4 * p + 2) := by
  by_cases h : p ^ 3 + (p ^ 2 + p + 1) * (a - 1) + 4 * p + 2 ≤ p ^ a
  · have := jump_lt hp hFG hmono hMinowa ha h
    omega
  · rw [hFG a ha]
    omega

theorem jump_le_all {a : ℕ} (ha : 1 ≤ a) :
    T (p ^ a) - T (p ^ a - 1) ≤
      4 * (p ^ 3 + (p ^ 2 + p + 1) * a + 4 * p + 2) + 1 := by
  have hstep := Nat.mul_le_mul_left (p ^ 2 + p + 1) (Nat.sub_le a 1)
  have := jump_lt_all hp hFG hmono hMinowa ha
  omega

#print axioms jump_le
#print axioms jump_le_all

end GrossCrossings.Directional.LensRates31
