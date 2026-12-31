import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat

/-! # Uniform bounds for consecutive differences up to a power

Monotonicity, the estimate of Minowa, Corollary 5.4, and a linear upper
bound suffice. No exact value at a power is required.
-/

namespace GrossCrossings.Directional.LensPeak31

/-- Largest consecutive difference on `1 ≤ m ≤ b`, with value zero for `b = 0`. -/
def peak (T : ℕ → ℕ) (b : ℕ) : ℕ :=
  (Finset.Icc 1 b).sup fun m => T m - T (m - 1)

variable {T : ℕ → ℕ} {p : ℕ}
    (hp : 3 ≤ p)
    (hmono : Monotone T)
    (hMinowa : ∀ k : ℕ, p ^ 3 ≤ k →
      4 * k + 1 < T (k + (p ^ 2 + p + 1) * Nat.log p k + 4 * p + 1))
    (hupper : ∀ m : ℕ, T m ≤ 4 * m + 1)

include hp hmono hMinowa hupper

/-- For large indices the shifted comparison fits below `m`. Its base
index lies strictly below `p ^ a`, saving one logarithmic step. -/
theorem jump_lt_of_threshold {a m : ℕ} (hm : m ≤ p ^ a)
    (hthreshold : p ^ 3 + (p ^ 2 + p + 1) * (a - 1) + 4 * p + 2 ≤ m) :
    T m - T (m - 1) < 4 * ((p ^ 2 + p + 1) * (a - 1) + 4 * p + 2) := by
  let k := m - ((p ^ 2 + p + 1) * (a - 1) + 4 * p + 2)
  have hk : p ^ 3 ≤ k := by omega
  have hk0 : 0 < k := (Nat.pow_pos (by omega : 0 < p)).trans_le hk
  have hlt : k < p ^ a := by omega
  have hlog : Nat.log p k ≤ a - 1 := by
    have := Nat.log_lt_of_lt_pow hk0.ne' hlt
    omega
  have hstep := Nat.mul_le_mul_left (p ^ 2 + p + 1) hlog
  have hidx : k + (p ^ 2 + p + 1) * Nat.log p k + 4 * p + 1 ≤ m - 1 := by
    omega
  have hlower := (hMinowa k hk).trans_le (hmono hidx)
  have htop := hupper m
  omega

theorem jump_lt {a m : ℕ} (hm : m ≤ p ^ a) :
    T m - T (m - 1) < 4 * (p ^ 3 + (p ^ 2 + p + 1) * (a - 1) + 4 * p + 2) := by
  by_cases h : p ^ 3 + (p ^ 2 + p + 1) * (a - 1) + 4 * p + 2 ≤ m
  · have := jump_lt_of_threshold hp hmono hMinowa hupper hm h
    omega
  · have := hupper m
    omega

theorem jump_le {a m : ℕ} (hm : m ≤ p ^ a) :
    T m - T (m - 1) ≤ 4 * (p ^ 3 + (p ^ 2 + p + 1) * a + 4 * p + 2) + 1 := by
  have hstep := Nat.mul_le_mul_left (p ^ 2 + p + 1) (Nat.sub_le a 1)
  have := jump_lt hp hmono hMinowa hupper hm
  omega

theorem peak_lt (a : ℕ) :
    peak T (p ^ a) < 4 * (p ^ 3 + (p ^ 2 + p + 1) * (a - 1) + 4 * p + 2) := by
  apply (Finset.sup_lt_iff (by change 0 < _; omega)).mpr
  intro m hm
  exact jump_lt hp hmono hMinowa hupper (Finset.mem_Icc.mp hm).2

theorem peak_le (a : ℕ) :
    peak T (p ^ a) ≤ 4 * (p ^ 3 + (p ^ 2 + p + 1) * a + 4 * p + 2) + 1 := by
  apply Finset.sup_le_iff.mpr
  intro m hm
  exact jump_le hp hmono hMinowa hupper (Finset.mem_Icc.mp hm).2

#print axioms jump_le
#print axioms peak_lt
#print axioms peak_le

end GrossCrossings.Directional.LensPeak31
