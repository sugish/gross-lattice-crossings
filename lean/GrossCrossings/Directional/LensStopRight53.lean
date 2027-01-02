import GrossCrossings.Directional.LensStop53
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Multiplicity

/-! # Vanishing of the right side of the reduced-power rows

Vandermonde collapses the whole sum to one coefficient. Its reduced
top index is strictly below its lower index up to the correct width.
One position beyond this width the coefficient is exactly one.
-/

namespace GrossCrossings.Directional.LensStop53

open Finset

private theorem row_convolution (P s i m : ℕ) :
    (∑ j ∈ range (m+1), row P s (i+j) * m.choose j) = row P (s+m) i := by
  by_cases hi : i < P
  · have truncate : (∑ j ∈ range (m+1), row P s (i+j) * m.choose j) =
        ∑ j ∈ range (P-1-i+1), row P s (i+j) * m.choose j := by
      rcases le_total m (P-1-i) with h | h
      · apply sum_subset (range_mono (Nat.succ_le_succ h))
        intro j _ hj
        have hlt : m < j := by rw [mem_range] at hj; omega
        rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
      · symm
        apply sum_subset (range_mono (Nat.succ_le_succ h))
        intro j _ hj
        rw [mem_range] at hj
        rw [row, if_neg (by omega : ¬ i+j < P), zero_mul]
    rw [truncate, show row P (s+m) i = (m+s).choose (P-1-i) by
      rw [row, if_pos hi, Nat.add_comm s], Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range_succ_iff.mp hj
    change row P s (i+j) * m.choose j = m.choose j * s.choose (P-1-i-j)
    rw [row, if_pos (by omega : i+j < P), Nat.sub_add_eq, mul_comm]
  · rw [show row P (s+m) i = 0 by rw [row, if_neg hi]]
    apply sum_eq_zero
    intro j _
    rw [row, if_neg (by omega : ¬ i+j < P), zero_mul]

theorem right_row (p P s a i : ℕ) :
    right p P s a i = (row P (s+(p-1)*a) i : ZMod p) := by
  rw [right, ← row_convolution]
  simp only [Nat.cast_sum, Nat.cast_mul]

/-- Below degree `p^B`, adding `p^B` to the top index has no effect. -/
theorem choose_shift_right {p B k : ℕ} (hp : p.Prime) (hk : k < p^B) (n : ℕ) :
    (((p^B+n).choose k) : ZMod p) = (n.choose k : ZMod p) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos k))]
  · simp
  · intro j hj hj₀
    have hlt : j < p^B := (mem_range_succ_iff.mp hj).trans_lt hk
    have hz : ((p^B).choose j : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_pow hj₀ hlt.ne)
    change (((p^B).choose j * n.choose (k-j) : ℕ) : ZMod p) = 0
    rw [Nat.cast_mul, hz, zero_mul]

theorem right_zero {p B s a i : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (hs : p^B ≤ s+(p-1)) (ha : 1 ≤ a)
    (hi : i+(p-1)*a ≤ 2*p^B-2-s) :
    right p (p^B) s a i = 0 := by
  have hw := Nat.le_mul_of_pos_right (p-1) ha
  have hi' : i < p^B := by omega
  have hn : s+(p-1)*a = p^B + (s+(p-1)*a-p^B) := by omega
  have hx : s+(p-1)*a-p^B < p^B-1-i := by omega
  rw [right_row, row, if_pos hi', hn, choose_shift_right hp (by omega : p^B-1-i < p^B),
    Nat.choose_eq_zero_of_lt hx, Nat.cast_zero]

/-- The exact endpoint explains why increasing the width by one fails. -/
theorem right_boundary {p B s a i : ℕ} (hp : p.Prime)
    (hs : p^B ≤ s+(p-1)) (ha : 1 ≤ a)
    (hi : i+(p-1)*a+s+1 = 2*p^B) :
    right p (p^B) s a i = 1 := by
  have hw := Nat.le_mul_of_pos_right (p-1) ha
  have hi' : i < p^B := by omega
  have hn : s+(p-1)*a = p^B + (p^B-1-i) := by omega
  rw [right_row, row, if_pos hi', hn, choose_shift_right hp (by omega : p^B-1-i < p^B),
    Nat.choose_self, Nat.cast_one]

#print axioms right_row
#print axioms choose_shift_right
#print axioms right_zero
#print axioms right_boundary

end GrossCrossings.Directional.LensStop53
