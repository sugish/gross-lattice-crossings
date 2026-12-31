import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Translation and norm of a cyclic carry

The convention here counts a strict descent from the first argument to
the second. With this convention the orbit sum is the second minus the
first argument, for either choice of generator `1` or `-1`.
-/

namespace GrossCrossings.Directional.LensCarry32

open Finset

variable {p : ℕ} [NeZero p]

/-- The carry in the subtraction of the first representative from the second. -/
def c (x y : ZMod p) : ZMod p := if y.val < x.val then 1 else 0

/-- Translation changes the carry by a difference of vertex functions. -/
theorem translate (a : ZMod p) : ∃ f : ZMod p → ZMod p, ∀ x y,
    c (x + a) (y + a) = c x y + (f x - f y) := by
  refine ⟨fun z => if z.val + a.val < p then 1 else 0, ?_⟩
  intro x y
  have hx := x.val_lt
  have hy := y.val_lt
  simp only [c]
  by_cases hxa : x.val + a.val < p
  · rw [if_pos hxa, ZMod.val_add_of_lt hxa]
    by_cases hya : y.val + a.val < p
    · simp only [if_pos hya, ZMod.val_add_of_lt hya, Nat.add_lt_add_iff_right, sub_self, add_zero]
    · rw [if_neg hya, ZMod.val_add_of_le (le_of_not_gt hya),
        if_pos (by omega : y.val + a.val - p < x.val + a.val),
        if_neg (by omega : ¬y.val < x.val), sub_zero, zero_add]
  · rw [if_neg hxa, ZMod.val_add_of_le (le_of_not_gt hxa)]
    by_cases hya : y.val + a.val < p
    · rw [if_pos hya, ZMod.val_add_of_lt hya,
        if_neg (by omega : ¬y.val + a.val < x.val + a.val - p),
        if_pos (by omega : y.val < x.val), zero_sub, add_neg_cancel]
    · simp only [if_neg hya, ZMod.val_add_of_le (le_of_not_gt hya), sub_self, add_zero,
        show y.val + a.val - p < x.val + a.val - p ↔ y.val < x.val by omega]

/-- Reindex the orbit by its least nonnegative representatives. -/
private theorem orbit_sum (x a : ZMod p) (ha : a = 1 ∨ a = -1) (f : ℕ → ZMod p) :
    ∑ r ∈ range p, f (x + r * a).val = ∑ r ∈ range p, f r := by
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> simp
  refine sum_bij' (fun r _ => (x + (r : ZMod p) * a).val)
    (fun t _ => (((t : ZMod p) - x) * a).val)
    (fun _ _ => mem_range.mpr (ZMod.val_lt _)) (fun _ _ => mem_range.mpr (ZMod.val_lt _))
    ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    rw [ZMod.natCast_zmod_val, add_sub_cancel_left, mul_assoc, haa, mul_one,
      ZMod.val_natCast_of_lt (mem_range.mp hr)]
  · intro t ht
    rw [ZMod.natCast_zmod_val, mul_assoc, haa, mul_one, add_sub_cancel,
      ZMod.val_natCast_of_lt (mem_range.mp ht)]

private theorem c_as_interval (x y : ZMod p) :
    c x y = if y.val < (y - x).val then 1 else 0 := by
  have he : ((y - x) + x).val = y.val := by rw [sub_add_cancel]
  have hx := x.val_lt
  have hdiff := (y - x).val_lt
  have hiff : y.val < x.val ↔ y.val < (y - x).val := by
    by_cases h : (y - x).val + x.val < p
    · rw [ZMod.val_add_of_lt h] at he
      omega
    · rw [ZMod.val_add_of_le (le_of_not_gt h)] at he
      omega
  simp only [c, hiff]

/-- The sum of the carries around the orbit recovers the difference. -/
theorem norm_c (x y a : ZMod p) (ha : a = 1 ∨ a = -1) :
    ∑ r ∈ range p, c (x + (r : ZMod p) * a) (y + (r : ZMod p) * a) = y - x := by
  simp only [c_as_interval, add_sub_add_right_eq_sub]
  rw [orbit_sum y a ha (fun t => if t < (y - x).val then 1 else 0), ← sum_filter]
  have hf : (range p).filter (fun t => t < (y - x).val) = range (y - x).val := by
    ext t
    rw [mem_filter, mem_range, mem_range]
    have := (y - x).val_lt
    omega
  rw [hf, sum_const, card_range, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- For odd modulus the orbit of the coordinate has zero sum. -/
theorem norm_u (x a : ZMod p) (ho : Odd p) (ha : a = 1 ∨ a = -1) :
    ∑ r ∈ range p, (x + (r : ZMod p) * a) = 0 := by
  have horbit := orbit_sum x a ha (fun t => (t : ZMod p))
  simp only [ZMod.natCast_zmod_val] at horbit
  rw [horbit, ← Nat.cast_sum, sum_range_id]
  obtain ⟨k, hk⟩ := ho
  rw [show p - 1 = k * 2 by omega, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2),
    Nat.cast_mul, ZMod.natCast_self, zero_mul]

#print axioms translate
#print axioms norm_c
#print axioms norm_u

end GrossCrossings.Directional.LensCarry32
