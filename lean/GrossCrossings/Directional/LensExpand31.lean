import Mathlib.Data.Nat.Choose.Sum

/-!
# Reduction of a three-term power to its interior coefficients

The outer expansion isolates powers of E. In the inner expansion the
nilpotence bounds exclude both ends, leaving only positive powers of E.
-/

namespace GrossCrossings.Directional.LensExpand31

theorem expand_zero {R : Type*} [CommRing R] {X Y E : R} {Q C : ℕ}
    (hq : 0 < Q) (hc : C ≤ Q) (hx : X ^ Q = 0) (hy : Y ^ Q = 0) (he : E ^ C = 0)
    (term : ∀ j k l : ℕ, 0 < j → j < C → k < Q → l < Q → k + l + j + 1 = 2 * Q →
      ((k + l).choose k : R) * X ^ k * Y ^ l * E ^ j = 0) :
    (X + Y + E) ^ (2 * Q - 1) = 0 := by
  rw [add_comm (X + Y) E, add_pow]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j < C
  · let t := 2 * Q - 1 - j
    have ht : t + j + 1 = 2 * Q := by
      have hjq := hj.trans_le hc
      have hpos : 1 ≤ 2 * Q := Nat.mul_pos (by decide) hq
      have hjt : j ≤ 2 * Q - 1 := by omega
      unfold t
      rw [Nat.sub_add_cancel hjt, Nat.sub_add_cancel hpos]
    suffices h : (X + Y) ^ t * E ^ j = 0 by
      rw [mul_comm (E ^ j), h, zero_mul]
    rw [add_pow, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have hkt := Finset.mem_range.mp hk
    let l := t - k
    have hkl : k + l = t := by unfold l; omega
    change X ^ k * Y ^ l * (t.choose k : R) * E ^ j = 0
    by_cases hkq : k < Q
    · by_cases hlq : l < Q
      · rw [mul_comm _ (t.choose k : R), ← mul_assoc, ← hkl]
        exact term j k l (by omega) hj hkq hlq (by omega)
      · rw [pow_eq_zero_of_le (le_of_not_gt hlq) hy, mul_zero, zero_mul, zero_mul]
    · rw [pow_eq_zero_of_le (le_of_not_gt hkq) hx, zero_mul, zero_mul, zero_mul]
  · rw [pow_eq_zero_of_le (le_of_not_gt hj) he, zero_mul, zero_mul]

#print axioms expand_zero

end GrossCrossings.Directional.LensExpand31
