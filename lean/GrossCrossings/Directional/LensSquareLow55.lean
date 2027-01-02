import GrossCrossings.Directional.LensSquareProduct55
import GrossCrossings.Directional.LensSquareFlat55

/-! # Vanishing at reduced-power indices below p

If a exceeds the least digit of i then the common binomial factor
vanishes. Otherwise the sequence is constant over the required terms
and its alternating binomial sum vanishes.
-/

namespace GrossCrossings.Directional.LensSquare55

open Finset LensContradiction47 LensAdvance54

theorem low {p : ℕ} {f : ℕ → ℤ} (hp : p.Prime) (hf : Flat p f) (a i : ℕ)
    (ha : 1 ≤ a) (hal : a < p) (hi : i+(p-1)*a ≤ p^2-1) :
    lhs p (p^2) 0 f a i = 0 := by
  have hz : (∑ j ∈ range (a+1), (-1 : ZMod p)^j * (a.choose j : ZMod p)) = 0 := by
    simpa only [neg_add_cancel, zero_pow (show a ≠ 0 by omega), one_pow, mul_one]
      using (add_pow (-1 : ZMod p) 1 a).symm
  calc
    _ = red p f i * ((i%p).choose a : ZMod p) *
        ∑ j ∈ range (a+1), (-1 : ZMod p)^j * (a.choose j : ZMod p) := by
      rw [lhs, Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range_succ_iff.mp hj
      rw [Nat.zero_add, mul_assoc, product hp a i j hal hj' hi]
      by_cases h : a ≤ i%p
      · rw [flat_seq hp hf i j (hj'.trans h)]
        ring
      · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero]
        ring
    _ = 0 := by rw [hz, mul_zero]

#print axioms low

end GrossCrossings.Directional.LensSquare55
