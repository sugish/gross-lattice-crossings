import GrossCrossings.Directional.LensAdvance54

/-! # Pascal's identity for the positive term of the coefficient step -/

namespace GrossCrossings.Directional.LensAdvance54

open Finset

/-- Multiplying by y adds the preceding reduced-power row. The last
summand contributes only to the current row, since its lower index is zero. -/
theorem plus_step (p Q b : ℕ) (f : ℕ → ℤ) (a i : ℕ) :
    plus p Q b f (a+1) i = lhs p Q b f (a+1) i + lhs p Q b f a i := by
  unfold plus lhs
  rw [sum_range_succ _ (a+1), sum_range_succ _ (a+1)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  conv_rhs => rw [add_right_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range_succ_iff.mp hj
  rw [show a+1-j = a-j+1 by omega,
    show b+1+i+(p-1)*j = b+i+(p-1)*j+1 by omega,
    Nat.choose_succ_succ', Nat.cast_add, mul_add, add_comm]

#print axioms plus_step

end GrossCrossings.Directional.LensAdvance54
