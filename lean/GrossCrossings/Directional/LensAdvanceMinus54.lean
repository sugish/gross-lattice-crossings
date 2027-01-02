import GrossCrossings.Directional.LensAdvance54

/-! # The negative term in the left-hand coefficient step

The first slot has no predecessor. In every remaining slot Pascal's
identity on the x exponent contributes two rows. Moving one unit to
the preceding slot shifts the evaluation point by p.
-/

namespace GrossCrossings.Directional.LensAdvance54

open Finset LensRelative52 LensContradiction47

theorem minus_step {p Q : ℕ} (hp : p.Prime) (b : ℕ) (f : ℕ → ℤ) (a i : ℕ)
    (hi : i+(p-1)*(a+1)+1 ≤ Q-1) :
    minus p Q b f (a+1) i = lhs p Q b f (a+1) (i+1) + lhs p Q b f a (i+p) := by
  unfold minus lhs
  conv_lhs => rw [sum_range_succ']
  conv_rhs =>
    lhs
    rw [sum_range_succ']
  rw [add_right_comm _ _ (∑ j ∈ range (a+1), _), ← sum_add_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j hj
    have hp' := hp.pos
    have hm := Nat.mul_le_mul_left (p-1) (show j+1 ≤ a+1 from mem_range.mp hj)
    have hx : Q-1-(i+(p-1)*(j+1)) = Q-1-(i+(p-1)*(j+1)+1)+1 := by omega
    have h₁ : i+1+(p-1)*(j+1) = i+(p-1)*(j+1)+1 := by omega
    have h₂ : i+p+(p-1)*j = i+(p-1)*(j+1)+1 := by rw [Nat.mul_succ]; omega
    have h₃ : b+(i+1)+(p-1)*(j+1) = b+1+i+(p-1)*(j+1) := by omega
    have h₄ : b+(i+p)+(p-1)*j = b+1+i+(p-1)*(j+1) := by rw [Nat.mul_succ]; omega
    rw [h₁,h₂,h₃,h₄,hx,Nat.choose, Nat.cast_add,Nat.add_sub_add_right]
    ring
  · simp [Nat.add_assoc, Nat.add_comm i 1]

#print axioms minus_step

end GrossCrossings.Directional.LensAdvance54
