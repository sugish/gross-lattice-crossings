import GrossCrossings.Directional.LensAdvance54
import GrossCrossings.Directional.LensStopFull53

/-! # Transporting the right side through the coefficient step

The equation at power zero is the identity, so the previous system
supplies all rows needed for a positive power, including its predecessor.
-/

namespace GrossCrossings.Directional.LensAdvance54

open Finset LensRelative52 LensContradiction47

theorem rhs_diff (p : ℕ) (f : ℕ → ℤ) (a i : ℕ) :
    rhs p (step f) a i = rhs p f a i - rhs p f a (i+1) := by
  unfold rhs
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [red, step, Int.cast_sub, mul_sub, sub_mul, show i+j+1 = i+1+j by omega]

theorem old {p Q k : ℕ} {f : ℕ → ℤ} (h : LensStop53.Cartan p Q k f)
    (a i : ℕ) (hi : i+(p-1)*a ≤ width Q k) :
    lhs p Q (Q-1-width Q k) f a i = (k.choose a : ZMod p) * rhs p f a i := by
  cases a with
  | zero => simp [lhs,rhs]
  | succ a => exact h _ _ (Nat.succ_pos a) hi

#print axioms rhs_diff
#print axioms old

end GrossCrossings.Directional.LensAdvance54
