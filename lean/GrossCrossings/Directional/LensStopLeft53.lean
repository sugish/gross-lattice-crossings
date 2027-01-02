import GrossCrossings.Directional.LensStopTerm53
import GrossCrossings.Directional.LensStopShift53
import GrossCrossings.Directional.LensStopRight53

/-! # Left reduced-power sum above the stopping point

The selected-index convolution gives the same binomial coefficient as
on the right, with one additional scalar. The range inequality forces
the initial row to lie strictly below P.
-/

namespace GrossCrossings.Directional.LensStop53

open Finset

variable {p A B Q P s a i : ℕ}

theorem left_binomial (hp : p.Prime) (hP : P = p^B) (hQ : Q = p*P)
    (hs : P ≤ s+(p-1)) (ha : 1 ≤ a) (hi : i+(p-1)*a ≤ 2*P-2-s) :
    left p Q P s a i =
      (s.choose a : ZMod p) * ((s+(p-1)*a).choose (P-1-i) : ZMod p) := by
  have hp' := hp.one_lt
  have hw : p-1 ≤ (p-1)*a := Nat.le_mul_of_pos_right _ ha
  have hiP : i < P := by omega
  have has := (left_bounds hp hP hs ha hi).2
  have hpa := Nat.le_mul_of_pos_left a hp.pos
  have he : s+(p-1)*a = s-a+p*a := by rw [Nat.sub_mul, one_mul]; omega
  rw [left, he, ← pow_select (s := s-a) hp a (P-1-i), Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  exact left_term hp hP hQ hs ha hi hiP (Nat.le_of_lt_succ (mem_range.mp hj))

theorem left_eq_mul_right (hp : p.Prime) (hP : P = p^B) (hQ : Q = p*P)
    (hs : P ≤ s+(p-1)) (ha : 1 ≤ a) (hi : i+(p-1)*a ≤ 2*P-2-s) :
    left p Q P s a i = (s.choose a : ZMod p) * right p P s a i := by
  have hp' := hp.one_lt
  have hw : p-1 ≤ (p-1)*a := Nat.le_mul_of_pos_right _ ha
  rw [left_binomial hp hP hQ hs ha hi, right_row, row, if_pos (by omega : i < P)]

theorem left_zero (hp : p.Prime) (h3 : 3 ≤ p) (hA : 3 ≤ A)
    (hs : p^(A-1) ≤ s+(p-1)) (ha : 1 ≤ a)
    (hi : i+(p-1)*a ≤ 2*p^(A-1)-2-s) :
    left p (p^A) (p^(A-1)) s a i = 0 := by
  have hQ : p^A = p*p^(A-1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ A)]
  rw [left_eq_mul_right hp (B := A-1) rfl hQ hs ha hi, right_zero hp h3 hs ha hi, mul_zero]

#print axioms left_binomial
#print axioms left_eq_mul_right
#print axioms left_zero

end GrossCrossings.Directional.LensStop53
