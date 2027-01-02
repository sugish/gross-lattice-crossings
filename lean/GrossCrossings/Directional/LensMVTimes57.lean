import GrossCrossings.Directional.LensMVBase57
import GrossCrossings.Directional.LensPolyTimes56

/-! # The right-hand multiplication respects the coefficient window

In each nonzero contribution, the index from the first factor is at
most its exponent. The second index then lies in the original window.
-/

namespace GrossCrossings.Directional.LensMV57

open Polynomial LensPoly56

theorem same_times {p Q k : ℕ} {F G : Polynomial ℤ} (h : Same p Q k F G)
    (hk : Q ≤ k) (a : ℕ) :
    Agrees Q (k-1+(p-1)*a) (times p a F) (times p a G) := by
  intro n hn hd _
  unfold times
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ hij
  have he : i+j = n := Finset.mem_antidiagonal.mp hij
  simp only [coeff_X_add_one_pow, coeff_map]
  by_cases hi : i ≤ (p-1)*a
  · exact congrArg (fun x : ZMod p => (((p-1)*a).choose i : ZMod p) * x)
      (h j (by omega) (by omega) (by omega))
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi), Nat.cast_zero, zero_mul, zero_mul]

#print axioms same_times

end GrossCrossings.Directional.LensMV57
