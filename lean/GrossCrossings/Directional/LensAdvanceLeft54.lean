import GrossCrossings.Directional.LensAdvancePlus54
import GrossCrossings.Directional.LensAdvanceMinus54

/-!
# The left side of the Cartan rule after multiplication by x+y

The signed coefficient change f(i) − f(i+1) gives a difference of two
Pascal expansions. The lower-power terms are separated by p positions
because the negative term shifts the input by one more position than p−1.
-/

namespace GrossCrossings.Directional.LensAdvance54

open LensContradiction47

/-- Split the coefficient difference before shifting the binomial factors. -/
theorem lhs_split (p Q b : ℕ) (f : ℕ → ℤ) (a i : ℕ) :
    lhs p Q (b+1) (step f) a i =
      plus p Q b f a i - minus p Q b f a i := by
  simp only [lhs, plus, minus, step, red, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

/-- Coefficient form of the Cartan identity for the positive reduced powers.
The bound keeps the subtraction in the first binomial index in range. -/
theorem lhs_step {p Q : ℕ} (hp : p.Prime) (b : ℕ) (f : ℕ → ℤ) (a i : ℕ)
    (hi : i+(p-1)*(a+1)+1 ≤ Q-1) :
    lhs p Q (b+1) (step f) (a+1) i =
      (lhs p Q b f (a+1) i - lhs p Q b f (a+1) (i+1)) +
      (lhs p Q b f a i - lhs p Q b f a (i+p)) := by
  rw [lhs_split, plus_step p Q b f a i, minus_step hp b f a i hi, sub_add_sub_comm]

#print axioms lhs_split
#print axioms lhs_step

end GrossCrossings.Directional.LensAdvance54
