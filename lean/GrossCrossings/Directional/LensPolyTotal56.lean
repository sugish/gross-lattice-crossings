import GrossCrossings.Directional.LensPolySub56
import GrossCrossings.Directional.LensPolyMon56
import GrossCrossings.Directional.LensPolySum56

/-!
# Reading one power from the total Cartan substitution

At each input monomial the first factor chooses j copies of the higher
power of x and the second factor supplies the remaining a−j choices.
The equality holds in the entire inner polynomial ring.
-/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset

theorem total_coeff (p Q k a : ℕ) (F : Polynomial ℤ) (hp : 1 ≤ p) :
    (total p Q k F).coeff a = power p Q k a F := by
  rw [total, finsetSum_coeff, power]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [convolution]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mon_coeff p n j _ hp, ← C_eq_natCast]
  ext t
  rw [coeff_mul_C, coeff_monomial, coeff_monomial]
  split
  · rfl
  · exact zero_mul _

#print axioms total_coeff

end GrossCrossings.Directional.LensPoly56
