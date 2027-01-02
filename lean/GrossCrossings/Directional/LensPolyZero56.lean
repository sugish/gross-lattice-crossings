import GrossCrossings.Directional.LensPolyTotal56
import GrossCrossings.Directional.LensPolySub56

/-! # The constant operation preserves each surviving coefficient

At index zero, the total substitution keeps the input coefficients
in degrees below Q. The comparison polynomial retains the whole input,
so the two agree on every tested degree.
-/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial

theorem degree_zero (p Q k : ℕ) (F : Polynomial ℤ) (hp : 1 ≤ p) :
    Agrees Q (k-1+(p-1)*0) ((total p Q k F).coeff 0) ((target p k F).coeff 0) := by
  rw [total_coeff p Q k 0 F hp,target_coeff]
  intro n hn _ _
  rw [power,finsetSum_coeff,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · simp [times,coeff_map]
  · intro m _ h
    simp [coeff_monomial,h]

#print axioms degree_zero

end GrossCrossings.Directional.LensPoly56
