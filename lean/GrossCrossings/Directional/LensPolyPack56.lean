import GrossCrossings.Directional.LensPolyBase56

/-! # Converting signed coefficient rows into polynomials and back

Only the first Q coefficients enter the relation, in reverse order.
The input polynomial can have arbitrary terms of degree at least Q.
-/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset

theorem rel_pack (Q : ℕ) (f : ℕ → ℤ) : Rel Q (pack Q f) f := by
  intro i hi
  rw [pack, finsetSum_coeff, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · exact coeff_monomial_same _ _
  · intro j hj hji
    have hj' := mem_range.mp hj
    exact coeff_monomial_of_ne _ (by omega)

theorem rel_unpack (Q : ℕ) (F : Polynomial ℤ) : Rel Q F (unpack Q F) := by
  intro i _
  rw [unpack, ← mul_assoc, ← mul_pow]
  simp

#print axioms rel_pack
#print axioms rel_unpack

end GrossCrossings.Directional.LensPoly56
