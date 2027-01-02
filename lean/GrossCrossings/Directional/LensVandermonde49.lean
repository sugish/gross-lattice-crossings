import GrossCrossings.Directional.LensDirect46Pair
import GrossCrossings.Directional.LensDirect46Bridge
import GrossCrossings.Directional.LensDual46Reverse
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Support

/-! # Vandermonde transport of the direct binomial vector

Translation X ↦ X+1 on test polynomials gives the transpose Pascal
transformation on vectors in reverse coefficient order. The direct
binomial vector pairs by extracting a coefficient of a product, so the
transport to the negative-binomial vector follows from one power law.
-/

noncomputable section
namespace GrossCrossings.Directional.LensDirect46

open Polynomial LensDual46 Finset

variable {d Q : ℕ}

def T (f : Vec d) : Vec d := fun i => pairing f ((X+1)^(d-i.val))

/-- Upper triangular Pascal matrix, with rows and columns indexed from zero. -/
theorem T_apply (f : Vec d) (i : Fin (d+1)) :
    T f i = ∑ j : Fin (d+1), f j * ((d-i.val).choose (d-j.val) : ℤ) := by
  rw [T, pairing_apply]
  simp only [coeff_X_add_one_pow]

/-- Translation is adjoint to the Pascal transformation up to degree d. -/
theorem pairing_T (f : Vec d) (P : ℤ[X]) (hP : P.natDegree ≤ d) :
    pairing (T f) P = pairing f (P.comp (X+1)) := by
  rw [P.as_sum_range_C_mul_X_pow, map_sum, Polynomial.sum_comp, map_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_range_succ_iff.mp hj).trans hP
  rw [mul_comp, pow_comp, X_comp, C_comp, ← smul_eq_C_mul, ← smul_eq_C_mul,
    map_smul, map_smul, pairing_X _ hj', T]
  simp only [show d-(d-j) = j by omega]

/-- Vandermonde convolution with an arbitrary polynomial of degree at most d. -/
theorem pairing_F (N : ℕ) (hd : d < Q) (hN : Q-1 ≤ N) (P : ℤ[X]) (hP : P.natDegree ≤ d) :
    pairing (F d Q N) P = (((X+1)^N * P).coeff (N+d+1-Q)) := by
  rw [P.as_sum_range_C_mul_X_pow, map_sum, Finset.mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_range_succ_iff.mp hj).trans hP
  rw [mul_left_comm, coeff_C_mul, ← smul_eq_C_mul, map_smul, pairing_X _ hj', coeff_mul_X_pow',
    if_pos (by omega), coeff_X_add_one_pow]
  change P.coeff j * (N.choose (Q-1-(d-j)) : ℤ) = _
  rw [Nat.choose_symm_of_eq_add (show N = Q-1-(d-j)+(N+d+1-Q-j) by omega)]

/-- The reversed negative-binomial vector is the translate of the direct
vector, for every positive Q and every d strictly below Q. -/
theorem T_F (hd : d < Q) :
    T (F d Q (2*Q-2-d)) = revVec d Q := by
  ext i
  have hP : (((X+1)^(d-i.val) : ℤ[X])).natDegree ≤ d := by
    refine natDegree_pow_le.trans ?_
    have h : (X+1 : ℤ[X]).natDegree ≤ 1 := by
      exact natDegree_add_le _ _ |>.trans (by simp)
    exact (Nat.mul_le_mul_left _ h).trans (by simp)
  rw [T, pairing_F _ hd (by omega) _ hP, ← pow_add, coeff_X_add_one_pow, revVec, LensData46.B]
  rw [show 2*Q-2-d+d+1-Q = Q-1 by omega, show 2*Q-2-d+(d-i.val) = 2*Q-(i.val+1)-1 by omega]
  rw [Nat.choose_symm_of_eq_add (show 2*Q-(i.val+1)-1 = Q-1+(Q-(i.val+1)) by omega)]

#print axioms pairing_T
#print axioms pairing_F
#print axioms T_F

end GrossCrossings.Directional.LensDirect46
