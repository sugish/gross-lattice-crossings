import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Complex.Basic

/-!
# Simultaneous nonvanishing on integer sample points

Two nonzero coefficient vectors determine a nonzero product of degree
at most `2*n`. At least one of the `2*n+1` distinct points from `0` to
`2*n` avoids the roots of both factors.
-/

namespace GrossCrossings.Directional.LensSamples31

open Polynomial

noncomputable section

/-- Evaluate a coefficient vector at the specified integer sample point. -/
def sample (n : ℕ) (x : Fin (n + 1) → ℂ) (i : Fin (2 * n + 1)) : ℂ :=
  ∑ j, x j * (i.val : ℂ) ^ j.val

variable {n : ℕ}

private def poly (x : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ j, C (x j) * X ^ j.val

private theorem coeff_poly (x : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :
    (poly x).coeff j.val = x j := by
  rw [poly, finsetSum_coeff, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp only [coeff_C_mul_X_pow, if_true]
  · intro k _ hkj
    rw [coeff_C_mul_X_pow, if_neg (fun h => hkj (Fin.ext h.symm))]

private theorem poly_ne_zero {x : Fin (n + 1) → ℂ} (hx : x ≠ 0) : poly x ≠ 0 := by
  intro hz
  apply hx
  funext j
  rw [← coeff_poly x j, hz, coeff_zero]
  rfl

private theorem poly_degree (x : Fin (n + 1) → ℂ) : (poly x).natDegree ≤ n := by
  unfold poly
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.isLt)

private theorem poly_eval (x : Fin (n + 1) → ℂ) (i : Fin (2 * n + 1)) :
    (poly x).eval (i.val : ℂ) = sample n x i := by
  simp only [poly, sample, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

/-- A common evaluation point for two nonzero vectors. -/
theorem exists_sample {n : ℕ} {x y : Fin (n + 1) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ i : Fin (2 * n + 1), sample n x i ≠ 0 ∧ sample n y i ≠ 0 := by
  have hinj : Function.Injective (fun i : Fin (2 * n + 1) => (i.val : ℂ)) := by
    intro i j h
    exact Fin.ext (Nat.cast_injective (R := ℂ) h)
  by_contra h
  apply mul_ne_zero (poly_ne_zero hx) (poly_ne_zero hy)
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj ?_ ?_
  · intro i
    rw [eval_mul, poly_eval, poly_eval]
    by_cases hz : sample n x i = 0
    · rw [hz, zero_mul]
    · rw [show sample n y i = 0 from by_contra fun hyi => h ⟨i, hz, hyi⟩, mul_zero]
  · rw [Fintype.card_fin]
    have hle := natDegree_mul_le (p := poly x) (q := poly y)
    have hx' := poly_degree x
    have hy' := poly_degree y
    omega

end

#print axioms exists_sample

end GrossCrossings.Directional.LensSamples31
