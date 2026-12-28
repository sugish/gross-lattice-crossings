import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three large minors force a large weighted determinant

Give weight 2/3 to two specified columns of a square matrix and to an
additional vector. The weighted second moment has determinant at least
4/3 whenever the original basis and both single-column replacements
have volume at least one. The dimension is arbitrary.
-/

open Matrix

namespace GrossCrossings.Directional.WindowDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_factor (B : Matrix ι ι ℝ) (x c d y : ι → ℝ)
    (hc : B *ᵥ c = x) (hy : diagonal d *ᵥ y = (2/3 : ℝ) • c) :
    (B * diagonal d * Bᵀ + (2/3 : ℝ) • vecMulVec x x).det =
      B.det ^ 2 * (∏ k, d k) * (1 + c ⬝ᵥ y) := by
  have factor :
      B * diagonal d * (1 + vecMulVec y c) * Bᵀ =
        B * diagonal d * Bᵀ + (2/3 : ℝ) • vecMulVec x x := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, mul_vecMulVec,
      vecMulVec_mul, vecMul_transpose, ← mulVec_mulVec, hy, mulVec_smul, hc, smul_vecMulVec]
  rw [← factor, det_mul, det_mul, det_mul, det_diagonal, det_transpose,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  ring

private theorem sq_lower {z : ℝ} (hz : 1 ≤ |z|) : 1 ≤ z ^ 2 := by
  nlinarith [sq_abs z]

/-- With three nonvanishing lattice minors, the weighted determinant
has a lower bound independent of the remaining entries. -/
theorem det_lower (B : Matrix ι ι ℝ) (x : ι → ℝ) (i j : ι)
    (hij : i ≠ j) (hB : 1 ≤ |B.det|)
    (hi : 1 ≤ |(B.updateCol i x).det|) (hj : 1 ≤ |(B.updateCol j x).det|) :
    4/3 ≤ (B * diagonal (fun k => if k = i ∨ k = j then (2/3 : ℝ) else 1) * Bᵀ +
      (2/3 : ℝ) • vecMulVec x x).det := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr
    (abs_pos.mp (zero_lt_one.trans_le hB))
  let c := B⁻¹ *ᵥ x
  let d := fun k => if k = i ∨ k = j then (2/3 : ℝ) else 1
  let y := fun k => if k = i ∨ k = j then c k else (2/3 : ℝ) * c k
  have hc : B *ᵥ c = x := by
    unfold c
    rw [mulVec_mulVec, B.mul_nonsing_inv hunit, one_mulVec]
  have hy : diagonal d *ᵥ y = (2/3 : ℝ) • c := by
    funext k
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = i ∨ k = j <;> simp [d, y, hk]
  have hd : (∏ k, d k) = 4/9 := by
    have he : (∏ k ∈ ({i, j} : Finset ι), d k) = ∏ k, d k := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      exact if_neg hk
    rw [← he, Finset.prod_pair hij]
    norm_num [d]
  have hdot : c i ^ 2 + c j ^ 2 ≤ c ⬝ᵥ y := by
    have h : ∑ k ∈ ({i, j} : Finset ι), c k * y k ≤ ∑ k, c k * y k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro k _ _
      unfold y
      split <;> nlinarith [sq_nonneg (c k)]
    rw [Finset.sum_pair hij] at h
    simpa [dotProduct, y, sq] using h
  have hc2 (k : ι) (hk : 1 ≤ |(B.updateCol k x).det|) :
      1 ≤ B.det ^ 2 * c k ^ 2 := by
    have hh : B.det * c k = (B.updateCol k x).det := by
      have he := congrFun (B.det_smul_inv_mulVec_eq_cramer x hunit) k
      rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at he
      exact he
    rw [← mul_pow, hh]
    exact sq_lower hk
  rw [det_factor B x c d y hc hy, hd]
  linarith only [sq_lower hB, hc2 i hi, hc2 j hj,
    mul_le_mul_of_nonneg_left hdot (sq_nonneg B.det)]

end GrossCrossings.Directional.WindowDet
