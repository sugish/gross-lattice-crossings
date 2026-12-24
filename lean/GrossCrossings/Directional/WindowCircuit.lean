import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The upper bound in the short-direction argument

Give weight 2/3 to each of two columns of B and to one extra vector x.
The total weight is the dimension. The trace of the resulting sum of
outer products is bounded by the dimension times the squared radius,
so its determinant is at most the squared radius to the dimension.
This part does not require the columns to form a lattice basis.
-/

namespace GrossCrossings.Directional.WindowCircuit

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A trace budget for a real positive semidefinite matrix bounds its determinant. -/
theorem det_le_of_trace {T : Matrix ι ι ℝ} {b : ℝ} (hT : T.PosSemidef)
    (htr : T.trace ≤ (Fintype.card ι : ℝ) * b ^ 2) :
    T.det ≤ (b ^ 2) ^ Fintype.card ι := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [hT.isHermitian.det_eq_prod_eigenvalues]
    simp
  | inr h =>
    have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hav := Real.geom_mean_le_arith_mean Finset.univ (fun _ : ι => (1 : ℝ))
      hT.1.eigenvalues (by simp) (by simpa using hc) (fun i _ => hT.eigenvalues_nonneg i)
    have hmean : T.det ^ (Fintype.card ι : ℝ)⁻¹ ≤ T.trace / (Fintype.card ι : ℝ) := by
      rw [hT.isHermitian.det_eq_prod_eigenvalues, hT.isHermitian.trace_eq_sum_eigenvalues]
      simpa using hav
    have hbound := hmean.trans ((div_le_iff₀ hc).mpr (by rwa [mul_comm]))
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hT.det_nonneg _) hbound (Fintype.card ι)
    rwa [Real.rpow_inv_natCast_pow hT.det_nonneg Fintype.card_pos.ne'] at hpow

private theorem weights (i j : ι) (hne : i ≠ j) :
    (∑ k : ι, if k = i ∨ k = j then (2 / 3 : ℝ) else 1) + 2 / 3 = Fintype.card ι := by
  have hsplit (k : ι) :
      (if k = i ∨ k = j then (2 / 3 : ℝ) else 1) =
        1 - (if k = i then (1 / 3 : ℝ) else 0) - (if k = j then (1 / 3 : ℝ) else 0) := by
    by_cases hki : k = i
    · subst k
      norm_num [hne]
    · by_cases hkj : k = j
      · subst k
        norm_num [hne.symm]
      · norm_num [hki, hkj]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  simp
  ring

/-- The two columns are discounted by 1/3 each and the new point has weight 2/3. -/
theorem weighted_det_le (B : Matrix ι ι ℝ) (x : ι → ℝ) (i j : ι) (hne : i ≠ j)
    {b : ℝ} (hB : ∀ l, (∑ k, (B k l) ^ 2) ≤ b ^ 2) (hx : (∑ k, x k ^ 2) ≤ b ^ 2) :
    (B * Matrix.diagonal (fun k => if k = i ∨ k = j then (2/3:ℝ) else 1) * Bᵀ +
      (2/3:ℝ) • Matrix.vecMulVec x x).det ≤ (b ^ 2) ^ Fintype.card ι := by
  let w : ι → ℝ := fun k => if k = i ∨ k = j then 2 / 3 else 1
  have hw (k : ι) : 0 ≤ w k := by unfold w; split <;> norm_num
  have hd : (Matrix.diagonal w).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hw
  have hp : (B * Matrix.diagonal w * Bᵀ).PosSemidef := by
    simpa using hd.mul_mul_conjTranspose_same B
  have hq : (Matrix.vecMulVec x x).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star x
  apply det_le_of_trace (hp.add (hq.smul (show (0:ℝ) ≤ 2 / 3 by norm_num)))
  rw [trace_add, trace_smul, trace_vecMulVec, trace_mul_cycle, smul_eq_mul]
  have hwSum : (∑ k, w k) + 2 / 3 = Fintype.card ι := weights i j hne
  have h1 : (Bᵀ * B * Matrix.diagonal w).trace ≤ (∑ k, w k) * b ^ 2 := by
    rw [trace, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [diag_apply, mul_diagonal, mul_apply, mul_comm]
    simpa only [transpose_apply, sq] using mul_le_mul_of_nonneg_left (hB l) (hw l)
  have h2 : x ⬝ᵥ x ≤ b ^ 2 := by simpa only [dotProduct, sq] using hx
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2 / 3 by norm_num))).trans ?_
  rw [← add_mul, hwSum]

end GrossCrossings.Directional.WindowCircuit
