import GrossCrossings.Directional.WindowCircuit
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinant bound for any number of single-column replacements

Let a short square frame and all replacements in a specified set of
k columns by the same short vector have determinant of absolute value
at least one. Assigning weight k/(k+1) to the k columns and the extra
vector gives the lower bound (k+1)(k/(k+1))^k for the radius to twice
the dimension. Three replacements give 27/16, the second threshold.
-/

open Matrix
namespace GrossCrossings.Directional.WindowFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_factor (B : Matrix ι ι ℝ) (x c d y : ι → ℝ) (w : ℝ)
    (hc : B *ᵥ c = x) (hy : diagonal d *ᵥ y = w • c) :
    (B * diagonal d * Bᵀ + w • vecMulVec x x).det =
      B.det ^ 2 * (∏ k, d k) * (1 + c ⬝ᵥ y) := by
  have factor :
      B * diagonal d * (1 + vecMulVec y c) * Bᵀ =
        B * diagonal d * Bᵀ + w • vecMulVec x x := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, mul_vecMulVec,
      vecMulVec_mul, vecMul_transpose, ← mulVec_mulVec, hy, mulVec_smul, hc, smul_vecMulVec]
  rw [← factor, det_mul, det_mul, det_mul, det_diagonal, det_transpose,
    vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
  ring

private theorem weighted_lower (B : Matrix ι ι ℝ) (x : ι → ℝ) (S : Finset ι)
    (hB : 1 ≤ |B.det|) (hc' : ∀ k ∈ S, 1 ≤ |(B.updateCol k x).det|)
    (w : ℝ) (hw : 0 ≤ w) :
    ((S.card : ℝ) + 1) * w ^ S.card ≤
      (B * diagonal (fun k => if k ∈ S then w else 1) * Bᵀ + w • vecMulVec x x).det := by
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (zero_lt_one.trans_le hB))
  let c := B⁻¹ *ᵥ x
  let d := fun k => if k ∈ S then w else 1
  let y := fun k => if k ∈ S then c k else w * c k
  have hc : B *ᵥ c = x := by
    unfold c
    rw [mulVec_mulVec, B.mul_nonsing_inv hunit, one_mulVec]
  have hy : diagonal d *ᵥ y = w • c := by
    funext k
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k ∈ S <;> simp [d, y, hk]
  have hd : (∏ k, d k) = w ^ S.card := by
    unfold d
    rw [Fintype.prod_ite_mem S (fun _ => w), Finset.prod_const]
  have hcard : (S.card : ℝ) ≤ B.det ^ 2 * (c ⬝ᵥ y) := by
    calc
      (S.card : ℝ) = ∑ _k ∈ S, (1:ℝ) := by simp
      _ ≤ ∑ k ∈ S, B.det ^ 2 * (c k * y k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hh : B.det * c k = (B.updateCol k x).det := by
          have he := congrFun (B.det_smul_inv_mulVec_eq_cramer x hunit) k
          rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at he
          exact he
        rw [show y k = c k from if_pos hk, ← sq, ← mul_pow, hh]
        nlinarith only [hc' k hk, sq_abs (B.updateCol k x).det]
      _ ≤ ∑ k, B.det ^ 2 * (c k * y k) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro k _ hk
        rw [show y k = w * c k from if_neg hk, mul_left_comm (c k), ← sq]
        exact mul_nonneg (sq_nonneg _) (mul_nonneg hw (sq_nonneg _))
      _ = B.det ^ 2 * (c ⬝ᵥ y) := by rw [← Finset.mul_sum, dotProduct]
  rw [det_factor B x c d y w hc hy, hd]
  have h0 : 1 ≤ B.det ^ 2 := by nlinarith only [hB, sq_abs B.det]
  calc
    _ ≤ (B.det ^ 2 * (c ⬝ᵥ y) + B.det ^ 2) * w ^ S.card :=
      mul_le_mul_of_nonneg_right (add_le_add hcard h0) (pow_nonneg hw _)
    _ = _ := by ring

private theorem weighted_upper (B : Matrix ι ι ℝ) (x : ι → ℝ) (S : Finset ι)
    {b : ℝ} (hB : ∀ l, (∑ k, (B k l) ^ 2) ≤ b ^ 2) (hx : (∑ k, x k ^ 2) ≤ b ^ 2)
    (w : ℝ) (hw : 0 ≤ w) (hw' : ((S.card : ℝ) + 1) * w = S.card) :
    (B * diagonal (fun k => if k ∈ S then w else 1) * Bᵀ +
      w • vecMulVec x x).det ≤ (b ^ 2) ^ Fintype.card ι := by
  let d := fun k => if k ∈ S then w else 1
  have hd (k : ι) : 0 ≤ d k := by
    unfold d
    split
    · exact hw
    · exact zero_le_one
  have hsum : (∑ k, d k) + w = Fintype.card ι := by
    have hsplit (k : ι) : d k = 1 - (if k ∈ S then 1 - w else 0) := by
      unfold d
      split <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Fintype.sum_ite_mem S (fun _ => 1 - w)]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith only [hw']
  have hp : (B * diagonal d * Bᵀ).PosSemidef := by
    simpa using (posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same B
  have hq : (vecMulVec x x).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star x
  apply WindowCircuit.det_le_of_trace (hp.add (hq.smul hw))
  rw [trace_add, trace_smul, trace_vecMulVec, trace_mul_cycle, smul_eq_mul]
  have h1 : (Bᵀ * B * diagonal d).trace ≤ (∑ k, d k) * b ^ 2 := by
    rw [trace, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [diag_apply, mul_diagonal, mul_apply, mul_comm]
    simpa only [transpose_apply, sq] using mul_le_mul_of_nonneg_left (hB l) (hd l)
  have h2 : x ⬝ᵥ x ≤ b ^ 2 := by simpa only [dotProduct, sq] using hx
  refine (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hw)).trans ?_
  rw [← add_mul, hsum]

/-- The selected replacements use a common vector x. All dimensions and
all subsets of the columns, including the empty subset, are allowed. -/
theorem replacements (B : Matrix ι ι ℝ) (x : ι → ℝ) (S : Finset ι)
    {b : ℝ} (hB : ∀ l, (∑ k, (B k l) ^ 2) ≤ b ^ 2) (hx : (∑ k, x k ^ 2) ≤ b ^ 2)
    (hdet : 1 ≤ |B.det|) (hrep : ∀ l ∈ S, 1 ≤ |(B.updateCol l x).det|) :
    ((S.card : ℝ) + 1) * ((S.card : ℝ) / (S.card + 1)) ^ S.card ≤
      (b ^ 2) ^ Fintype.card ι := by
  let w := (S.card : ℝ) / (S.card + 1)
  have hw : 0 ≤ w := by unfold w; positivity
  have hw' : ((S.card : ℝ) + 1) * w = S.card := by
    unfold w
    rw [mul_div_cancel₀ _ (by positivity)]
  exact (weighted_lower B x S hdet hrep w hw).trans (weighted_upper B x S hB hx w hw hw')

/-- The second threshold for a short vector supported on three or more columns. -/
theorem three_replacements (B : Matrix ι ι ℝ) (x : ι → ℝ) (i j l : ι)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {b : ℝ} (hB : ∀ a, (∑ k, (B k a) ^ 2) ≤ b ^ 2) (hx : (∑ k, x k ^ 2) ≤ b ^ 2)
    (hdet : 1 ≤ |B.det|) (hi : 1 ≤ |(B.updateCol i x).det|)
    (hj : 1 ≤ |(B.updateCol j x).det|) (hl : 1 ≤ |(B.updateCol l x).det|) :
    27 / 16 ≤ (b ^ 2) ^ Fintype.card ι := by
  let S : Finset ι := {i,j,l}
  have hc : S.card = 3 := Finset.card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩
  have hr : ∀ a ∈ S, 1 ≤ |(B.updateCol a x).det| := by
    intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hl
  have h := replacements B x S hB hx hdet hr
  norm_num [hc] at h
  exact h

end GrossCrossings.Directional.WindowFour
