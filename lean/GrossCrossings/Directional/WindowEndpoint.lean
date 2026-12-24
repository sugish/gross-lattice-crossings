import GrossCrossings.Directional.WindowFour

/-!
# Equality in the short-line determinant bound

At an endpoint every column, including the extra vector, reaches the
radius. All weights are positive, so equality in the trace budget alone
suffices. This applies to both the two- and three-replacement thresholds.
-/

open Matrix
namespace GrossCrossings.Directional.WindowEndpoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- The determinant part of WindowFour is private. We repeat it here to
apply the lower bound before the trace estimate has been made. -/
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

private theorem trace_lower [Nonempty ι] {T : Matrix ι ι ℝ} {b : ℝ}
    (hp : T.PosSemidef) (hd : (b ^ 2) ^ Fintype.card ι ≤ T.det) :
    (Fintype.card ι : ℝ) * b ^ 2 ≤ T.trace := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := div_nonneg hp.trace_nonneg hc.le
  have hu := WindowCircuit.det_le_of_trace
    (b := Real.sqrt (T.trace / (Fintype.card ι : ℝ))) hp
    (by rw [Real.sq_sqrt ht, mul_div_cancel₀ _ hc.ne'])
  rw [Real.sq_sqrt ht] at hu
  by_contra! hf
  have hl : T.trace / (Fintype.card ι : ℝ) < b^2 :=
    (div_lt_iff₀ hc).mpr (by rwa [mul_comm])
  exact (pow_lt_pow_left₀ hl ht Fintype.card_pos.ne').not_ge (hd.trans hu)

/-- Equality for any nonempty set of replacements. Each label in the
set refers to a different column replaced by the same vector. -/
theorem all_lengths (B : Matrix ι ι ℝ) (x : ι → ℝ) (S : Finset ι)
    (hs : S.Nonempty)
    {b : ℝ} (hB : ∀ l, (∑ k, (B k l) ^ 2) ≤ b ^ 2) (hx : (∑ k, x k ^ 2) ≤ b ^ 2)
    (hdet : 1 ≤ |B.det|) (hrep : ∀ l ∈ S, 1 ≤ |(B.updateCol l x).det|)
    (hend : (b ^ 2) ^ Fintype.card ι =
      ((S.card : ℝ) + 1) * ((S.card : ℝ) / (S.card + 1)) ^ S.card) :
    (∀ l, (∑ k, (B k l) ^ 2) = b ^ 2) ∧ (∑ k, x k ^ 2) = b ^ 2 := by
  have : Nonempty ι := ⟨hs.choose⟩
  let w := (S.card : ℝ) / (S.card + 1)
  have hw : 0 < w := by
    have hc := Finset.card_pos.mpr hs
    unfold w
    positivity
  have hw' : ((S.card : ℝ) + 1) * w = S.card := by
    unfold w
    rw [mul_div_cancel₀ _ (by positivity)]
  let d := fun k => if k ∈ S then w else 1
  have hd (k : ι) : 0 < d k := by unfold d; split <;> positivity
  have hsum : (∑ k, d k) + w = Fintype.card ι := by
    have hsplit (k : ι) : d k = 1 - (if k ∈ S then 1 - w else 0) := by
      unfold d
      split <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Fintype.sum_ite_mem S (fun _ => 1 - w)]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    linarith only [hw']
  have hp : (B * diagonal d * Bᵀ).PosSemidef := by
    simpa using (posSemidef_diagonal_iff.mpr (fun k => (hd k).le)).mul_mul_conjTranspose_same B
  have hq : (vecMulVec x x).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star x
  have ht := trace_lower (hp.add (hq.smul hw.le))
    (hend.le.trans (weighted_lower B x S hdet hrep w hw.le))
  rw [trace_add, trace_smul, trace_vecMulVec, trace_mul_cycle, smul_eq_mul,
    ← hsum, add_mul, Finset.sum_mul, trace] at ht
  have hcol (l : ι) :
      (Bᵀ * B * diagonal d).diag l = d l * (∑ k, (B k l) ^ 2) := by
    rw [diag_apply, mul_diagonal, mul_apply, mul_comm]
    simp only [transpose_apply, sq]
  have hle (l : ι) (_ : l ∈ Finset.univ) :
      (Bᵀ * B * diagonal d).diag l ≤ d l * b ^ 2 := by
    rw [hcol]
    exact mul_le_mul_of_nonneg_left (hB l) (hd l).le
  have hx' : x ⬝ᵥ x ≤ b ^ 2 := by simpa only [dotProduct, sq] using hx
  constructor
  · intro l
    apply (hB l).eq_of_not_lt
    intro hlt
    have hh : (Bᵀ * B * diagonal d).diag l < d l * b ^ 2 := by
      rw [hcol]
      exact mul_lt_mul_of_pos_left hlt (hd l)
    exact (add_lt_add_of_lt_of_le (Finset.sum_lt_sum hle ⟨l,Finset.mem_univ l,hh⟩)
      (mul_le_mul_of_nonneg_left hx' hw.le)).not_ge ht
  · apply hx.eq_of_not_lt
    intro hlt
    have hh : x ⬝ᵥ x < b ^ 2 := by simpa only [dotProduct, sq] using hlt
    exact (add_lt_add_of_le_of_lt (Finset.sum_le_sum hle)
      (mul_lt_mul_of_pos_left hh hw)).not_ge ht

/-- Specialization to the two window endpoints, in squared lengths. -/
theorem both_endpoints (B : Matrix ι ι ℝ) (x : ι → ℝ) (S : Finset ι)
    {b : ℝ} (hB : ∀ l, (∑ k, (B k l) ^ 2) ≤ b ^ 2) (hx : (∑ k, x k ^ 2) ≤ b ^ 2)
    (hdet : 1 ≤ |B.det|) (hrep : ∀ l ∈ S, 1 ≤ |(B.updateCol l x).det|)
    (hend : (S.card = 2 ∧ (b ^ 2) ^ Fintype.card ι = 4 / 3) ∨
      (S.card = 3 ∧ (b ^ 2) ^ Fintype.card ι = 27 / 16)) :
    (∀ l, (∑ k, (B k l) ^ 2) = b ^ 2) ∧ (∑ k, x k ^ 2) = b ^ 2 := by
  refine all_lengths B x S (Finset.card_pos.mp ?_) hB hx hdet hrep ?_
  · rcases hend with ⟨hk,-⟩ | ⟨hk,-⟩ <;> norm_num [hk]
  · rcases hend with ⟨hk,h⟩ | ⟨hk,h⟩ <;> norm_num [hk,h]

end GrossCrossings.Directional.WindowEndpoint
