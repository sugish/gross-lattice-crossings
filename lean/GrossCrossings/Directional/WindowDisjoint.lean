import GrossCrossings.Directional.WindowCircuit
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Two extra short vectors with disjoint coordinate supports

For a short square frame B, suppose that Bc and Bz are short and that
the supports of c and z are disjoint. Choose two entries of absolute
value at least one from each. Giving weight 2/3 to the four selected
columns and to both extra vectors gives two determinant factors.
Disjointness kills the mixed term even if other entries are present.
-/

open Matrix
namespace GrossCrossings.Directional.WindowDisjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem factors (B : Matrix ι ι ℝ) (c z d u v : ι → ℝ) (w : ℝ)
    (hu : diagonal d *ᵥ u = w • c) (hv : diagonal d *ᵥ v = w • z)
    (ho : c ⬝ᵥ v = 0) :
    (B * diagonal d * Bᵀ + w • vecMulVec (B *ᵥ c) (B *ᵥ c) +
      w • vecMulVec (B *ᵥ z) (B *ᵥ z)).det =
      B.det ^ 2 * (∏ k, d k) * (1 + c ⬝ᵥ u) * (1 + z ⬝ᵥ v) := by
  have hm : (1 + vecMulVec u c) * (1 + vecMulVec v z) =
      1 + vecMulVec u c + vecMulVec v z := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul,
      vecMulVec_mul_vecMulVec, ho, zero_smul, vecMulVec_zero, add_zero]
  have hs (p q : ι → ℝ) (hp : diagonal d *ᵥ p = w • q) :
      B * diagonal d * vecMulVec p q * Bᵀ = w • vecMulVec (B *ᵥ q) (B *ᵥ q) := by
    rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, ← mulVec_mulVec, hp,
      mulVec_smul, smul_vecMulVec]
  have hf : B * diagonal d * ((1 + vecMulVec u c) * (1 + vecMulVec v z)) * Bᵀ =
      B * diagonal d * Bᵀ + w • vecMulVec (B *ᵥ c) (B *ᵥ c) +
        w • vecMulVec (B *ᵥ z) (B *ᵥ z) := by
    rw [hm, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
      Matrix.add_mul, hs u c hu, hs v z hv]
  rw [← hf, det_mul, det_mul, det_mul, det_mul, det_diagonal, det_transpose,
    vecMulVec_eq Unit u c, vecMulVec_eq Unit v z, det_one_add_replicateCol_mul_replicateRow,
    det_one_add_replicateCol_mul_replicateRow]
  ring

private noncomputable def liftCoeff (U : Finset ι) (c : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ U then c i else (2/3) * c i

private theorem dot_lower (U S : Finset ι) (c : ι → ℝ) (hs : S.card = 2)
    (hsub : S ⊆ U) (hc : ∀ i ∈ S, 1 ≤ |c i|) :
    2 ≤ c ⬝ᵥ liftCoeff U c := by
  calc
    (2 : ℝ) = ∑ _i ∈ S, (1:ℝ) := by simp [hs]
    _ ≤ ∑ i ∈ S, c i * liftCoeff U c i := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [liftCoeff, if_pos (hsub hi)]
      nlinarith only [hc i hi, sq_abs (c i)]
    _ ≤ c ⬝ᵥ liftCoeff U c := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro i _ _
      unfold liftCoeff
      split <;> nlinarith only [sq_nonneg (c i)]

/-- Both extra vectors use the same square frame. The disjointness
condition is on its coordinates, not their ambient inner product. -/
theorem disjoint_pair (B : Matrix ι ι ℝ) (c z : ι → ℝ) (S T : Finset ι)
    {b : ℝ} (hB : ∀ l, (∑ k, (B k l) ^ 2) ≤ b ^ 2)
    (hx : (∑ k, (B *ᵥ c) k ^ 2) ≤ b ^ 2) (hy : (∑ k, (B *ᵥ z) k ^ 2) ≤ b ^ 2)
    (hdet : 1 ≤ |B.det|) (ho : ∀ i, c i * z i = 0)
    (hs : S.card = 2) (ht : T.card = 2)
    (hc : ∀ i ∈ S, 1 ≤ |c i|) (hz : ∀ i ∈ T, 1 ≤ |z i|) :
    (4/3 : ℝ)^2 ≤ (b ^ 2) ^ Fintype.card ι := by
  have hst : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun {i} hi hj => ?_
    exact mul_ne_zero (abs_pos.mp (zero_lt_one.trans_le (hc i hi)))
      (abs_pos.mp (zero_lt_one.trans_le (hz i hj))) (ho i)
  let U := S ∪ T
  have hu : U.card = 4 := by rw [Finset.card_union_of_disjoint hst, hs, ht]
  let w : ℝ := 2/3
  let d := fun i => if i ∈ U then w else 1
  have hw : 0 ≤ w := by unfold w; norm_num
  have hd (i : ι) : 0 ≤ d i := by unfold d; split <;> positivity
  have hl (a : ι → ℝ) : diagonal d *ᵥ liftCoeff U a = w • a := by
    funext k
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k ∈ U <;> simp [d, w, liftCoeff, hk]
  have horth : c ⬝ᵥ liftCoeff U z = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold liftCoeff
    split
    · exact ho i
    · rw [mul_left_comm, ho i, mul_zero]
  have hdprod : (∏ k, d k) = w ^ 4 := by
    unfold d
    rw [Fintype.prod_ite_mem U (fun _ => w), Finset.prod_const, hu]
  have hsum : (∑ k, d k) + w + w = Fintype.card ι := by
    have hsplit (k : ι) : d k = 1 - (if k ∈ U then 1 - w else 0) := by
      unfold d
      split <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Fintype.sum_ite_mem U (fun _ => 1 - w)]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hu, w]
    push_cast
    ring
  have hp : (B * diagonal d * Bᵀ).PosSemidef := by
    simpa using (posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same B
  have hq (a : ι → ℝ) : (vecMulVec a a).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star a
  refine le_trans ?_ (WindowCircuit.det_le_of_trace (b := b)
    ((hp.add ((hq (B *ᵥ c)).smul hw)).add ((hq (B *ᵥ z)).smul hw)) ?_)
  · rw [factors B c z d _ _ w (hl c) (hl z) horth, hdprod]
    have h₁ : 1 ≤ B.det ^ 2 := by nlinarith only [hdet, sq_abs B.det]
    have h₂ : 3 ≤ 1 + c ⬝ᵥ liftCoeff U c := by
      linarith only [dot_lower U S c hs Finset.subset_union_left hc]
    have h₃ : 3 ≤ 1 + z ⬝ᵥ liftCoeff U z := by
      linarith only [dot_lower U T z ht Finset.subset_union_right hz]
    calc
      (4/3 : ℝ)^2 = 1 * w ^ 4 * 3 * 3 := by unfold w; norm_num
      _ ≤ _ := by gcongr
  · rw [trace_add, trace_add, trace_smul, trace_smul, trace_vecMulVec, trace_vecMulVec,
      trace_mul_cycle, smul_eq_mul, smul_eq_mul]
    have h1 : (Bᵀ * B * diagonal d).trace ≤ (∑ k, d k) * b ^ 2 := by
      rw [trace, Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [diag_apply, mul_diagonal, mul_apply, mul_comm]
      simpa only [transpose_apply, sq] using mul_le_mul_of_nonneg_left (hB l) (hd l)
    have h2 : (B *ᵥ c) ⬝ᵥ (B *ᵥ c) ≤ b ^ 2 := by simpa only [dotProduct, sq] using hx
    have h3 : (B *ᵥ z) ⬝ᵥ (B *ᵥ z) ≤ b ^ 2 := by simpa only [dotProduct, sq] using hy
    refine (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hw))
      (mul_le_mul_of_nonneg_left h3 hw)).trans ?_
    rw [← add_mul, ← add_mul, hsum]

/-- For integer coordinates it suffices to count nonzero entries. -/
theorem integral_pair (B : Matrix ι ι ℝ) (c z : ι → ℤ)
    {b : ℝ} (hB : ∀ l, (∑ k, (B k l) ^ 2) ≤ b ^ 2)
    (hx : (∑ k, (B *ᵥ fun i => (c i : ℝ)) k ^ 2) ≤ b ^ 2)
    (hy : (∑ k, (B *ᵥ fun i => (z i : ℝ)) k ^ 2) ≤ b ^ 2)
    (hdet : 1 ≤ |B.det|) (ho : ∀ i, c i * z i = 0)
    (hc : 2 ≤ (Finset.univ.filter fun i => c i ≠ 0).card)
    (hz : 2 ≤ (Finset.univ.filter fun i => z i ≠ 0).card) :
    (4/3 : ℝ)^2 ≤ (b ^ 2) ^ Fintype.card ι := by
  obtain ⟨S,hsc,hs⟩ := Finset.exists_subset_card_eq hc
  obtain ⟨T,htz,ht⟩ := Finset.exists_subset_card_eq hz
  refine disjoint_pair B (fun i => (c i : ℝ)) (fun i => (z i : ℝ)) S T
    hB hx hy hdet ?_ hs ht ?_ ?_
  · intro i
    exact_mod_cast ho i
  · intro i hi
    exact_mod_cast Int.one_le_abs (Finset.mem_filter.mp (hsc hi)).2
  · intro i hi
    exact_mod_cast Int.one_le_abs (Finset.mem_filter.mp (htz hi)).2

/-- Even at the upper endpoint of the second window, two extra short
vectors must share a nonzero coordinate. -/
theorem common_index (B : Matrix ι ι ℝ) (c z : ι → ℤ)
    {b : ℝ} (hB : ∀ l, (∑ k, (B k l) ^ 2) ≤ b ^ 2)
    (hx : (∑ k, (B *ᵥ fun i => (c i : ℝ)) k ^ 2) ≤ b ^ 2)
    (hy : (∑ k, (B *ᵥ fun i => (z i : ℝ)) k ^ 2) ≤ b ^ 2)
    (hdet : 1 ≤ |B.det|)
    (hc : 2 ≤ (Finset.univ.filter fun i => c i ≠ 0).card)
    (hz : 2 ≤ (Finset.univ.filter fun i => z i ≠ 0).card)
    (hend : (b ^ 2) ^ Fintype.card ι ≤ 27/16) :
    ∃ i, c i ≠ 0 ∧ z i ≠ 0 := by
  by_contra! h
  have ho (i : ι) : c i * z i = 0 := by
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
    · rw [h i hci, mul_zero]
  have hh := (integral_pair B c z hB hx hy hdet ho hc hz).trans hend
  norm_num at hh

end GrossCrossings.Directional.WindowDisjoint
