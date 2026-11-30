import GrossCrossings.OrderSubring

/-! Positive Gross norms are at least three for every embedded trace basis. -/

namespace GrossCrossings.OrderSubring.TraceBasis

open Matrix GrossModel

private theorem trace_integral {p : ℕ} {S : Subring H} (O : TraceBasis p S)
    {a : H} (ha : a ∈ S) : ∃ t : ℤ, (t : ℝ) = 2 * a.re := by
  obtain ⟨v, hv⟩ := (inSpan_basisMatrix_iff O.basis a).2 ha
  have hb (i : Four) : (O.T i 0 : ℝ) = 2 * (O.basis i : H).re := by
    have h := congrArg (fun M : Matrix Four Four ℝ => M i 0) O.trace_eq
    change (O.T i 0 : ℝ) = traceGram (columns (fun j => (O.basis j : H))) i 0 at h
    simpa only [traceGram_columns, O.first_eq_one, star_one, mul_one] using h
  refine ⟨∑ i, O.T i 0 * v i, ?_⟩
  have h := congrFun hv 0
  change (∑ i, (O.basis i : H).re * (v i : ℝ)) = a.re at h
  push_cast
  simp_rw [hb, mul_assoc, ← Finset.mul_sum]
  rw [h]

private theorem scalar_integral {p : ℕ} {S : Subring H} (O : TraceBasis p S)
    (hp : 0 < p) {r : ℝ} (hr : (r : H) ∈ S) : ∃ z : ℤ, (z : ℝ) = r := by
  let B := basisMatrix O.basis
  have hdet : B.det ≠ 0 := by
    have h := OrderGram.discr_real p B O.T O.trace_eq O.discriminant
    rw [traceGram_det] at h
    intro hz
    rw [hz] at h
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    nlinarith [sq_pos_of_pos hp']
  obtain ⟨v, hv⟩ := (inSpan_basisMatrix_iff O.basis (r : H)).2 hr
  have hscalar : B *ᵥ ![r, 0, 0, 0] = coords (r : H) := by
    ext i
    fin_cases i <;>
      simp [B, basisMatrix, columns, coords, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, O.first_eq_one, Quaternion.re_one, Quaternion.imI_one,
        Quaternion.imJ_one, Quaternion.imK_one]
  have heq := Matrix.mulVec_injective_of_det_ne_zero hdet (hv.trans hscalar.symm)
  exact ⟨v 0, congrFun heq 0⟩

/-- An integral squared Gross norm is of the form `4m` or `4m-1`.
Both the norm and the trace of a lift are integral by the trace basis. -/
theorem gross_norm_residues {p n : ℕ} {S : Subring H} (O : TraceBasis p S)
    (hp : 0 < p) {a : H} (ha : a ∈ S) (h : Quaternion.normSq (gross a) = (n : ℝ)) :
    ∃ m : ℤ, (n : ℤ) = 4*m ∨ (n : ℤ) = 4*m-1 := by
  obtain ⟨t, ht⟩ := trace_integral O ha
  have hstar : star a ∈ S := by
    have heq : a + star a = (t : H) := by
      rw [Quaternion.self_add_star', ← ht, Quaternion.coe_intCast]
    have hsub := S.sub_mem (intCast_mem S t) ha
    simpa only [← heq, add_sub_cancel_left] using hsub
  have hnorm := S.mul_mem ha hstar
  rw [Quaternion.self_mul_star] at hnorm
  obtain ⟨z, hz⟩ := scalar_integral O hp hnorm
  have hreal : (n : ℝ) = 4 * (z : ℝ) - (t : ℝ)^2 := by
    rw [← h, hz, ht]
    simp [gross, Quaternion.normSq_def']
    ring
  have hint : (n : ℤ) = 4*z-t^2 := by exact_mod_cast hreal
  obtain ht' | ht' : t = 2 * (t/2) ∨ t = 2 * (t/2) + 1 := by omega
  · refine ⟨z - (t/2)^2, Or.inl ?_⟩
    calc (n : ℤ) = 4*z - (2 * (t/2))^2 := by rw [← ht', hint]
         _ = _ := by ring
  · refine ⟨z - (t/2)^2 - t/2, Or.inr ?_⟩
    calc (n : ℤ) = 4*z - (2 * (t/2) + 1)^2 := by rw [← ht', hint]
         _ = _ := by ring

/-- Applies in particular to an attained positive minimum. -/
theorem three_le_gross_norm {p n : ℕ} {S : Subring H} (O : TraceBasis p S)
    (hp : 0 < p) (hn : 0 < n) (h : ∃ a ∈ S, Quaternion.normSq (gross a) = (n : ℝ)) :
    3 ≤ n := by
  obtain ⟨a, ha, hh⟩ := h
  obtain ⟨m, hm | hm⟩ := O.gross_norm_residues hp ha hh <;> omega

end GrossCrossings.OrderSubring.TraceBasis
