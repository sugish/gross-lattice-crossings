import GrossCrossings.Directional.OrderQuaternionPresentation

/-!
# Orthogonal coordinates of the rational symbol

The four elements 1, i, j, ij in the order have diagonal trace Gram
matrix with entries twice their norms. Their coordinate matrix in the
integral basis thus becomes invertible over the rationals.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderSubring Matrix

variable {p : ℕ} {S : Subring H}

private theorem symbol_norm {x : H} {a : ℕ}
    (hx : x.re = 0) (ha : x*x = -(a:H)) :
    Quaternion.normSq x = (a:ℝ) := by
  rw [← sq,Quaternion.sq_eq_neg_normSq.mpr hx,← Quaternion.coe_natCast] at ha
  simpa using congrArg (fun z : H => z.re) ha

private theorem symbol_pairings {i j : H} {a b : ℕ}
    (hi : i.re = 0) (hj : j.re = 0) (ha : i*i = -(a:H))
    (hb : j*j = -(b:H)) (hij : i*j = -(j*i)) :
    (i*j).re = 0 ∧ (i*(i*j)).re = 0 ∧ (j*(i*j)).re = 0 := by
  refine ⟨?_,?_,?_⟩
  · have h := congrArg (fun z : H => z.re) hij
    simp [Quaternion.re_mul] at h ⊢
    linarith only [h]
  · rw [← mul_assoc,ha,← Quaternion.coe_natCast]
    simp [Quaternion.re_mul,hj]
  · have hm : j * (i*j) = -(j*j*i) := by
      rw [hij,mul_neg j (j*i),← mul_assoc]
    rw [hm,hb,← Quaternion.coe_natCast]
    simp [Quaternion.re_mul,hi]

set_option maxHeartbeats 1100000 in
private theorem symbol_table {i j k : H} {a b : ℕ}
    (hi : i.re = 0) (hj : j.re = 0) (hk : k.re = 0)
    (hij : (i*j).re = 0) (hik : (i*k).re = 0) (hjk : (j*k).re = 0)
    (ha : Quaternion.normSq i = (a:ℝ)) (hb : Quaternion.normSq j = (b:ℝ))
    (hc : Quaternion.normSq k = (a:ℝ) * b) :
    traceGram (columns ![1,i,j,k]) =
      (Matrix.diagonal ![2,2*(a:ℚ),2*(b:ℚ),2*(a:ℚ)*b]).map (algebraMap ℚ ℝ) := by
  simp [Quaternion.normSq_def',Quaternion.re_mul,hi,hj,hk] at ha hb hc hij hik hjk
  ext r s
  rw [traceGram_columns]
  fin_cases r <;> fin_cases s <;>
    simp [Quaternion.re_mul,hi,hj,hk] <;>
    first | rfl | linarith only [ha,hb,hc,hij,hik,hjk]

private theorem symbol_gram (O : TraceBasis p S) {i j : H} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (his : i ∈ S) (hjs : j ∈ S)
    (hi : i.re = 0) (hj : j.re = 0) (hi2 : i*i = -(a:H))
    (hj2 : j*j = -(b:H)) (hij : i*j = -(j*i)) :
    ∃ Y : Matrix Four Four ℚ, Y.det ≠ 0 ∧
      Y.transpose * (O.T.map (fun z => (z:ℚ))) * Y =
        Matrix.diagonal ![2,2*(a:ℚ),2*(b:ℚ),2*(a:ℚ)*b] := by
  obtain ⟨hu,hv,hw⟩ := symbol_pairings hi hj hi2 hj2 hij
  have hM := symbol_table hi hj hu hu hv hw (symbol_norm hi hi2) (symbol_norm hj hj2)
    (by rw [map_mul,symbol_norm hi hi2,symbol_norm hj hj2])
  have hS (r : Four) : ![(1:H),i,j,i*j] r ∈ S := by
    fin_cases r
    · exact S.one_mem
    · exact his
    · exact hjs
    · exact S.mul_mem his hjs
  obtain ⟨N,hN⟩ := columns_factor (basisMatrix O.basis) ![1,i,j,i*j]
    (fun r => (inSpan_basisMatrix_iff O.basis _).mpr (hS r))
  let Y := N.map (fun z => (z:ℚ))
  let D := Matrix.diagonal ![2,2*(a:ℚ),2*(b:ℚ),2*(a:ℚ)*b]
  have hT : (O.T.map (fun z => (z:ℚ))).map (algebraMap ℚ ℝ) =
      traceGram (basisMatrix O.basis) := by
    rw [← O.trace_eq]
    ext
    simp
  have hY : Y.map (algebraMap ℚ ℝ) = N.map (fun z => (z:ℝ)) := by
    ext
    simp [Y]
  have h : Y.transpose * (O.T.map (fun z => (z:ℚ))) * Y = D := by
    apply Matrix.map_injective (algebraMap ℚ ℝ).injective
    dsimp only
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,hY,hT]
    rw [hN] at hM
    rw [← show traceGram (basisMatrix O.basis * N.map (fun z => (z:ℝ))) =
      D.map (algebraMap ℚ ℝ) from hM]
    simp only [traceGram,transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  refine ⟨Y,?_,h⟩
  have hn : D.det ≠ 0 := by
    unfold D
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_succ,ha.ne',hb.ne']
  intro hz
  apply hn
  rw [← h,Matrix.det_mul,hz,mul_zero]

/-- The symbol presentation and the rational diagonalization use the
same positive integral parameters. -/
theorem order_symbol_gram (hp : 0 < p) (O : TraceBasis p S) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
    ∃ e : QuaternionAlgebra ℚ (-(a : ℚ)) 0 (-(b : ℚ)) ≃ₐ[ℚ]
        Algebra.adjoin ℚ (S : Set H),
      (e ⟨0,1,0,0⟩ : H) ∈ S ∧ (e ⟨0,0,1,0⟩ : H) ∈ S ∧
      (e ⟨0,1,0,0⟩ : H).re = 0 ∧ (e ⟨0,0,1,0⟩ : H).re = 0 ∧
      ∃ Y : Matrix Four Four ℚ, Y.det ≠ 0 ∧
        Y.transpose * (O.T.map (fun z => (z:ℚ))) * Y =
          Matrix.diagonal ![2,2*(a:ℚ),2*(b:ℚ),2*(a:ℚ)*b] := by
  obtain ⟨a,b,i,j,ha,hb,hi,hj,_,_,hi0,hj0,hi2,hj2,hij⟩ := order_pure_pair hp O
  let A := Algebra.adjoin ℚ (S : Set H)
  have hiA : i ∈ A := Algebra.subset_adjoin hi
  have hjA : j ∈ A := Algebra.subset_adjoin hj
  refine ⟨a,b,ha,hb,quaternionPresentation A (rational_finrank O)
    ha hb hiA hjA hi2 hj2 hij,?_⟩
  rw [quaternionPresentation_i,quaternionPresentation_j]
  exact ⟨hi,hj,hi0,hj0,symbol_gram O ha hb hi hj hi0 hj0 hi2 hj2 hij⟩

end GrossCrossings.Directional.GrossBridge
