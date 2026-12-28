import GrossCrossings.Directional.CubicBoxOrbit

/-! # Signed permutations preserve the determinant and commute with cofactors. -/
namespace GrossCrossings.Directional.PrimeOrbit

open CubicBox

noncomputable section

theorem orthogonal (L : Label) : (signedPerm L).transpose * signedPerm L = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    cases he : L.2 i <;> simp [Matrix.mul_apply, signedPerm, he, sign]
  · simp [Matrix.mul_apply, signedPerm, ite_mul, mul_ite, h, Ne.symm h]

theorem det_sign (L : Label) : (signedPerm L).det ^ 2 = 1 := by
  simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, sq] using
    congrArg Matrix.det (orthogonal L)

theorem adj_sign (L : Label) :
    (signedPerm L).adjugate = (signedPerm L).det • (signedPerm L).transpose := by
  have hu : signedPerm L * (signedPerm L).transpose = 1 := mul_eq_one_comm.mp (orthogonal L)
  calc
    _ = (signedPerm L).adjugate * (signedPerm L * (signedPerm L).transpose) := by rw [hu,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

theorem det_signed (M : ZMat) (L : Label) : (signedGram M L).det = M.det := by
  rw [signedGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    mul_right_comm, ← sq, det_sign, one_mul]

theorem adj_signed (M : ZMat) (L : Label) :
    (signedGram M L).adjugate = signedGram M.adjugate L := by
  simp only [signedGram,Matrix.adjugate_mul_distrib,← Matrix.adjugate_transpose,
    adj_sign, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq, det_sign, one_smul, Matrix.mul_assoc]

theorem sym_signed {M : ZMat} (hm : M.IsSymm) (L : Label) : (signedGram M L).IsSymm := by
  show (signedGram M L).transpose = _
  rw [signedGram,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    hm.eq,Matrix.mul_assoc]

/-- Equality of signed transforms of the matrix would imply equality of
the corresponding transforms of the Gram matrix. -/
theorem reduced_injective {M : ZMat}
    (hd : Function.Injective (fun i => M.adjugate i i))
    (ho : ∀ i j, i ≠ j → M.adjugate i j ≠ 0) :
    Function.Injective (fun K : ReducedLabel => signedGram M (liftLabel K)) := by
  intro K J he
  apply reducedGram_injective M.adjugate hd ho
  simpa only [adj_signed] using congrArg Matrix.adjugate he

end
end GrossCrossings.Directional.PrimeOrbit
