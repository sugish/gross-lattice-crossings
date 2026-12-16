import GrossCrossings.OrderSubring

/-! Discriminants under inclusion of embedded quaternion orders. -/

namespace GrossCrossings.Directional.GrossBridge

open Matrix GrossModel OrderGram OrderSubring

noncomputable section

/-- Write the smaller basis in the larger one over the integers. -/
theorem overorder_factor {S T : Subring H} (h : S ≤ T)
    (a : Module.Basis Four ℤ S) (b : Module.Basis Four ℤ T) :
    ∃ N : Matrix Four Four ℤ, basisMatrix a = basisMatrix b * N.map (fun z => (z : ℝ)) :=
  columns_factor (basisMatrix b) (fun i => (a i : H))
    (fun i => (inSpan_basisMatrix_iff b _).2 (h (a i).property))

/-- The overorder spans the real quaternion algebra before any trace
integrality statement for its own basis has been established. -/
theorem overorder_det_ne_zero {p : ℕ} {S T : Subring H} (hp : p.Prime)
    (O : TraceBasis p S) (h : S ≤ T) (b : Module.Basis Four ℤ T) :
    (basisMatrix b).det ≠ 0 := by
  obtain ⟨N,hN⟩ := overorder_factor h O.basis b
  have hD := discr_real p _ _ O.trace_eq O.discriminant
  intro hz
  rw [traceGram_det, hN, det_mul, hz, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0)] at hD
  exact (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)) hD.symm

/-- No square determinant assumption on the overorder is needed. -/
theorem overorder_discriminant {p : ℕ} {S T : Subring H} (O : TraceBasis p S)
    (b : Module.Basis Four ℤ T) (R N : Matrix Four Four ℤ)
    (hR : R.map (fun z => (z : ℝ)) = traceGram (basisMatrix b))
    (hN : basisMatrix O.basis = basisMatrix b * N.map (fun z => (z : ℝ))) :
    (p : ℤ)^2 = R.det * N.det^2 := by
  have hD := discr_real p _ _ O.trace_eq O.discriminant
  rw [traceGram_det, hN, det_mul, ← Int.cast_det] at hD
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_pow, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_det R, hR,
    traceGram_det, ← hD]
  ring

/-- The adjugate gives an integral inverse when the squared index is one. -/
theorem overorder_eq_of_unit_index {S T : Subring H} (h : S ≤ T)
    (a : Module.Basis Four ℤ S) (b : Module.Basis Four ℤ T) (N : Matrix Four Four ℤ)
    (hN : basisMatrix a = basisMatrix b * N.map (fun z => (z : ℝ))) (hu : N.det^2 = 1) :
    S = T := by
  let M := N.det • N.adjugate
  have hi : N * M = 1 := by
    rw [show M = N.det • N.adjugate from rfl, Matrix.mul_smul, Matrix.mul_adjugate,
      smul_smul, ← sq, hu, one_smul]
  have hcast (v : Four → ℤ) :
      N.map (fun z => (z : ℝ)) *ᵥ (fun j => (v j : ℝ)) = fun j => ((N *ᵥ v) j : ℝ) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  refine le_antisymm h ?_
  intro x hx
  obtain ⟨v,hv⟩ := (inSpan_basisMatrix_iff b x).2 hx
  apply (inSpan_basisMatrix_iff a x).1
  refine ⟨M *ᵥ v, ?_⟩
  rw [hN, ← Matrix.mulVec_mulVec, hcast, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  exact hv

/-- For prime reduced discriminant a proper overorder with integral
trace pairing must have trace determinant one. -/
theorem order_inclusion_eq_or_one {p : ℕ} {S T : Subring H} (hp : p.Prime)
    (O : TraceBasis p S) (h : S ≤ T) (b : Module.Basis Four ℤ T)
    (R : Matrix Four Four ℤ) (hR : R.map (fun z => (z : ℝ)) = traceGram (basisMatrix b)) :
    S = T ∨ R.det = 1 := by
  obtain ⟨N,hN⟩ := overorder_factor h O.basis b
  have hd := overorder_discriminant O b R N hR hN
  have hdiv : N.det.natAbs ∣ p := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).1
    have hdivZ : N.det^2 ∣ (p : ℤ)^2 := ⟨R.det, hd.trans (mul_comm _ _)⟩
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdivZ
  rcases hp.eq_one_or_self_of_dvd _ hdiv with hu | he
  · left
    apply overorder_eq_of_unit_index h O.basis b N hN
    rw [← Int.natAbs_sq, hu]
    norm_num
  · right
    rw [← Int.natAbs_sq N.det, he] at hd
    apply mul_right_cancel₀ (show (p : ℤ)^2 ≠ 0 from pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero))
    rw [one_mul]
    exact hd.symm

end

end GrossCrossings.Directional.GrossBridge
