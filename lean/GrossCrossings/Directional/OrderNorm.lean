import GrossCrossings.OrderSubring

/-!
# Norm and first variation in four integral coordinates

The integer n = xᵀTx is twice the norm of the quaternion z with
coordinates x. Applying the same formula to z² shows that n² is
even. Thus the division by two in the norm is exact, with no
restriction on the residue characteristic.
-/

namespace GrossCrossings.Directional.GrossBridge
open Matrix GrossModel OrderSubring

def orderNorm (T : Matrix Four Four ℤ) (x : Four → ℤ) : ℤ :=
  (x ⬝ᵥ (T *ᵥ x)) / 2

variable {p : ℕ} {S : Subring H} (O : TraceBasis p S)

theorem order_symmetric : O.T.IsSymm := by
  have h (i j : Four) : (O.T i j : ℝ) = traceGram (basisMatrix O.basis) i j :=
    congrArg (fun A : Matrix Four Four ℝ => A i j) O.trace_eq
  ext i j
  rw [transpose_apply]
  apply Int.cast_injective (α := ℝ)
  rw [h,h]
  simp [traceGram, Matrix.mul_apply, mul_comm]

private theorem twice_norm {z : H} (x : Four → ℤ)
    (hz : basisMatrix O.basis *ᵥ (fun i => (x i : ℝ)) = coords z) :
    ((x ⬝ᵥ (O.T *ᵥ x) : ℤ) : ℝ) = 2*Quaternion.normSq z := by
  have h : ((x ⬝ᵥ (O.T *ᵥ x) : ℤ) : ℝ) =
      (fun i => (x i : ℝ)) ⬝ᵥ
        (O.T.map (fun z => (z : ℝ)) *ᵥ (fun i => (x i : ℝ))) := by
    simp [dotProduct, Matrix.mulVec]
  rw [h,O.trace_eq,traceGram,smul_mulVec,dotProduct_smul,
    ← mulVec_mulVec,dotProduct_transpose_mulVec,hz]
  simp [dotProduct,Fin.sum_univ_succ,coords,Quaternion.normSq_def',smul_eq_mul]
  ring

private theorem norm_sum_twice (x : Four → ℤ) :
    ((x ⬝ᵥ (O.T *ᵥ x) : ℤ) : ℝ) =
      2*Quaternion.normSq (∑ i, x i • (O.basis i : H)) := by
  apply twice_norm
  let f : H →ₗ[ℤ] (Four → ℝ) :=
    (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).toLinearMap.restrictScalars ℤ
  have he (z : H) : f z = coords z := rfl
  change _ = f _
  rw [map_sum]
  simp only [map_zsmul]
  ext j
  simp [basisMatrix,Matrix.mulVec,dotProduct,columns,Finset.sum_apply,he,mul_comm]

/-- Exact divisibility by two on every vector. -/
theorem orderNorm_double (x : Four → ℤ) :
    2*orderNorm O.T x = x ⬝ᵥ (O.T *ᵥ x) := by
  let z := ∑ i, x i • (O.basis i : H)
  have hz : z ∈ S := S.sum_mem fun i _ => S.zsmul_mem (O.basis i).property (x i)
  obtain ⟨v,hv⟩ := (inSpan_basisMatrix_iff O.basis _).mpr (S.mul_mem hz hz)
  have hd : (x ⬝ᵥ (O.T *ᵥ x))^2 = 2*(v ⬝ᵥ (O.T *ᵥ v)) := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_pow,Int.cast_mul,Int.cast_ofNat,norm_sum_twice O x,twice_norm O v hv,map_mul]
    unfold z
    ring
  have he : (2:ℤ) ∣ x ⬝ᵥ (O.T *ᵥ x) :=
    (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow ⟨_,hd⟩
  exact Int.mul_ediv_cancel' he

theorem orderNorm_cast (x : Four → ℤ) :
    (orderNorm O.T x : ℝ) = Quaternion.normSq (∑ i, x i • (O.basis i : H)) := by
  have h := norm_sum_twice O x
  rw [← orderNorm_double,Int.cast_mul,Int.cast_ofNat] at h
  linarith only [h]

theorem order_diagonal_even (i : Four) : Even (O.T i i) := by
  refine ⟨orderNorm O.T (Pi.single i 1), ?_⟩
  rw [← two_mul,orderNorm_double,single_dotProduct,one_mul]
  simp [Matrix.mulVec]

/-- The linear term is the pairing with the integral gradient T x. -/
theorem orderNorm_add_smul (x y : Four → ℤ) (m : ℤ) :
    orderNorm O.T (x + m • y) =
      orderNorm O.T x + m*(y ⬝ᵥ (O.T *ᵥ x)) + m^2*orderNorm O.T y := by
  have hsym : x ⬝ᵥ (O.T *ᵥ y) = y ⬝ᵥ (O.T *ᵥ x) := by
    calc
      _ = x ⬝ᵥ (O.Tᵀ *ᵥ y) := by rw [order_symmetric O]
      _ = _ := by rw [dotProduct_transpose_mulVec,dotProduct_comm]
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [orderNorm_double]
  simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,
    dotProduct_smul,smul_eq_mul,hsym]
  rw [← orderNorm_double O x,← orderNorm_double O y]
  ring

theorem orderNorm_add_single (x : Four → ℤ) (i : Four) (m : ℤ) :
    orderNorm O.T (x + m • Pi.single i 1) =
      orderNorm O.T x + m*(O.T *ᵥ x) i + m^2*orderNorm O.T (Pi.single i 1) := by
  rw [orderNorm_add_smul,single_dotProduct,one_mul]

end GrossCrossings.Directional.GrossBridge
