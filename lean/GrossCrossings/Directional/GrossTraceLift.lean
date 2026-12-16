import GrossCrossings.OrderSubring

/-!
# Recovering a scalar lift from its Gross projection

For an embedded order with integral trace pairing, both the trace of
an element and the trace of its square are integral. Their combination
gives the Gross norm, which determines the trace modulo two.
-/

namespace GrossCrossings.Directional.GrossBridge

open Matrix GrossModel OrderSubring

private theorem integral_trace {p : ℕ} {S : Subring H} (O : TraceBasis p S)
    {a : H} (ha : a ∈ S) : ∃ m : ℤ, (m : ℝ) = 2 * a.re := by
  obtain ⟨n, hn⟩ := (inSpan_basisMatrix_iff O.basis a).2 ha
  have ht (j : Four) : (O.T 0 j : ℝ) = 2 * basisMatrix O.basis 0 j := by
    have h : (O.T 0 j : ℝ) = traceGram (basisMatrix O.basis) 0 j :=
      congrArg (fun M : Matrix Four Four ℝ => M 0 j) O.trace_eq
    rw [h, basisMatrix, traceGram_columns]
    simp [columns, coords, O.first_eq_one]
  refine ⟨∑ j, O.T 0 j * n j, ?_⟩
  change _ = 2 * coords a 0
  rw [← hn]
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, ht,
    Finset.mul_sum, mul_assoc]

private theorem projected_trace (a : H) :
    Quaternion.normSq (gross a) = (2 * a.re)^2 - 2 * (2 * (a*a).re) := by
  simp [gross, Quaternion.normSq_def', Quaternion.re_mul]
  ring

private theorem projected_norm (a : H) :
    Quaternion.normSq (gross a) = 4 * Quaternion.normSq a - (2 * a.re)^2 := by
  simp [gross, Quaternion.normSq_def']
  ring

/-- A quaternion with prescribed real part and norm from the first order
and Gross projection in the second order belongs to the second order.
Neither maximality nor primeness is used. -/
theorem trace_lift {p : ℕ} {S T : Subring H} (O : TraceBasis p S) (U : TraceBasis p T)
    {a z : H} (ha : a ∈ S) (hre : z.re = a.re)
    (hn : Quaternion.normSq z = Quaternion.normSq a)
    (hg : ∃ b ∈ T, gross b = gross z) : z ∈ T := by
  obtain ⟨b, hb, hgb⟩ := hg
  obtain ⟨m, hm⟩ := integral_trace O ha
  obtain ⟨n, hn'⟩ := integral_trace U hb
  obtain ⟨s, hs⟩ := integral_trace O (S.mul_mem ha ha)
  obtain ⟨t, ht⟩ := integral_trace U (T.mul_mem hb hb)
  have hN : Quaternion.normSq (gross a) = Quaternion.normSq (gross b) := by
    rw [hgb, projected_norm, projected_norm, hre, hn]
  rw [projected_trace, projected_trace, ← hm, ← hn', ← hs, ← ht] at hN
  have he : m^2 - 2*s = n^2 - 2*t := by exact_mod_cast hN
  have hd : (2 : ℤ) ∣ (m - n)^2 := ⟨s - t - n*(m-n), by linarith only [he]⟩
  obtain ⟨c, hc⟩ := Int.prime_two.dvd_of_dvd_pow hd
  have hc' : (m : ℝ) - n = 2 * (c : ℝ) := by exact_mod_cast hc
  have hz : z = b + (c : H) := by
    apply Quaternion.ext
    · simp
      linarith only [hc', hm, hn', hre]
    · have hi := congrArg (fun x : H => x.imI) hgb
      simp [gross] at hi ⊢
      linarith
    · have hj := congrArg (fun x : H => x.imJ) hgb
      simp [gross] at hj ⊢
      linarith
    · have hk := congrArg (fun x : H => x.imK) hgb
      simp [gross] at hk ⊢
      linarith
  rw [hz]
  exact T.add_mem hb (by simp)

end GrossCrossings.Directional.GrossBridge
