import GrossCrossings.Directional.QuaternionPresentation

/-!
# Clearing denominators of pure generators

The negative square of a pure quaternion lies in the center. If that
center consists of rational scalars, the denominator of the norm
provides a positive integral scaling factor.
-/

namespace GrossCrossings.Directional.GrossBridge

theorem rescale_pure (A : Subalgebra ℚ (Quaternion ℝ))
    (hc : ∀ z ∈ A, (∀ x ∈ A, z*x = x*z) → ∃ r : ℚ, z = (algebraMap ℚ (Quaternion ℝ)) r)
    {i : Quaternion ℝ} (hi : i ∈ A) (hi0 : i ≠ 0) (hr : i.re = 0) :
    ∃ n a : ℕ, 0 < n ∧ 0 < a ∧
      ((n : Quaternion ℝ) * i) * ((n : Quaternion ℝ) * i) = -(a : Quaternion ℝ) := by
  have hm : ((Quaternion.normSq i : ℝ) : Quaternion ℝ) ∈ A := by
    have h := A.neg_mem (A.mul_mem hi hi)
    rwa [← sq, Quaternion.sq_eq_neg_normSq.mpr hr, neg_neg] at h
  obtain ⟨q,hq⟩ := hc _ hm (fun x _ => Quaternion.coe_commutes _ x)
  have hu : (q.den : ℚ) * q = (q.num : ℚ) := by
    rw [mul_comm]
    exact ((div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp
      q.num_div_den).symm
  have hv := congrArg (algebraMap ℚ (Quaternion ℝ)) hu
  rw [map_mul, map_natCast, ← hq, map_intCast, ← Quaternion.coe_natCast,
    ← Quaternion.coe_mul, ← Quaternion.coe_intCast] at hv
  have he : (q.den : ℝ) * Quaternion.normSq i = (q.num : ℝ) :=
    congrArg (fun z : Quaternion ℝ => z.re) hv
  have hn : 0 < q.num := by
    have h : 0 < (q.num : ℝ) := by
      rw [← he]
      exact mul_pos (Nat.cast_pos.mpr q.den_pos)
        (lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr hi0).symm)
    exact_mod_cast h
  have hn' : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  refine ⟨q.den, q.den * q.num.toNat, q.den_pos, Nat.mul_pos q.den_pos (by omega), ?_⟩
  rw [← Quaternion.coe_natCast, ← sq, Quaternion.sq_eq_neg_normSq.mpr (by simp [hr]),
    map_mul, Quaternion.normSq_coe, sq, mul_assoc, he,
    ← Quaternion.coe_natCast, Nat.cast_mul, hn']

end GrossCrossings.Directional.GrossBridge
