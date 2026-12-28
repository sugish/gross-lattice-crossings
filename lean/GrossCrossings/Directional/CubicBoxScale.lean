import GrossCrossings.Directional.CubicBoxCompletion

/-! # From a short determinant interval to the normalized box

The left endpoint is s, the natural scale is R, and the target
determinant is 2n. We allow a subinterval of length at most h R³.
The two cube roots are denoted by t and w.
-/

namespace GrossCrossings.Directional.CubicBox

variable {R h t w s n : ℝ}

theorem scale_gap (h0 : 0 ≤ h) (hR : 0 < R) (hs : R^3 ≤ s)
    (hn : s ≤ n) (hwid : n - s ≤ h * R^3)
    (ht : t^3 = 2*s) (hw : w^3 = 2*n) :
    R ≤ t ∧ t ≤ w ∧ w - t ≤ w*h := by
  have hR3 : 0 < R^3 := pow_pos hR _
  have ht0 : 0 < t := by
    by_contra! hbad
    have : t^3 ≤ 0 := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hbad]
    linarith only [hR3, hs, ht, this]
  have hw0 : 0 < w := by
    by_contra! hbad
    have : w^3 ≤ 0 := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg w) hbad]
    linarith only [hR3, hs, hn, hw, this]
  have hrt : R ≤ t := (pow_le_pow_iff_left₀ hR.le ht0.le (by decide : (3 : ℕ) ≠ 0)).mp
    (by linarith only [hR3, hs, ht])
  have htw : t ≤ w := (pow_le_pow_iff_left₀ ht0.le hw0.le (by decide : (3 : ℕ) ≠ 0)).mp
    (by linarith only [hn, ht, hw])
  refine ⟨hrt, htw, (mul_le_mul_iff_left₀ (pow_pos hw0 2)).mp ?_⟩
  calc
    _ ≤ w^3 - t^3 := by
      nlinarith only [mul_nonneg ht0.le (sub_nonneg.mpr (pow_le_pow_left₀ ht0.le htw 2))]
    _ ≤ h * w^3 := by
      have hu := mul_le_mul_of_nonneg_left (show R^3 ≤ n from hs.trans hn) h0
      rw [ht, hw]
      linarith only [hwid, hu]
    _ = _ := by ring

private theorem diag_norm {a : ℝ} (h0 : 0 ≤ h) (hw : 0 < w)
    (hr : R ≤ w) (ht : t ≤ w) (hgap : w - t ≤ w*h)
    (ha : t ≤ a ∧ a ≤ t + R*h) : |w⁻¹ * a - 1| ≤ h := by
  have hl : 1-h ≤ w⁻¹ * a := by
    apply (le_inv_mul_iff₀ hw).mpr
    linarith only [hgap, ha.1]
  have hu : w⁻¹ * a ≤ 1+h := by
    apply (inv_mul_le_iff₀ hw).mpr
    linarith only [ht, ha.2, mul_le_mul_of_nonneg_right hr h0]
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem raw_log_length_bound {M : Mat} {r : ℝ} (hr : 0 < r)
    (hv : ∃ i, r^2 ≤ ((w^2)⁻¹ • M.adjugate) i i)
    (h0 : 0 ≤ h) (h1 : 20*h ≤ 1) (hR : 0 < R) (hs : R^3 ≤ s)
    (hn : s ≤ n) (hwid : n - s ≤ h * R^3)
    (ht : t^3 = 2*s) (hw : w^3 = 2*n) (hd : M.det = 2*n)
    (ha : t ≤ M 0 0 ∧ M 0 0 ≤ t + R*h) (hb : t ≤ M 1 1 ∧ M 1 1 ≤ t + R*h)
    (ho : ∀ i j, i ≠ j → |M i j| ≤ R * Real.sqrt h) :
    3 * Real.log r ≤ 120*h := by
  obtain ⟨hrt, htw, hgap⟩ := scale_gap h0 hR hs hn hwid ht hw
  have hrw := hrt.trans htw
  have hw0 := hR.trans_le hrw
  apply log_length_bound (M := w⁻¹ • M) hr _ h0 h1
  · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hd, ← hw,
      inv_mul_cancel₀ (pow_ne_zero _ hw0.ne')]
  · exact diag_norm h0 hw0 hrw htw hgap ha
  · exact diag_norm h0 hw0 hrw htw hgap hb
  · intro i j hij
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hw0)]
    exact (inv_mul_le_iff₀ hw0).mpr ((ho i j hij).trans
      (mul_le_mul_of_nonneg_right hrw (Real.sqrt_nonneg h)))
  · simpa only [Matrix.adjugate_smul, Fintype.card_fin, inv_pow] using hv

end GrossCrossings.Directional.CubicBox
