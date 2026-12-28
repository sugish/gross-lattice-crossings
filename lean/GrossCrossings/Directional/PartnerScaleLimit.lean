import GrossCrossings.Directional.PartnerScale
import GrossCrossings.Directional.PartnerThreshold
import Mathlib.Tactic.FieldSimp

/-!
# Normalization of short-partner estimates

The two estimates in (2) of the grid argument have different logarithmic
losses. The lower bound alone supplies eventual positivity. Both are
hypotheses here, with the discrepancy estimate needed only when Q ≥ 1.
-/

open Filter Finset
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale
noncomputable section

variable {η c : ℝ} {F : ℝ → ℝ}

def weightScale (R : ℝ) := R ^ 2 * h R * T R
def mainScale (η R : ℝ) := X η R * h R * (T R) ^ 2

theorem weightScale_pos {R : ℝ} (hR : 0 < R) : 0 < weightScale R := by
  rw [weightScale, T_eq hR, h]
  positivity

theorem mainScale_pos (η : ℝ) {R : ℝ} (hR : 0 < R) : 0 < mainScale η R := by
  rw [mainScale, T_eq hR, X, h]
  positivity

theorem mainScale_factor (η : ℝ) {R : ℝ} (hR : 0 < R) :
    mainScale η R = delta η R * T R * weightScale R := by
  rw [mainScale, weightScale, delta]
  field_simp

theorem sparse_factor (η : ℝ) {R : ℝ} (hR : 0 < R) :
    R * h R * T R * Real.sqrt (X η R * T R) =
      weightScale R * Real.sqrt (delta η R * T R) := by
  rw [delta, div_mul_eq_mul_div, Real.sqrt_div (by rw [X, T_eq hR]; positivity),
    Real.sqrt_sq hR.le, weightScale]
  field_simp

theorem mass_pos {S L c z : ℝ} (hc : 0 < c) (hs : 0 < S) (hz : 0 < z)
    (hL : c * S ≤ z * L) : 0 < L :=
  pos_of_mul_pos_right ((mul_pos hc hs).trans_le hL) hz.le

/-- A common normalization step. The upper envelope need not itself
be nonnegative away from the range in the hypotheses. -/
theorem ratio_zero (U L S A : ℝ → ℝ) (k : ℕ) (hc : 0 < c)
    (hdec : Tendsto (fun R => F R * Real.log R ^ k * A R) atTop (𝓝 0))
    (hb : ∀ᶠ R in atTop, 0 < S R ∧ 0 ≤ U R ∧ U R ≤ F R * S R * A R ∧
      c * S R ≤ Real.log R ^ k * L R) :
    Tendsto (fun R => U R / L R) atTop (𝓝 0) := by
  have hu := hdec.div_const c
  rw [zero_div] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hb] with R hR H
    exact div_nonneg H.2.1 (mass_pos hc H.1 (pow_pos (Real.log_pos hR) k) H.2.2.2).le
  filter_upwards [eventually_gt_atTop (1 : ℝ), hb] with R hR H
  obtain ⟨hs, hu₀, hU, hL⟩ := H
  have hz := pow_pos (Real.log_pos hR) k
  have hl := mass_pos hc hs hz hL
  rw [div_le_div_iff₀ hl hc]
  apply le_of_mul_le_mul_right _ hs
  calc
    U R * c * S R = U R * (c * S R) := by ring
    _ ≤ U R * (Real.log R ^ k * L R) := mul_le_mul_of_nonneg_left hL hu₀
    _ ≤ F R * S R * A R * (Real.log R ^ k * L R) :=
      mul_le_mul_of_nonneg_right hU (mul_pos hz hl).le
    _ = _ := by ring

/-- The discrepancy-to-main ratio in (2) for any fixed smooth test. -/
theorem relative_zero (hη : 1 / 7 < η) (hF : Subpower F) (hc : 0 < c)
    (U L : ℝ → ℝ)
    (hb : ∀ᶠ R in atTop, 1 ≤ Q η R →
      0 ≤ U R ∧ U R ≤ F R * mainScale η R * loss η R ∧
      c * mainScale η R ≤ Real.log R ^ 4 * L R) :
    Tendsto (fun R => U R / L R) atTop (𝓝 0) := by
  refine ratio_zero U L (mainScale η) (loss η) 4 hc (dense_decay hη hF 4) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), (Q_large hη).eventually_ge_atTop 1, hb]
    with R hR hq H
  exact ⟨mainScale_pos η hR, H hq⟩

/-- For integer counts the opposite direction has an eventual lower
bound of one, assuming only the uniform upper bound on the sharp mean
and a positive total main term. -/
theorem relative_ge_one {ι : Type*} (hη : η < 1 / 7) (C : ℝ)
    (s : ℝ → Finset ι) (n : ℝ → ι → ℕ) (m w : ℝ → ι → ℝ)
    (hb : ∀ᶠ R in atTop, (∀ i ∈ s R, m R i ≤ C * (delta η R * T R)) ∧
      (∀ i ∈ s R, 0 ≤ w R i) ∧ 0 < ∑ i ∈ s R, w R i * m R i) :
    ∀ᶠ R in atTop, 1 ≤ (∑ i ∈ s R, w R i * |(n R i : ℝ) - m R i|) /
      (∑ i ∈ s R, w R i * m R i) := by
  have hlim := (deltaT_small hη).const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hb]
    with R hsmall H
  rw [le_div_iff₀ H.2.2, one_mul]
  exact PartnerThreshold.weighted _ _ _ _ (fun i hi => (H.1 i hi).trans hsmall.le) H.2.1

end
end GrossCrossings.Directional.PartnerScale
