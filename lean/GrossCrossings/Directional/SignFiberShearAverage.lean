import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-!
# Shear averages with an integrated remainder

The principal contribution F is within ε of M almost everywhere.
The residual contribution R need only have a small integral of its
absolute value over the full shear interval. In particular there is no
pointwise smallness assumption on the different-fiber contribution.
-/

namespace GrossCrossings.Directional.SignFiberShearAverage

open MeasureTheory Set
open scoped ENNReal

/-- The full interval for the reduced shear. -/
noncomputable def B : Set ℝ := Icc (-(1:ℝ)/2) (1/2)

theorem volume_B : volume.real B = 1 := by
  rw [B, Real.volume_real_Icc]
  norm_num

private theorem B_lt_top : volume B < ∞ := by
  rw [B, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

variable {I : Set ℝ} {F R : ℝ → ℝ} {M ε δ : ℝ}

/-- A local estimate. The bounded error implies integrability of F on I. -/
theorem local_error (hI : I ⊆ B)
    (hF : AEStronglyMeasurable F (volume.restrict I))
    (hε : ∀ᵐ β ∂volume.restrict I, |F β - M| ≤ ε)
    (hR : IntegrableOn R I) (hδ : (∫ β in I, |R β|) ≤ δ) :
    |(∫ β in I, F β + R β) - volume.real I * M| ≤ volume.real I * ε + δ := by
  have hfin : volume I < ∞ := (measure_mono hI).trans_lt B_lt_top
  have hnorm : ∀ᵐ β ∂volume.restrict I, ‖F β - M‖ ≤ ε := by
    simpa only [Real.norm_eq_abs] using hε
  have hfe : IntegrableOn (fun β => F β - M) I :=
    Integrable.mono' (integrableOn_const (C := ε) hfin.ne)
      (hF.sub aestronglyMeasurable_const) hnorm
  have hmc : IntegrableOn (fun _ : ℝ => M) I := integrableOn_const hfin.ne
  have hfi : IntegrableOn F I := by
    simpa only [Pi.add_def, sub_add_cancel] using hfe.add hmc
  have hmain : |(∫ β in I, F β) - volume.real I * M| ≤ volume.real I * ε := by
    have h := norm_setIntegral_le_of_norm_le_const_ae (f := fun β => F β - M) hfin hnorm
    rw [integral_sub hfi hmc, setIntegral_const, smul_eq_mul, Real.norm_eq_abs, mul_comm ε] at h
    exact h
  have hrem : |∫ β in I, R β| ≤ δ := by
    have h := norm_integral_le_integral_norm (μ := volume.restrict I) R
    simp only [Real.norm_eq_abs] at h
    exact h.trans hδ
  rw [integral_add hfi hR, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hmain hrem)

/-- The global absolute integral of R controls its contribution to every
measurable shear window. No lower bound on the size of I is required. -/
theorem set_error (hI : I ⊆ B)
    (hF : AEStronglyMeasurable F (volume.restrict I))
    (hε : ∀ᵐ β ∂volume.restrict I, |F β - M| ≤ ε)
    (hR : IntegrableOn R B) (hδ : (∫ β in B, |R β|) ≤ δ) :
    |(∫ β in I, F β + R β) - volume.real I * M| ≤ volume.real I * ε + δ := by
  refine local_error hI hF hε (hR.mono_set hI) (le_trans ?_ hδ)
  exact setIntegral_mono_set hR.abs (Filter.Eventually.of_forall fun β => abs_nonneg (R β))
    (Filter.Eventually.of_forall fun _ h => hI h)

/-- The requested window-independent estimate. -/
theorem uniform_error (hI : I ⊆ B)
    (hF : AEStronglyMeasurable F (volume.restrict I))
    (hε : ∀ᵐ β ∂volume.restrict I, |F β - M| ≤ ε) (he : 0 ≤ ε)
    (hR : IntegrableOn R B) (hδ : (∫ β in B, |R β|) ≤ δ) :
    |(∫ β in I, F β + R β) - volume.real I * M| ≤ ε + δ := by
  have hsize : volume.real I ≤ 1 := by
    rw [← volume_B]
    exact measureReal_mono hI B_lt_top.ne
  exact (set_error hI hF hε hR hδ).trans
    (add_le_add_left (mul_le_of_le_one_left he hsize) δ)

/-- One set of global hypotheses suffices for all shear windows. -/
theorem all_windows
    (hF : AEStronglyMeasurable F (volume.restrict B))
    (hε : ∀ᵐ β ∂volume.restrict B, |F β - M| ≤ ε)
    (hR : IntegrableOn R B) (hδ : (∫ β in B, |R β|) ≤ δ) (hI : I ⊆ B) :
    |(∫ β in I, F β + R β) - volume.real I * M| ≤ volume.real I * ε + δ :=
  set_error hI (hF.mono_measure (Measure.restrict_mono hI le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hI hε) hR hδ

/-- Closed interval version, including a degenerate interval. -/
theorem interval_error {a b : ℝ} (ha : -(1:ℝ)/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hF : AEStronglyMeasurable F (volume.restrict B))
    (hε : ∀ᵐ β ∂volume.restrict B, |F β - M| ≤ ε)
    (hR : IntegrableOn R B) (hδ : (∫ β in B, |R β|) ≤ δ) :
    |(∫ β in Icc a b, F β + R β) - (b - a) * M| ≤ (b - a) * ε + δ := by
  simpa only [Real.volume_real_Icc_of_le hab] using
    all_windows hF hε hR hδ (Icc_subset_Icc ha hb)

/-- On the full shear interval the main term has coefficient one. -/
theorem full_error
    (hF : AEStronglyMeasurable F (volume.restrict B))
    (hε : ∀ᵐ β ∂volume.restrict B, |F β - M| ≤ ε)
    (hR : IntegrableOn R B) (hδ : (∫ β in B, |R β|) ≤ δ) :
    |(∫ β in B, F β + R β) - M| ≤ ε + δ := by
  simpa only [volume_B, one_mul] using all_windows hF hε hR hδ (Subset.refl B)

end GrossCrossings.Directional.SignFiberShearAverage
