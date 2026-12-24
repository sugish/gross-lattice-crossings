import GrossCrossings.Directional.HaarDisintegration

/-! # Null sets in the first column of the determinant-one slice -/

namespace GrossCrossings.Directional.HaarSphere

open MeasureTheory Set WindowBasis HaarGroup
open scoped ENNReal

noncomputable section

/-- First-column preimages preserve null sets. The first-column law need
not be finite, so the null integral is evaluated before the other two. -/
theorem frame_null (n : ℕ) [NeZero n] {s : Set (E (n+1))} (hs : MeasurableSet s)
    (hz : volume s = 0) :
    HaarCone.surface (axes (n+1)) {A : Frame (n+1) | A 0 ∈ s} = 0 := by
  have hm : MeasurableSet {A : Frame (n+1) | A 0 ∈ s} := hs.preimage (measurable_pi_apply 0)
  rw [← lintegral_indicator_one hm, HaarDisintegration.formula (measurable_one.indicator hm)]
  have hinner (B : Frame n) (u : Fin n → ℝ) :
      (∫⁻ x, {A : Frame (n+1) | A 0 ∈ s}.indicator (1 : Frame (n+1) → ℝ≥0∞)
        (HaarChart.join x u B)) = 0 := by
    refine Eq.trans ?_ ((lintegral_indicator_one (μ := volume) hs).trans hz)
    refine lintegral_congr fun x => ?_
    by_cases h : x ∈ s <;> simp [indicator, HaarChart.join, h]
  simp_rw [hinner]
  simp

theorem first (n : ℕ) [NeZero n] [MeasurableSpace (G (n+1))]
    [BorelSpace (G (n+1))] (b : ℝ) :
    ∀ᵐ g ∂HaarGroup.surfaceSL (n+1), ‖HaarUnfold.columns g 0‖ ≠ b := by
  have hm : MeasurableSet (Metric.sphere (0 : E (n+1)) b) :=
    measurableSet_eq_fun (measurable_id.dist measurable_const) measurable_const
  have hz := frame_null n hm
    (Measure.addHaar_sphere volume 0 b)
  have he : {g : G (n+1) | ¬ ‖HaarUnfold.columns g 0‖ ≠ b} =
      columns ⁻¹' {A : Frame (n+1) | A 0 ∈ Metric.sphere 0 b} := by
    ext g
    simp [HaarUnfold.columns, columns]
  rw [ae_iff, he, surfaceSL_preimage (Nat.succ_pos n)]
  exact hz

end

end GrossCrossings.Directional.HaarSphere
