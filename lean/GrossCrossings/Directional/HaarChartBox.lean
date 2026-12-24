import GrossCrossings.Directional.HaarTorus
import GrossCrossings.Directional.HaarChartAPI

/-! # A closed-ball and unit-box chart over a measurable set of frames -/

namespace GrossCrossings.Directional.HaarChartBox

open MeasureTheory Set HaarGroup HaarChart WindowBasis HaarTorus
open scoped ENNReal

noncomputable section

variable {n : ℕ} [NeZero n] {S : Set (Frame n)}

def P (S : Set (Frame n)) (R : ℝ) : Set (Frame (n+1)) :=
  {A | A 0 0 ≠ 0 ∧ (∀ j, row A j ∈ Ico (0 : ℝ) 1) ∧ base A ∈ S ∧
    A 0 ∈ Metric.closedBall 0 R}

theorem measurable_P (hS : MeasurableSet S) (R : ℝ) : MeasurableSet (P S R) := by
  have hm : MeasurableSet {A : Frame (n+1) | A 0 0 ≠ 0} :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  exact hm.inter (((box_measurable n).preimage (measurable_row n)).inter
    ((hS.preimage (measurable_base n)).inter
      (measurableSet_closedBall.preimage (measurable_head n))))

theorem join_mem (S : Set (Frame n)) (R : ℝ) {x : E (n+1)}
    (u : Fin n → ℝ) (B : Frame n) (hx : x 0 ≠ 0) :
    join x u B ∈ P S R ↔ u ∈ box n ∧ B ∈ S ∧ x ∈ Metric.closedBall 0 R := by
  simp only [P, Set.mem_ofPred_eq, join_zero, row_join x u B hx, base_join x u B hx,
    hx, ne_eq, not_false_eq_true, true_and, box]

private theorem integrate_head (S : Set (Frame n)) (R : ℝ) (B : Frame n) (u : Fin n → ℝ) :
    (∫⁻ x, (P S R).indicator (1 : Frame (n+1) → ℝ≥0∞) (join x u B)) =
      (box n).indicator (fun _ => S.indicator
        (fun _ => volume (Metric.closedBall (0 : E (n+1)) R)) B) u := by
  classical
  by_cases hu : u ∈ box n ∧ B ∈ S
  · rw [indicator_of_mem hu.1, indicator_of_mem hu.2, ← lintegral_indicator_one
      (μ := volume) measurableSet_closedBall]
    apply lintegral_congr_ae
    filter_upwards [ae_first (n+1)] with x hx
    simp [indicator, join_mem S R u B hx, hu.1, hu.2]
  · have hz : (box n).indicator (fun _ => S.indicator
        (fun _ => volume (Metric.closedBall (0 : E (n+1)) R)) B) u = 0 := by
      by_cases h : u ∈ box n
      · rw [indicator_of_mem h, indicator_of_notMem (fun hB => hu ⟨h, hB⟩)]
      · rw [indicator_of_notMem h]
    rw [hz, ← lintegral_zero (μ := (volume : Measure (E (n+1))))]
    apply lintegral_congr_ae
    filter_upwards [ae_first (n+1)] with x hx
    exact indicator_of_notMem (fun h =>
      let h' := (join_mem S R u B hx).mp h
      hu ⟨h'.1, h'.2.1⟩) _

/-- The first-coordinate hyperplane is discarded only in the innermost
integral. No finiteness or boundary hypothesis on S is required. -/
theorem integral_P (hS : MeasurableSet S) (R : ℝ) :
    (∫⁻ B, ∫⁻ u, ∫⁻ x, (P S R).indicator (1 : Frame (n+1) → ℝ≥0∞)
      (join x u B) ∂volume ∂volume ∂(HaarCone.surface (axes n))) =
      HaarCone.surface (axes n) S * volume (Metric.closedBall (0 : E (n+1)) R) := by
  simp_rw [integrate_head, lintegral_indicator_const (box_measurable n), box_volume, mul_one]
  rw [lintegral_indicator_const hS, mul_comm]

end

end GrossCrossings.Directional.HaarChartBox
