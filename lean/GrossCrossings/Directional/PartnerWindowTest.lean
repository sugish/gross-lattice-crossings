import GrossCrossings.Directional.SharpWindowTest

/-!
# A fixed test strictly inside a positive partner window

The outer radius is one quarter of the window width. The mass bound
comes from the inner interval where the test is identically one.
-/

namespace GrossCrossings.Directional.PartnerSieve

open MeasureTheory
open scoped ContDiff

theorem window_test {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (l u M : ℝ) (ψ : ℝ → ℝ), 0 < l ∧ 0 < u ∧ a < l ∧ u < b ∧
      HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∀ t, ψ t ≤ M) ∧
      (∀ t, ψ t ≠ 0 → l ≤ t ∧ t ≤ u) ∧ 0 < ∫ t, ψ t := by
  let c := (a+b)/2
  let f : ContDiffBump c := ⟨(b-a)/8, (b-a)/4, by linarith, by linarith⟩
  have hl : a < c-f.rOut := by
    change a < (a+b)/2-(b-a)/4
    linarith
  have hu : c+f.rOut < b := by
    change (a+b)/2+(b-a)/4 < b
    linarith
  have hr := f.rIn_pos.trans f.rIn_lt_rOut
  refine ⟨c-f.rOut, c+f.rOut, 1, f, ha.trans hl, by linarith, hl, hu,
    f.hasCompactSupport, f.contDiff, fun _ => f.nonneg, fun _ => f.le_one, ?_, ?_⟩
  · intro t ht
    have hd : t ∈ Metric.closedBall c f.rOut :=
      Metric.mem_closedBall.mpr (lt_of_not_ge (fun h => ht (f.zero_of_le_dist h))).le
    rw [Real.closedBall_eq_Icc] at hd
    exact hd
  · exact lt_of_lt_of_le (mul_pos (by norm_num) f.rIn_pos) (SharpWindow.bump_mass f).1

end GrossCrossings.Directional.PartnerSieve
