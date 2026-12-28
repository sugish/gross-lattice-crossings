import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Fixed smooth tests for moving half-open intervals

Both tests are ordinary real smooth bumps, with compact support in
the open positive half-line. Their radii do not depend on the sample.
-/

namespace GrossCrossings.Directional.SharpWindow

open Set MeasureTheory Filter
open scoped Topology ContDiff
noncomputable section

/-- The class of fixed tests for the grid estimate. -/
def Good (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi 0 ∧
    (∀ x, 0 ≤ f x) ∧ f ≠ 0

def cut (a b q : ℝ) : ℝ → ℝ := (Ioc (a*q) (b*q)).indicator 1

variable {c : ℝ}

theorem good_bump (f : ContDiffBump c) (h : f.rOut < c) : Good f := by
  refine ⟨f.contDiff, f.hasCompactSupport, ?_, fun _ => f.nonneg, ?_⟩
  · rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    exact fun _ hx => lt_of_lt_of_le (sub_pos.mpr h) hx.1
  intro hz
  have hone : (f:ℝ → ℝ) c = 1 :=
    f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  rw [hz, Pi.zero_apply] at hone
  exact zero_ne_one hone

private theorem box_integrable (l r : ℝ) :
    Integrable ((Icc l r).indicator (1 : ℝ → ℝ)) := by
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (isCompact_Icc.measure_lt_top.ne)

private theorem box_mass {r : ℝ} (c : ℝ) (hr : 0 ≤ r) :
    (∫ x : ℝ, (Icc (c-r) (c+r)).indicator 1 x) = 2*r := by
  rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith : 0 ≤ c+r-(c-r))]
  ring

theorem bump_mass (f : ContDiffBump c) :
    2*f.rIn ≤ (∫ x : ℝ, f x) ∧ (∫ x : ℝ, f x) ≤ 2*f.rOut := by
  have hi : Integrable (f : ℝ → ℝ) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have ho := lt_trans f.rIn_pos f.rIn_lt_rOut
  constructor
  · rw [← box_mass c f.rIn_pos.le]
    apply integral_mono (box_integrable _ _) hi
    intro x
    by_cases hx : x ∈ Icc (c-f.rIn) (c+f.rIn)
    · rw [indicator_of_mem hx, f.one_of_mem_closedBall (by rwa [Real.closedBall_eq_Icc])]
      exact le_rfl
    rw [indicator_of_notMem hx]
    exact f.nonneg
  rw [← box_mass c ho.le]
  apply integral_mono hi (box_integrable _ _)
  intro x
  by_cases hx : x ∈ Icc (c-f.rOut) (c+f.rOut)
  · rw [indicator_of_mem hx]
    exact f.le_one
  have hd : f.rOut ≤ dist x c := le_of_not_ge fun h => hx (by
    rw [← Real.closedBall_eq_Icc]
    exact Metric.mem_closedBall.mpr h)
  rw [indicator_of_notMem hx, f.zero_of_le_dist hd]

end
end GrossCrossings.Directional.SharpWindow
