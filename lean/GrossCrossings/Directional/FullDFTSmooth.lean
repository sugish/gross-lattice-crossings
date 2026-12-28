import GrossCrossings.Directional.FullDFTDifference
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Uniform difference estimates for a smooth test

For each fixed order the constant is independent of both the base point
and the step. This applies with a varying scale and in either coordinate.
-/

namespace GrossCrossings.Directional.FullDFT

open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- Differentiation commutes with every iterate of a fixed difference. -/
theorem diff_fderiv (hf : Differentiable ℝ f) (t : E) (n : ℕ) (x : E) :
    HasFDerivAt ((fwdDiff t)^[n] f) (((fwdDiff t)^[n] (fderiv ℝ f)) x) x := by
  induction n generalizing x with
  | zero => exact (hf x).hasFDerivAt
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ht := (ih (x+t)).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const t)
    rw [show fwdDiff t ((fwdDiff t)^[n] f) =
      (fun x => ((fwdDiff t)^[n] f) (x+t)) - (fwdDiff t)^[n] f by
      ext y
      rfl]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq, fwdDiff] using
      ht.sub (ih x)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem uniform_test (hc : HasCompactSupport f) (hf : Continuous f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C := by
  have hk : IsCompact (tsupport f) := hc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun x => ?_⟩
  by_cases hx : f x = 0
  · rw [hx,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  exact (hC x (subset_tsupport f hx)).trans (le_max_right _ _)

/-- A smooth test with compact support satisfies the expected power saving
for every difference order and every step, including the zero step. -/
theorem smooth_differences (n : ℕ) (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t x : E, ‖((fwdDiff t)^[n] f) x‖ ≤ C * ‖t‖^n := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,hC,h⟩ := uniform_test hc hf.continuous
    exact ⟨C,hC,fun _ x => by simpa using h x⟩
  | succ n ih =>
    obtain ⟨hd,hs⟩ := contDiff_infty_iff_fderiv.mp hf
    obtain ⟨C,hC,h⟩ := ih (hc.fderiv ℝ) hs
    refine ⟨C,hC,fun t x => ?_⟩
    have hder := diff_fderiv hd t n
    have hm := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hder y).differentiableAt)
      (fun y _ => by rw [(hder y).fderiv]; exact h t y)
      (Set.mem_univ x) (Set.mem_univ (x+t))
    rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
    simpa only [add_sub_cancel_left, fwdDiff] using hm

end GrossCrossings.Directional.FullDFT
