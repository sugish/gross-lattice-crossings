import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Recovering a slice at a specified determinant

For a fixed column bound the signed cumulative volume, based at one,
lies below the cumulative volume of the cone on the determinant-one section.
They touch at one. Thus their derivatives agree at this particular level.
No assertion about conditioning on a null set is needed.
-/
namespace GrossCrossings.Directional.HaarTouch
open MeasureTheory Set Filter
open scoped Topology

noncomputable section

def lower (A y : ℝ) := -2 * Real.log (y / A)

def cumulative (g : ℝ → ℝ) (K A y : ℝ) :=
  K * ((∫ t in lower A y..lower A 1, g t) / 2)

theorem lower_one (A : ℝ) : lower A 1 = 2 * Real.log A := by
  rw [lower, one_div, Real.log_inv]
  ring

theorem derivative {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {A : ℝ} (hA : 1 < A) (K : ℝ) :
    HasDerivAt (cumulative g K A) (K * g (2 * Real.log A)) 1 := by
  have h : 0 < A := one_pos.trans hA
  have hm : lower A 1 ∈ Ioi (0:ℝ) := by
    rw [lower_one, mem_Ioi]
    exact mul_pos (by norm_num) (Real.log_pos hA)
  have hl : HasDerivAt (lower A) (-2) 1 := by
    have hd := (((hasDerivAt_id' (1:ℝ)).div_const A).log (by positivity : (1:ℝ)/A ≠ 0)).const_mul (-2)
    rw [div_self (by positivity : (1:ℝ)/A ≠ 0), mul_one] at hd
    exact hd
  have hi := intervalIntegral.integral_hasDerivAt_left
    (IntervalIntegrable.refl (f := g) (a := lower A 1) (μ := volume))
    (hg.stronglyMeasurableAtFilter isOpen_Ioi _ hm)
    (hg.continuousAt (isOpen_Ioi.mem_nhds hm))
  have hc := (((hi.comp (1:ℝ) hl).div_const 2).const_mul K)
  rw [show K * (-g (lower A 1) * -2 / 2) = K * g (2 * Real.log A) by rw [lower_one]; ring] at hc
  exact hc

theorem identify {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    {A K C : ℝ} (hA : 1 < A)
    (ht : ∀ᶠ y in 𝓝 (1:ℝ), cumulative g K A y ≤ ((y^n - 1) / n) * C) :
    C = K * g (2 * Real.log A) := by
  have hmax : IsLocalMax (fun y : ℝ => cumulative g K A y - ((y^n - 1) / n) * C) 1 := by
    filter_upwards [ht] with y hy
    change _ ≤ cumulative g K A 1 - (((1:ℝ)^n - 1) / n) * C
    have hz : cumulative g K A 1 = 0 := by simp [cumulative]
    simpa only [hz, one_pow, sub_self, zero_div, zero_mul, sub_zero] using sub_nonpos.mpr hy
  have hd : HasDerivAt (fun y : ℝ => ((y^n - 1) / n) * C) C 1 := by
    have h := ((((hasDerivAt_id' (1:ℝ)).pow n).sub_const 1).div_const n).mul_const C
    simpa [div_self (by positivity : (n:ℝ) ≠ 0)] using h
  exact (sub_eq_zero.mp (hmax.hasDerivAt_eq_zero ((derivative hg hA K).sub hd))).symm

end
end GrossCrossings.Directional.HaarTouch
