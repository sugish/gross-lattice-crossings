import GrossCrossings.Directional.WindowAngle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The signed logarithmic change of partial correlation

We compute the derivative on the whole real line, including at zero,
and prove that the transform is a bijection onto the open unit interval
centered at zero. The derivative accounts for the reciprocal psi in the
weight on the new domain.
-/

namespace GrossCrossings.Directional.WindowAngle

open Real Filter Topology Set

noncomputable section

variable {h : ℝ}

def partialCos (h w : ℝ) : ℝ := √(2*h) * psi (h*w^2) * w

theorem partialCos_sq (hh : 0 ≤ h) (w : ℝ) :
    partialCos h w ^ 2 = 1 - exp (-(2 * (h*w^2))) := by
  rw [partialCos, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    ← psi_identity (mul_nonneg hh (sq_nonneg w))]
  ring

private theorem at_zero (hh : 0 ≤ h) :
    HasDerivAt (partialCos h) (√(2*h)) 0 := by
  have ha : Tendsto (fun w : ℝ => exp (-(h*w^2))) (𝓝[≠] 0) (𝓝 1) := by
    have hz : Tendsto (fun w : ℝ => w) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((hz.pow 2).const_mul h).neg.rexp
  have hp : Tendsto (fun w => psi (h*w^2)) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ha tendsto_const_nhds
      (fun w => (psi_bounds (mul_nonneg hh (sq_nonneg w))).1)
      (fun w => (psi_bounds (mul_nonneg hh (sq_nonneg w))).2)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have H := hp.const_mul (√(2*h))
  rw [mul_one] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  simp only [partialCos, zero_add, mul_zero, sub_zero, smul_eq_mul]
  field_simp

private theorem off_zero (hh : 0 < h) {w : ℝ} (hw : w ≠ 0) :
    DifferentiableAt ℝ (partialCos h) w := by
  have hp : 0 < 2 * (h * w^2) := by positivity
  have he : 0 < (1 - exp (-(2 * (h*w^2)))) / (2 * (h*w^2)) :=
    div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hp))) hp
  have hd : DifferentiableAt ℝ (fun t : ℝ =>
      (1 - exp (-(2 * (h*t^2)))) / (2 * (h*t^2))) w := by
    fun_prop (disch := exact hp.ne')
  have hd' := ((hd.sqrt he.ne').const_mul (√(2*h))).mul (differentiableAt_id (𝕜 := ℝ))
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hw] with t ht
  simp only [partialCos, psi, if_neg (mul_ne_zero hh.ne' (pow_ne_zero 2 ht)),
    Pi.mul_apply, id_eq]

/-- The signed transform has positive derivative also at the origin. -/
theorem partialCos_deriv (hh : 0 < h) (w : ℝ) :
    HasDerivAt (partialCos h) (√(2*h) * exp (-(2 * (h*w^2))) / psi (h*w^2)) w := by
  by_cases hw : w = 0
  · subst w
    simpa [psi] using at_zero hh.le
  have hd := (off_zero hh hw).hasDerivAt
  have he := hd.pow 2
  have hf : (partialCos h ^ 2) =
      (fun t => 1 - exp (-(2 * (h*t^2)))) := funext (partialCos_sq hh.le)
  rw [hf] at he
  have hg := (((((hasDerivAt_id' w).pow 2).const_mul h).const_mul 2).neg.exp).const_sub 1
  have hu := he.unique hg
  have hs : 0 < √(2*h) := by positivity
  have hp : 0 < psi (h*w^2) := psi_pos (mul_nonneg hh.le (sq_nonneg w))
  have hn : partialCos h w ≠ 0 := mul_ne_zero (mul_pos hs hp).ne' hw
  suffices hslope : √(2*h) * exp (-(2 * (h*w^2))) / psi (h*w^2) =
      deriv (partialCos h) w by rwa [hslope]
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) hn)
  norm_num [Pi.neg_apply, Pi.pow_apply] at hu
  rw [hu, partialCos]
  field_simp
  ring_nf
  exact Real.sq_sqrt (by positivity)

theorem partialCos_strict (hh : 0 < h) : StrictMono (partialCos h) := by
  apply strictMono_of_deriv_pos
  intro w
  rw [(partialCos_deriv hh w).deriv]
  exact div_pos (by positivity) (psi_pos (by positivity))

theorem partialCos_range (hh : 0 < h) : range (partialCos h) = Ioo (-1) 1 := by
  ext a
  constructor
  · rintro ⟨w, rfl⟩
    have he := partialCos_sq hh.le w
    have hp := exp_pos (-(2 * (h*w^2)))
    exact ⟨by nlinarith, by nlinarith⟩
  · intro ha
    have hs : 0 < 1 - a^2 := by nlinarith [ha.1, ha.2]
    have ht : 0 ≤ -Real.log (1 - a^2) / (2 * h) :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hs.le (by nlinarith [sq_nonneg a])))
        (by positivity)
    let w := √(-Real.log (1 - a^2) / (2 * h))
    have hu : partialCos h w ^ 2 = a ^ 2 := by
      have he : -(2 * (h*w^2)) = Real.log (1 - a^2) := by
        rw [show w ^ 2 = _ from Real.sq_sqrt ht]
        field_simp
      rw [partialCos_sq hh.le, he, exp_log hs]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with h₁ | h₂
    · exact ⟨w, h₁⟩
    · refine ⟨-w, ?_⟩
      rw [partialCos, neg_sq, mul_neg]
      exact neg_eq_iff_eq_neg.mpr h₂

open MeasureTheory

/-- The spherical density after imposing determinant one is
(1-a²)^(-(r+2)/2). This formula gives its exact transformed integral. -/
theorem partialCos_integral (hh : 0 < h) (r : ℝ) (g : ℝ → ℝ) :
    (∫ a in Ioo (-1:ℝ) 1, (1 - a^2) ^ (-(r + 2) / 2) * g a) =
      √(2*h) * ∫ w, factor r (h*w^2) * g (partialCos h w) := by
  have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := partialCos h) (f' := fun w => √(2*h) * exp (-(2 * (h*w^2))) / psi (h*w^2))
    MeasurableSet.univ (fun w _ => (partialCos_deriv hh w).hasDerivWithinAt)
    ((partialCos_strict hh).monotone.monotoneOn univ) (fun a => (1 - a^2) ^ (-(r + 2) / 2) * g a)
  rw [image_univ, partialCos_range hh, setIntegral_univ] at hsub
  rw [hsub, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [smul_eq_mul, partialCos_sq hh.le, sub_sub_cancel, Real.rpow_def_of_pos (exp_pos _),
    log_exp, factor]
  rw [show r * (h * w ^ 2) =
      -(2 * (h*w^2)) + -(2 * (h*w^2)) * (-(r+2)/2) by ring, exp_add]
  ring

end

end GrossCrossings.Directional.WindowAngle
