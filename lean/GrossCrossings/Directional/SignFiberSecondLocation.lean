import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic displacement of the second fiber center

The score expansion is an input. Its error is measured before
exponentiation. No rate for the phase of the integer crossing is used.
-/

namespace GrossCrossings.Directional.SignFiberSecondLocation

open Filter Topology Real

variable {r : ℕ → ℕ} {κ D m μ Q : ℕ → ℝ} {θ A d : ℝ}

/-- The local slope must be accurate on a window of logarithmic width. -/
theorem log_limit (hθ : 0 < θ) (hκ : Tendsto κ atTop (𝓝 θ))
    (hsmall : Tendsto (fun n => (κ n - θ) * log (r n : ℝ)) atTop (𝓝 0))
    (hscore : Tendsto (fun n => log (D n) + κ n * (m n - μ n)) atTop (𝓝 0))
    (hpos : Tendsto (fun n => m n - (μ n - ((3/2) * log (r n : ℝ) - log A) / θ))
      atTop (𝓝 d)) :
    Tendsto (fun n => log (D n) - (3/2) * log (r n : ℝ)) atTop
      (𝓝 (-θ * d - log A)) := by
  have h := ((hscore.sub (hκ.mul hpos)).add
    (hsmall.mul_const ((3/2) / θ))).sub (hκ.mul_const (log A / θ))
  rw [zero_mul, add_zero, zero_sub, ← neg_mul, mul_div_cancel₀ _ hθ.ne'] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  field_simp
  ring

theorem D_limit (hr : Tendsto r atTop atTop) (hθ : 0 < θ) (hκ : Tendsto κ atTop (𝓝 θ))
    (hsmall : Tendsto (fun n => (κ n - θ) * log (r n : ℝ)) atTop (𝓝 0))
    (hA : 0 < A) (hD : ∀ᶠ n in atTop, 0 < D n)
    (hscore : Tendsto (fun n => log (D n) + κ n * (m n - μ n)) atTop (𝓝 0))
    (hpos : Tendsto (fun n => m n - (μ n - ((3/2) * log (r n : ℝ) - log A) / θ))
      atTop (𝓝 d)) :
    Tendsto (fun n => D n / ((r n : ℝ) * √(r n : ℝ))) atTop (𝓝 (exp (-θ * d) / A)) := by
  have h := (continuous_exp.tendsto _).comp (log_limit hθ hκ hsmall hscore hpos)
  rw [exp_sub, exp_log hA] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0), hD] with n hn hp
  have hr' : 0 < (r n : ℝ) := by exact_mod_cast hn
  have he : (3/2) * log (r n : ℝ) = log ((r n : ℝ) * √(r n : ℝ)) := by
    rw [log_mul hr'.ne' (by positivity), log_sqrt hr'.le]
    ring
  simp only [Function.comp_apply, he, exp_sub, exp_log hp, exp_log (by positivity :
    0 < (r n : ℝ) * √(r n : ℝ))]

theorem Q_limit (hr : Tendsto r atTop atTop) (hθ : 0 < θ) (hκ : Tendsto κ atTop (𝓝 θ))
    (hsmall : Tendsto (fun n => (κ n - θ) * log (r n : ℝ)) atTop (𝓝 0))
    (hA : 0 < A) (hD : ∀ᶠ n in atTop, 0 < D n)
    (hscore : Tendsto (fun n => log (D n) + κ n * (m n - μ n)) atTop (𝓝 0))
    (hpos : Tendsto (fun n => m n - (μ n - ((3/2) * log (r n : ℝ) - log A) / θ))
      atTop (𝓝 d))
    (hQ : ∀ᶠ n in atTop, Q n = ((r n : ℝ) - 3) / (r n : ℝ) * D n) :
    Tendsto (fun n => Q n / ((r n : ℝ) * √(r n : ℝ))) atTop (𝓝 (exp (-θ * d) / A)) := by
  have ht : Tendsto (fun n => (r n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have h := ((ht.const_div_atTop 3).const_sub 1).mul
    (D_limit hr hθ hκ hsmall hA hD hscore hpos)
  rw [sub_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hQ] with n hn he
  rw [he, sub_div, div_self hn.ne', mul_div_assoc]

end GrossCrossings.Directional.SignFiberSecondLocation
