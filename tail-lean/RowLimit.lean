import WeightedExpansion
import MeanFromApprox
import AbelKernel
import LogSubstitution

/-!
# The Abel correction vanishes from a bounded mean-square approximation

The lower limit 2 of the original integral is retained via a fixed
initial segment ending at d exp(log 21). The remainder follows from the
mean-square bound and the square-integrable Abel kernel on each interval.
-/

noncomputable section
namespace RowLimit

open MeasureTheory Filter Topology PrimeTransfer LogSubstitution

private theorem initial_segment (K : ℝ) :
    Tendsto (fun u : ℝ => u * Real.exp (-u/2) * K) atTop (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u * Real.exp (-u/2)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).congr' ?_
    filter_upwards with u
    rw [Real.rpow_one, show -(1/2:ℝ) * u = -u/2 by ring]
  simpa only [zero_mul] using h.mul_const K

theorem of_approx {a d : ℕ} {P : ℝ → ℂ} (hd : 1 ≤ d)
    (hp : UniformFourier.BoundedMean P (Real.log 21))
    (he : Tendsto (fun u => (LogSubstitution.f a d u : ℂ) - P u) atTop (𝓝 0)) :
    WeightedExpansion.Row a d P := by
  refine ⟨he, ?_⟩
  have h0 : 0 < u0 := Real.log_pos (by norm_num)
  have hD : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hf : ∀ u : ℝ, u0 ≤ u → IntervalIntegrable (f a d) volume u0 u :=
    fun u _ => f_intervalIntegrable a d u0 u
  have hf2 : ∀ u : ℝ, u0 ≤ u → IntervalIntegrable (fun v => (f a d v)^2) volume u0 u :=
    fun u _ => f_sq_intervalIntegrable a d u0 u
  obtain ⟨C, -, hC⟩ := UniformFourier.mean_from_approx hf hf2 hp he
  have H := (initial_segment
    (∫ t in (2:ℝ)..(d:ℝ)*Real.exp u0, psiDev a t / (t * Real.log t ^ 2))).add
    (AbelKernel.decay_from h0 hD hf hf2 hC)
  simp only [zero_add] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop u0] with u hu
  rw [substitution a d hd hu, mul_add]

#print axioms of_approx

end RowLimit
end
