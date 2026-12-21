import Mathlib

/-!
# Negligibility of the integrated Abel term in logarithmic coordinates

A bound on the second moment up to u suffices. The estimate holds
pointwise for every sufficiently large endpoint, with no assumption on
the oscillatory structure of f and no differentiation of f.
-/

noncomputable section
namespace AbelKernel

open MeasureTheory Filter
open scoped Topology

variable {a u D B C : ℝ} {f g : ℝ → ℝ}

/-- Cauchy–Schwarz with an upper bound B on the squared norm of g.
Integrate the inequality obtained by expanding the square of B*f - J*g,
where J is the integral of the product. -/
theorem intervalCS (hu : a ≤ u) (hf : IntervalIntegrable f volume a u)
    (hf2 : IntervalIntegrable (fun v => (f v)^2) volume a u)
    (hg : ContinuousOn g (Set.uIcc a u)) (hB : 0 < B)
    (hbound : (∫ v in a..u, (g v)^2) ≤ B) :
    (∫ v in a..u, f v * g v)^2 ≤ B * (∫ v in a..u, (f v)^2) := by
  let J := ∫ v in a..u, f v * g v
  have hi1 := hf2.const_mul (B^2)
  have hi2 : IntervalIntegrable (fun v => (g v)^2) volume a u :=
    (hg.pow 2).intervalIntegrable
  have hm : (∫ v in a..u, (2*B*J) * (f v * g v)) ≤
      ∫ v in a..u, B^2 * (f v)^2 + J^2 * (g v)^2 := by
    refine intervalIntegral.integral_mono_on hu ((hf.mul_continuousOn hg).const_mul _)
      (hi1.add (hi2.const_mul _)) ?_
    intro v _
    nlinarith only [sq_nonneg (B * f v - J * g v)]
  rw [intervalIntegral.integral_add hi1 (hi2.const_mul (J^2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hm
  change 2 * B * J * J ≤ _ at hm
  change J^2 ≤ _
  apply (mul_le_mul_iff_right₀ hB).mp
  nlinarith only [hm, mul_le_mul_of_nonneg_left hbound (sq_nonneg J)]

def kernel (D v : ℝ) := Real.exp (v/2) / (v + D)^2

lemma kernel_continuous (ha : 0 < a) (hu : a ≤ u) (hD : 0 ≤ D) :
    ContinuousOn (kernel D) (Set.uIcc a u) := by
  rw [Set.uIcc_of_le hu]
  intro v hv
  have hv' : 0 < v + D := by linarith [hv.1]
  unfold kernel
  fun_prop (disch := positivity)

/-- For v below the midpoint use the exponential cutoff. Above it,
the denominator gives the fourth power of the upper endpoint. -/
lemma kernel_majorant (ha : 0 < a) (hD : 0 ≤ D) {v : ℝ}
    (hv : v ∈ Set.Icc a u) :
    (kernel D v)^2 ≤ Real.exp (u/2) / a^4 + 16 / u^4 * Real.exp v := by
  have hu : 0 < u := by linarith [hv.1,hv.2]
  have hv' : 0 < v + D := by linarith [hv.1]
  rw [kernel, div_pow, sq (Real.exp (v/2)), ← Real.exp_add,
      show v/2 + v/2 = v by ring, ← pow_mul, show 2 * 2 = (4:ℕ) by decide]
  rcases le_total v (u/2) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact div_le_div₀ (by positivity) (Real.exp_le_exp.mpr h) (by positivity)
      (pow_le_pow_left₀ ha.le (by linarith [hv.1]) _)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ Real.exp v / (u/2)^4 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by field_simp; norm_num

lemma eventual_first_half (ha : 0 < a) :
    ∀ᶠ u : ℝ in atTop, u * (Real.exp (u/2) / a^4) ≤ Real.exp u / u^4 := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((5 : ℕ) : ℝ) (1/2) (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ), h.eventually (gt_mem_nhds
    (show 0 < a^4 by positivity))] with u hu hx
  rw [Real.rpow_natCast, show -(1/2:ℝ) * u = -(u/2) by ring, Real.exp_neg,
    ← div_eq_mul_inv] at hx
  have hm := (div_lt_iff₀ (Real.exp_pos _)).mp hx
  have he : Real.exp u = Real.exp (u/2) * Real.exp (u/2) := by
    rw [← Real.exp_add, add_halves]
  rw [he]
  have hp := Real.exp_pos (u/2)
  field_simp
  nlinarith only [hm]

theorem kernel_sq_bound (ha : 0 < a) (hD : 0 ≤ D) :
    ∀ᶠ u : ℝ in atTop, (∫ v in a..u, (kernel D v)^2) ≤ 17 * Real.exp u / u^4 := by
  filter_upwards [eventually_ge_atTop a, eventual_first_half ha] with u hu hfirst
  have hu' := ha.trans_le hu
  have h1 : IntervalIntegrable (fun _ : ℝ => Real.exp (u/2) / a^4) volume a u :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun v => 16 / u^4 * Real.exp v) volume a u :=
    (Real.continuous_exp.intervalIntegrable a u).const_mul _
  calc
    _ ≤ ∫ v in a..u, Real.exp (u/2) / a^4 + 16 / u^4 * Real.exp v :=
      intervalIntegral.integral_mono_on hu
        ((kernel_continuous ha hu hD).pow 2).intervalIntegrable (h1.add h2)
        (fun _ hv => kernel_majorant ha hD hv)
    _ = (u-a) * (Real.exp (u/2) / a^4) + 16 / u^4 * (Real.exp u - Real.exp a) := by
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
        smul_eq_mul, intervalIntegral.integral_const_mul, integral_exp]
    _ ≤ Real.exp u / u^4 + 16 / u^4 * Real.exp u := by
      exact add_le_add ((mul_le_mul_of_nonneg_right (sub_le_self _ ha.le)
        (by positivity)).trans hfirst) (mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.exp_pos a).le) (by positivity))
    _ = _ := by ring

theorem normalized_sq_bound (ha : 0 < a) (hD : 0 ≤ D)
    (hf : ∀ u, a ≤ u → IntervalIntegrable f volume a u)
    (hf2 : ∀ u, a ≤ u → IntervalIntegrable (fun v => (f v)^2) volume a u)
    (havg : ∀ᶠ u : ℝ in atTop, (∫ v in a..u, (f v)^2) ≤ C*u) :
    ∀ᶠ u : ℝ in atTop,
      (u * Real.exp (-u/2) * (∫ v in a..u, f v * kernel D v))^2 ≤ 17*C/u := by
  filter_upwards [eventually_ge_atTop a, kernel_sq_bound ha hD, havg] with u hu hg hF
  have hu' := ha.trans_le hu
  have hp : 0 < 17 * Real.exp u / u^4 := by positivity
  have hi := intervalCS hu (hf u hu) (hf2 u hu) (kernel_continuous ha hu hD) hp hg
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (hi.trans
    (mul_le_mul_of_nonneg_left hF hp.le)) (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, sq (Real.exp (-u/2)), ← Real.exp_add,
    show -u/2 + -u/2 = -u by ring, Real.exp_neg]
  have he := Real.exp_pos u
  field_simp

theorem decay_from (ha : 0 < a) (hD : 0 ≤ D)
    (hf : ∀ u, a ≤ u → IntervalIntegrable f volume a u)
    (hf2 : ∀ u, a ≤ u → IntervalIntegrable (fun v => (f v)^2) volume a u)
    (havg : ∀ᶠ u : ℝ in atTop, (∫ v in a..u, (f v)^2) ≤ C*u) :
    Tendsto (fun u : ℝ => u * Real.exp (-u/2) *
      (∫ v in a..u, f v * (Real.exp (v/2) / (v+D)^2))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (17*C/ε^2),
    normalized_sq_bound ha hD hf hf2 havg] with u hu hU hb
  rw [Real.dist_eq, sub_zero]
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  rw [sq_abs]
  exact hb.trans_lt ((div_lt_iff₀ hu).mpr
    (by rw [mul_comm (ε^2) u]; exact (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hU))

/-- Specialization to the starting point in the Gross tail problem. -/
theorem decay (hD : 0 ≤ D)
    (hf : ∀ u, Real.log 21 ≤ u → IntervalIntegrable f volume (Real.log 21) u)
    (hf2 : ∀ u, Real.log 21 ≤ u → IntervalIntegrable (fun v => (f v)^2) volume (Real.log 21) u)
    (havg : ∀ᶠ u : ℝ in atTop, (∫ v in Real.log 21..u, (f v)^2) ≤ C*u) :
    Tendsto (fun u : ℝ => u * Real.exp (-u/2) *
      (∫ v in Real.log 21..u, f v * (Real.exp (v/2) / (v+D)^2))) atTop (𝓝 0) :=
  decay_from (Real.log_pos (by norm_num : (1:ℝ) < 21)) hD hf hf2 havg

end AbelKernel
end

#print axioms AbelKernel.intervalCS
#print axioms AbelKernel.kernel_continuous
#print axioms AbelKernel.kernel_majorant
#print axioms AbelKernel.eventual_first_half
#print axioms AbelKernel.kernel_sq_bound
#print axioms AbelKernel.normalized_sq_bound
#print axioms AbelKernel.decay_from
#print axioms AbelKernel.decay
