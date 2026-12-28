import GrossCrossings.Directional.TriangleOnset

/-!
# A fifth-order remainder for the triangular onset

The two differentiable functions below bound the normalized mass on
a right neighborhood of zero. Their values at zero agree. No higher
derivative of the integral with moving support is needed.
-/

noncomputable section

namespace GrossCrossings.Directional.TriangleOnset

open MeasureTheory Set Filter
open scoped Topology
open scoped Real Asymptotics

def lead : ℝ := Real.sqrt 3 * π / (riemannZeta 3).re

def factor (t : ℝ) : ℝ :=
  π / (2 * (riemannZeta 3).re) * (4/3 * Real.exp (2*t)) * (2 / Real.sqrt 3)

def lower (t : ℝ) : ℝ :=
  factor t * (1 / (24 * (2/3 + deficit t)^3)) * (2 / (1 + 2*t))^4

def upper (t : ℝ) : ℝ :=
  factor t * (1 / (24 * (2/3 - deficit t)^3 * (1 - deficit t)^2)) * 2^4

theorem lower_zero : lower 0 = lead := by
  have h3 : 0 < (riemannZeta 3).re := by
    simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
  simp only [lower, factor, deficit, lead, mul_zero, Real.exp_zero]
  norm_num
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem upper_zero : upper 0 = lead := by
  rw [← lower_zero]
  simp only [upper, lower, show deficit 0 = 0 by simp [deficit]]
  ring

theorem ratio_bounds {t : ℝ} (ht : 0 < t) :
    2 / (1 + 2*t) ≤ deficit t / t ∧ deficit t / t ≤ 2 := by
  have hm : Real.exp (-2*t) ≤ 1 / (1 + 2*t) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (2*t)])
  have hp : 0 < 1 + 2*t := by positivity
  rw [le_div_iff₀ hp] at hm
  rw [div_le_div_iff₀ hp ht, div_le_iff₀ ht, deficit]
  constructor
  · nlinarith
  · linarith [Real.add_one_le_exp (-2*t)]

theorem mass_bracket {t : ℝ} (ht : 0 < t) (hu : deficit t < 1/4) :
    lower t ≤ mass (radius t) / t^4 ∧ mass (radius t) / t^4 ≤ upper t := by
  have h3 : 0 < (riemannZeta 3).re := by
    simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1:ℝ) < 3)
  have hd := deficit_pos ht
  have h1 : 0 < 2/3 - deficit t := by linarith
  have h2 : 0 < 1 - deficit t := by linarith
  have hc : 0 < factor t := by unfold factor; positivity
  have hm : mass (radius t) / t^4 =
      factor t * (normalized (deficit t) / deficit t^4) * (deficit t / t)^4 := by
    rw [mass_eq]
    unfold factor
    field_simp
  have ⟨hl,hr⟩ := normalized_bounds hd hu
  have ⟨hlo,hup⟩ := ratio_bounds ht
  have hnorm : 0 ≤ normalized (deficit t) / deficit t^4 := le_trans (by positivity) hl
  rw [hm, lower, upper]
  constructor
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hl hc.le)
      (pow_le_pow_left₀ (by positivity) hlo 4) (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hr hc.le)
      (pow_le_pow_left₀ (by positivity) hup 4) (by positivity) (by positivity)

theorem linear_control {g : ℝ → ℝ} (h : DifferentiableAt ℝ g 0) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), |g t - g 0| ≤ C*t := by
  have he := hasDerivAt_iff_tendsto_slope_zero.mp h.hasDerivAt
  have hsub : Ioi (0:ℝ) ⊆ {(0:ℝ)}ᶜ := fun _ hx => (show (0:ℝ) < _ from hx).ne'
  have hi : Tendsto (fun t => (g t - g 0) / t) (𝓝[>] 0) (𝓝 (deriv g 0)) := by
    simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      he.mono_left (nhdsWithin_mono (0:ℝ) hsub)
  refine ⟨|deriv g 0| + 1, by positivity, ?_⟩
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), |(g t - g 0) / t| < |deriv g 0| + 1 :=
    hi.abs.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [self_mem_nhdsWithin, hs] with t ht h'
  change 0 < t at ht
  rw [abs_div, abs_of_pos ht, div_lt_iff₀ ht] at h'
  exact h'.le

theorem bracket_near :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      lower t ≤ mass (radius t) / t^4 ∧ mass (radius t) / t^4 ≤ upper t := by
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), deficit t < 1/4 :=
    deficit_tendsto.eventually (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))
  filter_upwards [self_mem_nhdsWithin, hu] with t ht h
  exact mass_bracket ht h

/-- A local quantitative form of the fourth-order law. -/
theorem error_bound :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      |mass (radius t) - lead*t^4| ≤ C*t^5 := by
  have hl : DifferentiableAt ℝ lower 0 := by
    unfold lower factor deficit
    fun_prop (disch := norm_num)
  have hu : DifferentiableAt ℝ upper 0 := by
    unfold upper factor deficit
    fun_prop (disch := norm_num)
  obtain ⟨A,ha,ha'⟩ := linear_control hl
  obtain ⟨B,hb,hb'⟩ := linear_control hu
  refine ⟨max A B, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ha', hb', bracket_near] with t ht h1 h2 h3
  change 0 < t at ht
  rw [lower_zero, abs_le] at h1
  rw [upper_zero, abs_le] at h2
  have h : |mass (radius t) / t^4 - lead| ≤ max A B * t := by
    rw [abs_le]
    constructor
    · linarith [h3.1, mul_le_mul_of_nonneg_right (le_max_left A B) ht.le]
    · linarith [h3.2, mul_le_mul_of_nonneg_right (le_max_right A B) ht.le]
  have h' := mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 4)
  have hmul (x : ℝ) : |x| * t^4 = |x*t^4| := by rw [abs_mul, abs_of_pos (pow_pos ht 4)]
  rw [hmul, sub_mul, div_mul_cancel₀ _ (by positivity : t^4 ≠ 0)] at h'
  rw [mul_assoc, ← pow_succ'] at h'
  exact h'

theorem fifth_order_error :
    (fun t => mass (radius t) - Real.sqrt 3 * π / (riemannZeta 3).re * t^4)
      =O[𝓝[>] 0] (fun t => t^5) := by
  obtain ⟨C, _, h⟩ := error_bound
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [self_mem_nhdsWithin, h] with t ht h'
  change 0 < t at ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht 5)]
  exact h'

end GrossCrossings.Directional.TriangleOnset

end
