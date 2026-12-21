import ExplicitInput

/-!
# Vanishing of the truncated formula's remainder at a fixed dilation

The explicit-formula hypothesis is used for each character separately.
At x = d exp(u), T = exp(u), the bound is a quadratic polynomial in u.
No estimate uniform in d or in an infinite family of moduli is needed.
-/

noncomputable section
namespace ExplicitInput

open GrossTail24 Filter Topology

private theorem pow_decay (n : ℕ) :
    Tendsto (fun u : ℝ => u ^ n * Real.exp (-u/2)) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1/2)
    (by norm_num)).congr' ?_
  filter_upwards with u
  rw [Real.rpow_natCast, show -(1/2 : ℝ) * u = -u/2 by ring]

/-- Decay of the bound itself at the common zero cutoff. -/
theorem bound_decay (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun u : ℝ => Real.exp (-u/2) * bound (d * Real.exp u) (Real.exp u))
      atTop (𝓝 0) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let D := Real.log 24 + Real.log d
  let A := 1 + Real.log d + d * D^2
  let B := 1 + 4 * d * D
  let E : ℝ := 4 * d
  have h := (((pow_decay 0).const_mul A).add ((pow_decay 1).const_mul B)).add
    ((pow_decay 2).const_mul E)
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards with u
  have he := (Real.exp_pos u).ne'
  rw [bound, mul_div_cancel_right₀ _ he,
    Real.log_mul (by positivity : (24:ℝ) * (d * Real.exp u) ≠ 0) he,
    Real.log_mul (by norm_num : (24:ℝ) ≠ 0) (by positivity : (d : ℝ) * Real.exp u ≠ 0),
    Real.log_mul hd'.ne' he, Real.log_exp]
  unfold A B D E
  ring

theorem character_decay (h : Lemma4) (χ : Char24) (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun u : ℝ => (Real.exp (-u/2) : ℂ) * err χ (d * Real.exp u) (Real.exp u))
      atTop (𝓝 0) := by
  obtain ⟨C, _, H⟩ := h χ
  have hb := (bound_decay d hd).const_mul C
  rw [mul_zero] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ))] with u hu
  have hx : 2 ≤ d * Real.exp u :=
    hu.trans (le_mul_of_one_le_left (Real.exp_pos u).le (by exact_mod_cast hd))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (H _ _ hx hu) (Real.exp_pos _).le

theorem decay (h : Lemma4) (a d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun u : ℝ => (Real.exp (-u/2) : ℂ) *
      ave a (fun χ => err χ ((d:ℝ)*Real.exp u) (Real.exp u))) atTop (𝓝 0) := by
  have hl := (tendsto_finsetSum Finset.univ fun (χ : Char24) _ =>
    (character_decay h χ d hd).const_mul (χ (a : ZMod 24)⁻¹)).const_mul (8 : ℂ)⁻¹
  simp only [mul_zero, Finset.sum_const_zero] at hl
  refine hl.congr' ?_
  filter_upwards with u
  change (8 : ℂ)⁻¹ * (∑ χ : Char24, χ (a : ZMod 24)⁻¹ *
    ((Real.exp (-u/2) : ℂ) * err χ (d * Real.exp u) (Real.exp u))) =
      (Real.exp (-u/2) : ℂ) * ave a (fun χ => err χ (d * Real.exp u) (Real.exp u))
  rw [ave, mul_left_comm (Real.exp (-u/2) : ℂ)]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun χ _ => mul_left_comm _ _ _

end ExplicitInput
end

#print axioms ExplicitInput.bound_decay
#print axioms ExplicitInput.character_decay
#print axioms ExplicitInput.decay
