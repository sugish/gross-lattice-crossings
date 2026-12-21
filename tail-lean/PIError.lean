import PITerms

/-!
# Decay of the primitive explicit formula at the common height

Put x = d exp(u) and T = exp(u). The sum over small zeros in the
primitive formula is fixed for each character. The remaining expression
is a quadratic polynomial in u. The primitive statement below works
for every nonzero level, including the conductor of the principal character.
-/

noncomputable section
namespace FromPI
open Filter Topology DirichletCharacter GrossTail24

private theorem monomial_decay (n : ℕ) :
    Tendsto (fun u : ℝ => u ^ n * Real.exp (-u/2)) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1/2)
    (by norm_num)).congr' ?_
  filter_upwards with u
  rw [Real.rpow_natCast, show -(1/2 : ℝ) * u = -u/2 by ring]

private def rhs (N : ℕ) (K x T : ℝ) : ℝ :=
  x * Real.log (N * x * T) ^ 2 / T + Real.log (N * x) + K

private theorem rhs_decay (N : ℕ) [NeZero N] (K : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun u : ℝ => Real.exp (-u/2) * rhs N K (d * Real.exp u) (Real.exp u))
      atTop (𝓝 0) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  let D := Real.log N + Real.log d
  let A := d * D^2 + D + K
  let B := 4 * d * D + 1
  let E : ℝ := 4 * d
  have h := (((monomial_decay 0).const_mul A).add
    ((monomial_decay 1).const_mul B)).add ((monomial_decay 2).const_mul E)
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards with u
  have he := (Real.exp_pos u).ne'
  have hdv (w : ℝ) : d * Real.exp u * w / Real.exp u = d * w := by
    rw [mul_right_comm, mul_div_cancel_right₀ _ he]
  rw [rhs, hdv, Real.log_mul (by positivity : (N : ℝ) * (d * Real.exp u) ≠ 0) he,
    Real.log_mul hn.ne' (by positivity : (d : ℝ) * Real.exp u ≠ 0),
    Real.log_mul hdp.ne' he, Real.log_exp]
  unfold A B E D
  ring

theorem primitive_error (h : PI.ExplicitFormula) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (d : ℕ) (hd : 1 ≤ d) :
    negligible (fun x T => PI.psi0 χ x + ∑ᶠ z ∈ PI.ZerosBelow χ T,
      (analyticOrderNatAt (LFunction χ) z : ℂ) * ((x : ℂ) ^ z / z)) d := by
  obtain ⟨C, _, hC⟩ := h
  let K : ℝ := ∑ᶠ z ∈ PI.ZerosBelow χ 1,
    (analyticOrderNatAt (LFunction χ) z : ℝ) / ‖z‖
  have hb := (rhs_decay N K d hd).const_mul C
  rw [mul_zero] at hb
  unfold negligible
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2:ℝ))] with u hu
  have hx : Real.exp u ≤ d * Real.exp u :=
    le_mul_of_one_le_left (Real.exp_pos u).le (by exact_mod_cast hd)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC N χ hχ _ _ hu hx).2 (Real.exp_pos _).le

theorem main_error (h : PI.ExplicitFormula) (χ : Char24) (d : ℕ) (hd : 1 ≤ d) :
    negligible (fun x T => base χ x + psum χ x T) d := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact primitive_error h χ.primitiveCharacter χ.primitiveCharacter_isPrimitive d hd

end FromPI
end

#print axioms FromPI.primitive_error
#print axioms FromPI.main_error
