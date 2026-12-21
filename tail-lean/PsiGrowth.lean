import LogSubstitution

/-!
# Undo the logarithmic normalization in a pointwise row estimate

The approximant can be complex. Only a quadratic growth bound and an
additive error tending to zero in the logarithmic variable are needed.
-/

noncomputable section
namespace PsiGrowth

open Filter Topology Asymptotics PrimeTransfer LogSubstitution

private lemma recover (a : ℕ) {y : ℝ} (hy : 0 < y) :
    psiDev a y = Real.sqrt y * f a 1 (Real.log y) := by
  have hs : Real.sqrt y = Real.exp (Real.log y / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
    ring_nf
  rw [f, Nat.cast_one, one_mul, Real.exp_log hy, hs, ← mul_assoc,
    ← Real.exp_add, show Real.log y / 2 + -Real.log y / 2 = 0 by ring,
    Real.exp_zero, one_mul]

theorem psi {P : ℝ → ℂ} (a : ℕ) (hp : P =O[atTop] (fun u : ℝ => u^2))
    (he : Tendsto (fun u => (LogSubstitution.f a 1 u : ℂ) - P u) atTop (𝓝 0)) :
    PrimeTransfer.psiDev a =O[atTop] (fun y => Real.sqrt y * Real.log y ^ 2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hp
  have hsmall : ∀ᶠ u in atTop, ‖(f a 1 u : ℂ) - P u‖ < 1 := by
    simpa only [norm_zero] using he.norm.eventually
      (gt_mem_nhds (show ‖(0:ℂ)‖ < 1 by norm_num))
  have hrow : ∀ᶠ u : ℝ in atTop, ‖f a 1 u‖ ≤ (C + 1) * u^2 := by
    filter_upwards [hC, hsmall, eventually_ge_atTop (1:ℝ)] with u hu hs h1
    have hpow : 1 ≤ u^2 := one_le_pow₀ h1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hu
    calc
      _ = ‖(f a 1 u : ℂ) - P u + P u‖ := by rw [sub_add_cancel, Complex.norm_real]
      _ ≤ ‖(f a 1 u : ℂ) - P u‖ + ‖P u‖ := norm_add_le _ _
      _ ≤ (C + 1) * u^2 := by linarith
  apply IsBigO.of_bound (C + 1)
  filter_upwards [Real.tendsto_log_atTop.eventually hrow, eventually_gt_atTop (0:ℝ)]
    with y hu hy
  rw [recover a hy, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    show ‖Real.sqrt y * Real.log y ^ 2‖ = Real.sqrt y * Real.log y ^ 2 by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]]
  exact (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg y)).trans_eq (by ring)

#print axioms psi

end PsiGrowth
end
