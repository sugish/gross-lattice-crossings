import GrossCrossings.Directional.SignFiberGateRandom

/-!
# Averaging a cusp estimate over auxiliary randomness

The normalization and error are deterministic for each choice of m,k,n,x.
The random path is common to all labels. It is chosen before the primitive
sample and may depend on the shortest length.
-/

namespace GrossCrossings.Directional.SignFiberGateMixture

open Real MeasureTheory Filter SignFiberGateLaw SignFiberGateNormalize
  SignFiberDyadicBand SignFiberClipped SignFiberHaarPair

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem average {p : Ω → ℝ} {L c e : ℝ} (hi : Integrable p μ)
    (h : ∀ w, |p w/L - c| ≤ e) :
    |(∫ w, p w ∂μ)/L - c| ≤ e := by
  have he : ∀ᵐ w ∂μ, ‖p w/L - c‖ ≤ e :=
    ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact h w
  have hh := norm_integral_le_of_norm_le_const he
  rw [integral_sub (hi.div_const L) (integrable_const _), integral_div, Real.norm_eq_abs] at hh
  simpa using hh

/-- The signal is measured relative to L even if F vanishes. -/
theorem mixture {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (k n : ℕ), δ * (m:ℝ) ≤ k → (k:ℝ) ≤ (1-δ)*m →
    2^k ≤ 2*n → n ≤ 2^k → ∀ (x u : ℝ), 1/2 ≤ x → x ≤ 2 → 0 < u →
    u^2 = x / (π*M m) → ∀ (i : Fin m) (β t₁ t₂ : ℝ → Ω → ℝ),
    Measurable (Function.uncurry β) → Measurable (Function.uncurry t₁) →
    Measurable (Function.uncurry t₂) →
    (∀ s w, (2:ℕ) • (t₁ s w : Circle) = 0) → (∀ s w, (2:ℕ) • (t₂ s w : Circle) = 0) →
    let τ := (n:ℝ)/2^k
    let L := x^2 * level m k / τ^3
    let P := fun Z => SignFiberGateCutSum.Icut u Z
      (fun s => ∫ w, SignFiberGateSplit.layer (SignFiberPrime.O m) i s
        (β s w) u (t₁ s w) (t₂ s w) n k ∂μ)
    4*u ≤ 1 ∧ 0 < P 4 ∧ |P 4 / L - 1| ≤ err δ m ∧
    ∀ a : ℝ, 0 ≤ a → |P (min 4 (a/τ)) / L - F a| ≤ err δ m ∧
      |P (min 4 (a/τ)) / P 4 - F a| ≤ 4 * err δ m := by
  filter_upwards [restricted hδ, err_small hδ, SignFiberGateUniform.conditions hδ,
    SignFiberGateUniform.cusp] with m h he hcond hc
  intro k n hl hr hn hn' x u hx hx' hu hu' i β t₁ t₂ hβ h₁ h₂ ht₁ ht₂ τ L P
  have hk := (hcond k hl hr x u hx hx' hu hu').2.1
  have ht : 0 < τ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (SignFiberGateApplication.band hn hn').2.1
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := div_pos (mul_pos (by positivity) (level_pos hk.le)) (by positivity)
  have hw (w : Ω) := h k n hl hr hn hn' x u hx hx' hu hu' i
    (fun s => β s w) (fun s => t₁ s w) (fun s => t₂ s w)
    (hβ.comp (measurable_id.prodMk measurable_const))
    (h₁.comp (measurable_id.prodMk measurable_const))
    (h₂.comp (measurable_id.prodMk measurable_const))
    (fun s => ht₁ s w) (fun s => ht₂ s w)
  have h4 : |P 4 / L - 1| ≤ err δ m := by
    unfold P
    rw [SignFiberGateRandom.test_swap i k n u 4 hβ h₁ h₂ μ]
    exact average μ (SignFiberGateRandom.test_integrable i k n u 4 hβ h₁ h₂ μ)
      (fun w => (hw w).2.2.1)
  have hpos := SignFiberGateCDF.denominator_pos he h4
  refine ⟨hc x u hx' hu', (div_pos_iff_of_pos_right hL).mp hpos, h4, ?_⟩
  intro a ha
  have hcut : |P (min 4 (a/τ)) / L - F a| ≤ err δ m := by
    unfold P
    rw [SignFiberGateRandom.test_swap i k n u _ hβ h₁ h₂ μ]
    exact average μ (SignFiberGateRandom.test_integrable i k n u _ hβ h₁ h₂ μ)
      (fun w => ((hw w).2.2.2 a ha).1)
  exact ⟨hcut, SignFiberGateCDF.conditional_scaled ha hL (by unfold err; positivity)
    he hcut h4⟩

end
end GrossCrossings.Directional.SignFiberGateMixture
