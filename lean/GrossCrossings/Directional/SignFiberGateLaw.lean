import GrossCrossings.Directional.SignFiberGateFixed
import GrossCrossings.Directional.SignFiberGateExponential
import GrossCrossings.Directional.SignFiberGateUniform
import GrossCrossings.Directional.SignFiberGateCDF

/-!
# Restricted ordinary tails on the odd-prime grid

The probability is written as the cusp integral of the exact, unweighted
primitive grid. A path may depend measurably on shortest length. The cutoff
in the length integral and the restriction to exactly k free signs are both
part of the statistic. No input concerning the other strata is required.
-/

namespace GrossCrossings.Directional.SignFiberGateLaw

open Real MeasureTheory Filter SignFiberGateNormalize SignFiberGateScale
  SignFiberDyadicBand SignFiberGateSplit SignFiberGateCutSum SignFiberClipped
  SignFiberHaarPair SignFiberPrime

noncomputable section

def test {m : ℕ} (i : Fin m) (k n : ℕ) (u : ℝ) (β t₁ t₂ : ℝ → ℝ) (Z : ℝ) : ℝ :=
  Icut u Z (fun s => layer (O m) i s (β s) u (t₁ s) (t₂ s) n k)

def err (δ : ℝ) (m : ℕ) := 4 * exp (-(δ/512)*(m:ℝ))

theorem err_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, err δ m ≤ 1/2 := by
  have h : Tendsto (fun m : ℕ => exp (δ/512 * m)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  filter_upwards [h.eventually_ge_atTop 8] with m hm
  unfold err
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

theorem rescale {P B τ E G : ℝ} (hB : 0 < B) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hp : |P - B / τ^3 * G| ≤ B * E) :
    |P / (B / τ^3) - G| ≤ E := by
  have hb : 0 < B / τ^3 := by positivity
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hp) hB
  rw [div_sub' hb.ne', abs_div, abs_of_pos hb, div_le_iff₀ hb]
  refine hp.trans ?_
  rw [mul_comm E]
  exact mul_le_mul_of_nonneg_right (le_div_self hB.le (by positivity)
    (pow_le_one₀ ht.le ht')) hE

/-- Restricted formula (5), with an absolute error on the normalized scale
and a positive denominator for conditioning on the restricted event. -/
theorem restricted {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (k n : ℕ), δ * (m:ℝ) ≤ k → (k:ℝ) ≤ (1-δ)*m →
    2^k ≤ 2*n → n ≤ 2^k → ∀ (x u : ℝ), 1/2 ≤ x → x ≤ 2 → 0 < u →
    u^2 = x / (π*M m) → ∀ (i : Fin m) (β t₁ t₂ : ℝ → ℝ),
    Measurable β → Measurable t₁ → Measurable t₂ →
    (∀ s, (2:ℕ) • (t₁ s : Circle) = 0) → (∀ s, (2:ℕ) • (t₂ s : Circle) = 0) →
    let τ := (n:ℝ)/2^k
    let L := x^2 * level m k / τ^3
    let P := test i k n u β t₁ t₂
    4*u ≤ 1 ∧ 0 < P 4 ∧ |P 4 / L - 1| ≤ err δ m ∧
    ∀ a : ℝ, 0 ≤ a → |P (min 4 (a/τ)) / L - F a| ≤ err δ m ∧
      |P (min 4 (a/τ)) / P 4 - F a| ≤ 4 * err δ m := by
  obtain ⟨N₀, hN⟩ := SignFiberGateExponential.uniform hδ
  filter_upwards [eventually_ge_atTop N₀, SignFiberGateUniform.conditions hδ,
    SignFiberGateUniform.cusp, err_small hδ] with m hm hcond hc he
  intro k n hl hr hn hn' x u hx hx' hu hu' i β t₁ t₂ hβ h₁ h₂ ht₁ ht₂ τ L P
  obtain ⟨hk,hkm,hs,hη⟩ := hcond k hl hr x u hx hx' hu hu'
  obtain ⟨_,hlow,hup⟩ := SignFiberGateApplication.band hn hn'
  have ht : 0 < τ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hlow
  have hx0 : 0 < x := by linarith
  have hb : 0 < x^2 * level m k := mul_pos (by positivity) (level_pos hkm.le)
  have hL : 0 < L := div_pos hb (by positivity)
  have her : 4 * loss m k ≤ err δ m :=
    mul_le_mul_of_nonneg_left (hN m hm k hl hr) (by norm_num)
  have h4 : |P 4 / L - 1| ≤ err δ m := by
    refine le_trans (rescale hb ht hup ?_) her
    rw [mul_one]
    exact SignFiberGateFixed.four i hk hkm hx hx' hu hu' hs hβ h₁ h₂ ht₁ ht₂ hn hn' hη
  have hp := SignFiberGateCDF.denominator_pos he h4
  refine ⟨hc x u hx' hu', (div_pos_iff_of_pos_right hL).mp hp, h4, ?_⟩
  intro a ha
  have hcut : |P (min 4 (a/τ)) / L - F a| ≤ err δ m :=
    (rescale hb ht hup (SignFiberGateFixed.cut i hk hkm hx hx' hu hu' hs hβ h₁ h₂
      ht₁ ht₂ hn hn' hη ha)).trans her
  exact ⟨hcut, SignFiberGateCDF.conditional_scaled ha hL (by unfold err; positivity)
    he hcut h4⟩

end
end GrossCrossings.Directional.SignFiberGateLaw
