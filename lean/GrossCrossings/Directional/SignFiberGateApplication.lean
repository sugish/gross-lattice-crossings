import GrossCrossings.Directional.SignFiberGateRow
import GrossCrossings.Directional.SignFiberGateIntegral
import GrossCrossings.Directional.SignFiberGateMeasurable

/-!
# Integrated tail of one real sign row

The statistics here use the observed integer count on every primitive
tuple with pattern J. The comparison holds along any measurable path of
shears and translations. Its error is independent of the shape cutoff.
-/

namespace GrossCrossings.Directional.SignFiberGateApplication

open Real MeasureTheory SignFiberClipped SignFiberGateIntegral SignFiberGateRow
  SignFiberVerticalSection SignFiberVerticalPattern SignFiberHorizontalExp

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (N : ι → ℕ) (J : Finset ι) (σ : ↥Jᶜ → Bool)
  {β t₁ t₂ : ℝ → ℝ}

theorem eventFreq_measurable (u : ℝ) (n : ℕ) (hβ : Measurable β)
    (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) :
    Measurable (fun s => eventFreq N J σ s (β s) u (t₁ s) (t₂ s) n) :=
  SignFiberGateMeasurable.eventFreq_measurable N J σ u n hβ ht₁ ht₂

/-- The lower endpoint is also valid when treating a single fixed row. -/
theorem band {j n : ℕ} (hband : 2 ^ j ≤ 2 * n) (hn' : n ≤ 2 ^ j) :
    0 < n ∧ 1/2 ≤ (n : ℝ) / 2 ^ j ∧ (n : ℝ) / 2 ^ j ≤ 1 := by
  have ht : 0 < (2 : ℝ) ^ j := by positivity
  have hb : (2 : ℝ) ^ j ≤ 2 * n := by exact_mod_cast hband
  have hp : 0 < (2 : ℕ) ^ j := by positivity
  refine ⟨by omega, ?_, ?_⟩
  · rw [le_div_iff₀ ht]
    linarith only [hb]
  · exact (div_le_one ht).mpr (by exact_mod_cast hn')

variable (hN : ∀ i, 3 ≤ N i)
  (hc : Pairwise (fun i j => (N i).Coprime (N j)))
  {u Z : ℝ} (hu : 0 < u)
  (hβ : Measurable β) (ht₁ : Measurable t₁) (ht₂ : Measurable t₂)
  {n : ℕ} (hband : 2 ^ J.card ≤ 2 * n) (hn' : n ≤ 2 ^ J.card)
  (hJ : J.Nonempty) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4)

include hN hc hu hband hn' hJ hη hη' in
private theorem pointwise (β t₁ t₂ : ℝ → ℝ) (hsep : u ^ 2 * Z < 1/2) :
    let τ := (n : ℝ) / 2 ^ J.card
    let Δ := discrepancy (orders N Jᶜ)
    let ε := envelope 1 J.card / η
    ∀ s, 0 < s → s ≤ u * Z →
    2 * u * s * √(1 - (min 1 (τ + η) * s / u)^2 / 4) -
      (Δ + (2 * u * s + Δ) * ε) ≤ eventFreq N J σ s (β s) u (t₁ s) (t₂ s) n ∧
    eventFreq N J σ s (β s) u (t₁ s) (t₂ s) n ≤
      2 * u * s * √(1 - ((τ - η) * s / u)^2 / 4) + (Δ + (2 * u * s + Δ) * ε) := by
  obtain ⟨hn, hτ, _⟩ := band hband hn'
  intro τ Δ ε s hs hs'
  have hh : u * s < 1/2 := by
    rw [sq, mul_assoc] at hsep
    exact (mul_le_mul_of_nonneg_left hs' hu.le).trans_lt hsep
  exact event_bound N J σ hN hc hs hu hh (β s) (t₁ s) (t₂ s)
    hn hn' hJ hη (by linarith only [hη', hτ])

include hN hc hu hβ ht₁ ht₂ hband hn' hJ hη hη'

/-- Arbitrary upper limit in the separated range. -/
theorem estimate (hZ : 0 ≤ Z) (hsep : u ^ 2 * Z < 1/2) :
    let τ := (n : ℝ) / 2 ^ J.card
    let Δ := discrepancy (orders N Jᶜ)
    let ε := envelope 1 J.card / η
    |row u Z (fun s => eventFreq N J σ s (β s) u (t₁ s) (t₂ s) n) - main u Z τ| ≤
      error u Z Δ ε + 4608 * u ^ 4 * η := by
  obtain ⟨_, hτ, hτ'⟩ := band hband hn'
  exact SignFiberGateIntegral.estimate hu hZ hτ hτ' hη.le hη'
    (eventFreq_measurable N J σ u n hβ ht₁ ht₂)
    (fun s _ _ => eventFreq_mem N J σ s (β s) u (t₁ s) (t₂ s) n)
    (pointwise N J σ hN hc hu hband hn' hJ hη hη' β t₁ t₂ hsep)

/-- With cutoff four the main term has reached the entire cubic law. -/
theorem four (hsep : u ^ 2 * 4 < 1/2) :
    let τ := (n : ℝ) / 2 ^ J.card
    let Δ := discrepancy (orders N Jᶜ)
    let ε := envelope 1 J.card / η
    |row u 4 (fun s => eventFreq N J σ s (β s) u (t₁ s) (t₂ s) n) -
      6 * u ^ 4 / τ ^ 3| ≤ error u 4 Δ ε + 4608 * u ^ 4 * η := by
  obtain ⟨_, hτ, hτ'⟩ := band hband hn'
  exact SignFiberGateIntegral.four hu hτ hτ' hη.le hη'
    (eventFreq_measurable N J σ u n hβ ht₁ ht₂)
    (fun s _ _ => eventFreq_mem N J σ s (β s) u (t₁ s) (t₂ s) n)
    (pointwise N J σ hN hc hu hband hn' hJ hη hη' β t₁ t₂ hsep)

/-- Imposing the additional cut τ s/u ≤ a multiplies the main term by
F a and keeps exactly the same error bound for all nonnegative a. -/
theorem four_cut (hsep : u ^ 2 * 4 < 1/2) {a : ℝ} (ha : 0 ≤ a) :
    let τ := (n : ℝ) / 2 ^ J.card
    let Δ := discrepancy (orders N Jᶜ)
    let ε := envelope 1 J.card / η
    |row u (min 4 (a / τ)) (fun s => eventFreq N J σ s (β s) u (t₁ s) (t₂ s) n) -
      6 * u ^ 4 / τ ^ 3 * F a| ≤ error u 4 Δ ε + 4608 * u ^ 4 * η := by
  obtain ⟨_, hτ, hτ'⟩ := band hband hn'
  have hd : 0 ≤ discrepancy (orders N Jᶜ) := by unfold discrepancy; positivity
  exact SignFiberGateIntegral.four_cut hu hτ hτ' hη.le hη'
    (eventFreq_measurable N J σ u n hβ ht₁ ht₂)
    (fun s _ _ => eventFreq_mem N J σ s (β s) u (t₁ s) (t₂ s) n)
    (pointwise N J σ hN hc hu hband hn' hJ hη hη' β t₁ t₂ hsep)
    hd (div_nonneg (envelope_nonneg _ _) hη.le) ha

end
end GrossCrossings.Directional.SignFiberGateApplication
