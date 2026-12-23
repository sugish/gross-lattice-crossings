import GrossCrossings.Directional.SignFiberGateArea
import GrossCrossings.Directional.SignFiberGateLayer
import GrossCrossings.Directional.SignFiberGateCutSum
import GrossCrossings.Directional.SignFiberGateParameters
import GrossCrossings.Directional.SignFiberGateApplication

/-!
# From the conditional primitive sample to a uniform error

The count includes all sign rows in the given pattern. Integrate the overlap
loss once and the single-row error once per row, then use the external
factorial to remove the dependence on the particular pattern.
-/

namespace GrossCrossings.Directional.SignFiberGateConditional

open Real MeasureTheory SignFiberPins SignFiberGateSplit SignFiberGateApplication
  SignFiberGateIntegral SignFiberGateNormalize SignFiberGateParameters
  SignFiberGateDecay SignFiberGateCutSum SignFiberGateRow SignFiberClipped
  SignFiberHaarPair

noncomputable section

theorem cut {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ)
    (J : Finset ι) (o : ↥Jᶜ) (hN : ∀ i, 3 ≤ N i)
    (hc : Pairwise (fun i j => (N i).Coprime (N j)))
    (ho : ∀ i, Odd (N i)) (hp : ∀ i, (N i).Prime)
    {x u a : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 2) (hu : 0 < u) (hu' : u^2 = x/(π*M (Fintype.card ι)))
    (hsep : u^2*4 < 1/2) {β t₁ t₂ : ℝ → ℝ}
    (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂)
    (ht : ∀ s, (2:ℕ) • (t₂ s : Circle) = 0)
    {n : ℕ} (hband : 2 ^ J.card ≤ 2 * n) (hn' : n ≤ 2 ^ J.card)
    (hJ : J.Nonempty) (hη : η J.card ≤ 1/4) (ha : 0 ≤ a) :
    let m := Fintype.card ι
    let k := J.card
    let τ := (n:ℝ)/2^k
    |Icut u (min 4 (a / τ)) (fun s => rowsMean N J o s (β s) u (t₁ s) (t₂ s) n) -
      A m k u / τ ^ 3 * F a| ≤ A m k u * (4 * rel m k (Δ m k) (η k) (η k)) := by
  intro m k τ
  let Z := min 4 (a/τ)
  have hZ : 0 ≤ Z := le_min (by norm_num) (div_nonneg ha (by unfold τ; positivity))
  have hZ' : Z ≤ 4 := min_le_left _ _
  have hn := (band hband hn').1
  have co : ∀ i, (N i).Coprime 2 := fun i => (Nat.coprime_two_left.mpr (ho i)).symm
  have hcap := (SignFiberGateOverlap.integral_bound N J o hc co hp
    hβ h₁ h₂ hu hZ (fun s _ => ht s) hn).trans
    (cap_normalized_four o hZ hZ' (card_compl_add J) hx' hu')
  refine SignFiberGateArea.normalize_area hx hx' hu' (by unfold Δ; positivity)
    (η_pos k).le (η_pos k).le ?_
  rw [← cast_pins J o]
  refine SignFiberGateCutSum.combine (pins o)
    (fun σ s => eventFreq N J σ s (β s) u (t₁ s) (t₂ s) n)
    (fun s => rowsMean N J o s (β s) u (t₁ s) (t₂ s) n) hu hZ
    (fun σ _ => SignFiberGateApplication.eventFreq_measurable N J σ u n
      hβ h₁ h₂) ?_
    (SignFiberGateOverlap.rowsMean_measurable N J o hβ h₁ h₂ u n)
    (fun s => SignFiberGateLayer.rows_bound N J o s (β s) u (t₁ s) (t₂ s) n) hcap ?_
  · intro σ _ s
    obtain ⟨hl,hr⟩ := eventFreq_mem N J σ s (β s) u (t₁ s) (t₂ s) n
    exact (abs_of_nonneg hl).le.trans hr
  · intro σ _
    have h := SignFiberGateApplication.four_cut N J σ hN hc hu
      hβ h₁ h₂ hband hn' hJ
      (η_pos J.card) hη hsep ha
    dsimp only at h
    rw [envelope_div] at h
    refine h.trans (add_le_add_left ?_ _)
    unfold error
    have := η_pos J.card
    gcongr
    exact decay N J hN hc

end
end GrossCrossings.Directional.SignFiberGateConditional
