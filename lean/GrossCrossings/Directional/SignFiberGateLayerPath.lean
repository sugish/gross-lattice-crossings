import GrossCrossings.Directional.SignFiberGateLayerCut

/-!
# Conditional estimates along measurable paths

A uniform error for each atom of one free-sign layer costs its size
times the layer mass. The shear and the common shift may depend on
shortest length throughout the integration.
-/

namespace GrossCrossings.Directional.SignFiberGateLayerPath

open Real MeasureTheory Finset SignFiberGrid SignFiberTilt SignFiberHaarPair
  SignFiberGateSplit SignFiberGateLayerCut SignFiberGateCutSum

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem estimate (N : ι → ℕ) (hN : ∀ i, 0 < N i) (i : ι)
    {β t₁ t₂ : ℝ → ℝ} (u Z : ℝ) (hβ : Measurable β) (hm₁ : Measurable t₁)
    (hm₂ : Measurable t₂) (h₁ : ∀ s, (2 : ℕ) • (t₁ s : Circle) = 0)
    (h₂ : ∀ s, (2 : ℕ) • (t₂ s : Circle) = 0)
    (n k : ℕ) (hk : k < Fintype.card ι) {B c e : ℝ}
    (hm : (∑ J : Layer ι k, mass univ (probability N) J.val) = B)
    (he : ∀ J : Layer ι k,
      |Icut u Z (fun s => rowsMean N J.val (pin hk J) s (β s) u (t₁ s) (t₂ s) n) - c| ≤ e) :
    |Icut u Z (fun s => layer N i s (β s) u (t₁ s) (t₂ s) n k) - B * c| ≤ B * e := by
  rw [moving N hN i u Z hβ hm₁ hm₂ h₁ h₂ n k (pin hk)]
  exact SignFiberGateSum.mixture univ
    (fun J : Layer ι k => mass univ (probability N) J.val)
    (fun J => Icut u Z (fun s => rowsMean N J.val (pin hk J) s (β s) u (t₁ s) (t₂ s) n))
    (fun J _ => weight_nonneg N hN J.val) hm (fun J _ => he J)

end
end GrossCrossings.Directional.SignFiberGateLayerPath
