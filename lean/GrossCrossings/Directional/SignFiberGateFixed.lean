import GrossCrossings.Directional.SignFiberGateLayerPath
import GrossCrossings.Directional.SignFiberGateConditional

/-!
# A fixed-layer bound for the actual odd-prime experiment

The probability includes all primitive inputs, not a conditional
experiment given a pattern or a cardinality. The only truncation here
is in shortest length. The estimate is uniform in the shape parameter,
measurable shear and common two-torsion translation paths.
-/

namespace GrossCrossings.Directional.SignFiberGateFixed

open Real Finset MeasureTheory SignFiberGateNormalize SignFiberGateDecay SignFiberGateSplit
  SignFiberGateCutSum SignFiberPrime SignFiberDyadicBand SignFiberClipped
  SignFiberHaarPair

noncomputable section

variable {m k n : ℕ}

theorem factor (k : ℕ) {x u : ℝ} (hu' : u ^ 2 = x / (π * M m)) :
    SignFiberDyadicTilt.b univ (N m) k * A m k u = x ^ 2 * level m k := by
  rw [SignFiberGateArea.A_area k hu', level, M]
  ring

/-- The actual joint probability up to shortest-length cutoff
min(4,a/τ) times u. The error is on the unconditioned layer scale. -/
theorem cut (i : Fin m) (hk : 0 < k) (hkm : k < m)
    {x u a : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 2) (hu : 0 < u) (hu' : u ^ 2 = x / (π * M m))
    (hsep : u ^ 2 * 4 < 1 / 2) {β t₁ t₂ : ℝ → ℝ}
    (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂)
    (ht₁ : ∀ s, (2 : ℕ) • (t₁ s : Circle) = 0) (ht₂ : ∀ s, (2 : ℕ) • (t₂ s : Circle) = 0)
    (hband : 2 ^ k ≤ 2 * n) (hn' : n ≤ 2 ^ k) (hη : η k ≤ 1 / 4) (ha : 0 ≤ a) :
    let τ := (n : ℝ) / 2 ^ k
    |Icut u (min 4 (a / τ)) (fun s => layer (O m) i s (β s) u (t₁ s) (t₂ s) n k) -
      x ^ 2 * level m k / τ ^ 3 * F a| ≤ x ^ 2 * level m k * (4 * rel m k (Δ m k) (η k) (η k)) := by
  intro τ
  have hp (j : Fin m) : (O m j).Prime := by
    rw [O_eq]
    exact q_prime 1 j.val
  have hk' : k < Fintype.card (Fin m) := by simpa using hkm
  have hnorm : u ^ 2 = x / (π * M (Fintype.card (Fin m))) := by simpa using hu'
  have hh := SignFiberGateLayerPath.estimate (O m) (fun j => (hp j).pos) i
    u (min 4 (a / τ)) hβ h₁ h₂ ht₁ ht₂ n k hk'
    (c := A m k u / τ ^ 3 * F a)
    (e := A m k u * (4 * rel m k (Δ m k) (η k) (η k)))
    (B := SignFiberDyadicTilt.b univ (N m) k)
    (SignFiberGateLayer.mass_prime 1 m k)
  have h := hh (by
    intro J
    have hj : J.val.card = k := (mem_powersetCard.mp J.property).2
    have h₀ := SignFiberGateConditional.cut (O m) J.val (pin hk' J)
      (orders_ge_three 1) (pairwise_orders 1 m) O_odd hp hx hx' hu hnorm hsep hβ h₁ h₂ ht₂
      (n := n) (by rwa [hj]) (by rwa [hj]) (card_pos.mp (by rwa [hj])) (by rwa [hj]) ha
    simpa only [Fintype.card_fin, hj] using h₀)
  rw [← mul_assoc, ← mul_div_assoc, factor k hu', ← mul_assoc, factor k hu'] at h
  exact h

/-- At four radii the shape factor has saturated throughout the band. -/
theorem four (i : Fin m) (hk : 0 < k) (hkm : k < m)
    {x u : ℝ} (hx : 1/2 ≤ x) (hx' : x ≤ 2) (hu : 0 < u) (hu' : u ^ 2 = x / (π * M m))
    (hsep : u ^ 2 * 4 < 1 / 2) {β t₁ t₂ : ℝ → ℝ}
    (hβ : Measurable β) (h₁ : Measurable t₁) (h₂ : Measurable t₂)
    (ht₁ : ∀ s, (2 : ℕ) • (t₁ s : Circle) = 0) (ht₂ : ∀ s, (2 : ℕ) • (t₂ s : Circle) = 0)
    (hband : 2 ^ k ≤ 2 * n) (hn' : n ≤ 2 ^ k) (hη : η k ≤ 1 / 4) :
    let τ := (n : ℝ) / 2 ^ k
    |Icut u 4 (fun s => layer (O m) i s (β s) u (t₁ s) (t₂ s) n k) -
      x ^ 2 * level m k / τ ^ 3| ≤ x ^ 2 * level m k * (4 * rel m k (Δ m k) (η k) (η k)) := by
  intro τ
  have hh := cut i hk hkm hx hx' hu hu' hsep hβ h₁ h₂ ht₁ ht₂ hband hn' hη
    (a := 4) (by norm_num)
  obtain ⟨_, hlo, hhi⟩ := SignFiberGateApplication.band hband hn'
  have hτ : 4 ≤ 4 / τ := by
    unfold τ
    rw [le_div_iff₀ (by linarith)]
    linarith
  dsimp only at hh
  rw [min_eq_left hτ, F_of_two_le (by norm_num : (2 : ℝ) ≤ 4), mul_one] at hh
  exact hh

end
end GrossCrossings.Directional.SignFiberGateFixed
