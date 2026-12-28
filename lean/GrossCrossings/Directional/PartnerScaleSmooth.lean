import GrossCrossings.Directional.PartnerScaleProbability
import GrossCrossings.Directional.PartnerScaleBox
import GrossCrossings.Directional.PartnerScaleMean
import GrossCrossings.Directional.PartnerIncidenceSmooth

/-!
# Dense limit for the sharp count from one interior smooth test

All rows may vary. The test and its two margins are fixed before
passing to the limit. The uniform box assumption controls the support
after replacing the source denominator by the nominal R squared.
-/

open Filter Finset
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale

/-- Actual sharp-window presence on the dense side. The unit-mass and
total-energy lower bounds are separate. The discrepancy input is on
the absolute scale and only needed at Q ≥ 1. -/
theorem probability_K_one {η a b l u I c d k : ℝ} {F : ℝ → ℝ}
    (hη : 1 / 7 < η) (hF : Subpower F) (hc : 0 < c) (hd : 0 < d)
    (hk : 0 < k) (hI : 0 < I) (hl : 0 < l) (hu : 0 < u) (ha : a < l) (hb : u < b)
    (ψ : ℝ → ℝ) (hsupp : ∀ t, ψ t ≠ 0 → l ≤ t ∧ t ≤ u)
    (s : ℝ → Finset ℕ) (m : ℝ → ℕ → ℕ) (w : ℝ → ℕ → ℕ → ℝ) (x : ℝ → ℝ)
    (hs : Box s)
    (hdata : ∀ᶠ R in atTop, 1 ≤ Q η R →
      (∀ D ∈ s R, ∀ j ∈ range D, 0 ≤ w R D j) ∧
      k * X η R ≤ x R ∧
      (∀ D ∈ s R, c * T R ≤ Real.log R ^ 2 * unitMass (s R) (m R) D) ∧
      discrepancy (s R) (w R) (PartnerIncidence.smooth (s R) (m R) (x R) R ψ)
        (smoothMean (s R) (m R) (x R) R I) ≤ F R * mainScale η R * loss η R ∧
      d * weightScale R ≤ Real.log R ^ 2 * total (s R) (w R)) :
    Tendsto (fun R =>
      probability (s R) (PartnerIncidence.K (s R) (m R) a b (x R)) (w R))
        atTop (𝓝 1) := by
  refine probability_one s (fun R => PartnerIncidence.K (s R) (m R) a b (x R))
    w hη hF (mul_pos (mul_pos hk hI) hc) hd
    (fun R => k * I * c * (delta η R * T R) / Real.log R ^ 2)
    (fun R => smoothMean (s R) (m R) (x R) R I)
    (fun R => PartnerIncidence.smooth (s R) (m R) (x R) R ψ) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hs.inner hl hu ha hb, hdata]
    with R hR hinner H
  intro hq
  obtain ⟨hw, hx, hm, he, ht⟩ := H hq
  have hr := zero_lt_one.trans hR
  have hx' : 0 < x R := (mul_pos hk (by rw [X]; positivity)).trans_le hx
  have hz := pow_pos (Real.log_pos hR) 2
  refine ⟨hw, ?_, ?_, he, ?_, ht⟩
  · intro D hD
    rw [div_le_iff₀ hz, mul_comm _ (Real.log R ^ 2)]
    exact smoothMean_lower _ _ hr hI hc hk hx (hm D hD)
  · intro D hD j hj hK
    have hD' := (Nat.zero_le j).trans_lt (mem_range.mp hj)
    exact PartnerIncidence.smooth_zero_of_K_zero _ _ hD' hx' hr hsupp
      (hinner D hD).1 (hinner D hD).2 hK
  · rw [mul_div_cancel₀ _ hz.ne']

end GrossCrossings.Directional.PartnerScale
