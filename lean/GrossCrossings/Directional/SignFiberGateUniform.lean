import GrossCrossings.Directional.SignFiberGateDecay
import GrossCrossings.Directional.SignFiberGateNormalize

/-!
# Uniform geometric conditions across a central strip

A single lower threshold for the ambient dimension works for every free
count in the strip and every window parameter in [1/2,2]. The threshold
is chosen before the integer count, the window and the radius.
-/

namespace GrossCrossings.Directional.SignFiberGateUniform

open Real Filter Topology SignFiberGateDecay SignFiberGateNormalize
noncomputable section

/-- Uniform separation up to any fixed upper bound on the area parameter. -/
theorem separation (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ x u : ℝ, x ≤ B →
      u^2 = x / (π * M m) → u^2 * 4 < 1/2 := by
  have ht : Tendsto (fun m : ℕ => m - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b+1)] with m hm
    omega
  have hM : Tendsto M atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp ht
  filter_upwards [(hM.const_mul_atTop pi_pos).eventually_gt_atTop (8 * B)] with m hm
  intro x u hx hu
  have hp := M_pos m
  rw [hu, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

/-- The error threshold is also uniform for every sufficiently large k. -/
theorem eta_small :
    ∀ᶠ k : ℕ in atTop, η k ≤ 1/4 := by
  have h : Tendsto η atTop (𝓝 0) :=
    horizontal (m := id) (k := id) (δ := 1) zero_lt_one tendsto_id
      (Eventually.of_forall fun _ => by simp)
  exact (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).mono fun _ hk => hk.le

/-- A common threshold for all free counts and windows, allowing both
edges of the count strip as well as the endpoints of the window range. -/
theorem conditions {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, δ * (m : ℝ) ≤ k → (k : ℝ) ≤ (1-δ) * m →
      ∀ x u : ℝ, 1/2 ≤ x → x ≤ 2 → 0 < u → u^2 = x / (π * M m) →
        0 < k ∧ k < m ∧ u^2 * 4 < 1/2 ∧ η k ≤ 1/4 := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 eta_small
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hδ
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop (K:ℝ),separation 2]
    with m hm hK' hs
  intro k hl hr x u _ hx _ hu
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp := mul_pos hδ hm'
  exact ⟨Nat.cast_pos.mp (hp.trans_le hl),
    Nat.cast_lt.mp (show (k:ℝ) < (m:ℝ) by linarith),
    hs x u hx hu,hK k (Nat.cast_le.mp (hK'.trans hl))⟩

/-- The entire four-radius range lies in the unit cusp, uniformly in x. -/
theorem cusp :
    ∀ᶠ m : ℕ in atTop, ∀ x u : ℝ, x ≤ 2 →
      u^2 = x / (π * M m) → 4*u ≤ 1 := by
  filter_upwards [separation 8] with m hs
  intro x u hx hu
  have h := hs (4*x) (2*u) (by linarith) (by rw [mul_pow, hu]; ring)
  nlinarith [sq_nonneg (4*u-1)]

end

end GrossCrossings.Directional.SignFiberGateUniform
