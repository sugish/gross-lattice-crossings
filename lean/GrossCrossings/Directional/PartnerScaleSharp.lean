import GrossCrossings.Directional.PartnerScaleBox
import GrossCrossings.Directional.PartnerIncidenceMean
import Mathlib.Tactic.FieldSimp

/-!
# Sharp discrepancy below one seventh

A single weighted source and a coprime block suffice for positivity.
No positive count in the shrinking window is needed.
-/

open Filter Finset
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale

theorem relativeError_K_ge_one {η C a b : ℝ} (hη : η < 1 / 7) (hC : 0 < C)
    (s : ℝ → Finset ℕ) (m : ℝ → ℕ → ℕ) (w : ℝ → ℕ → ℕ → ℝ) (x : ℝ → ℝ)
    (hs : Box s)
    (hb : ∀ᶠ R in atTop, (∀ D ∈ s R, ∀ j ∈ range D, 0 ≤ w R D j) ∧
      0 < (b - a) * x R ∧ (b - a) * x R ≤ C * X η R ∧
      (∑ E ∈ s R, (m R E : ℝ)) ≤ C * T R ∧
      ∃ D ∈ s R, ∃ j ∈ range D, 0 < w R D j ∧
        ∃ E ∈ s R, 0 < E ∧ D.Coprime E ∧ 0 < m R E) :
    ∀ᶠ R in atTop, 1 ≤ PartnerIncidence.relativeError (s R) (m R) a b (x R) (w R) := by
  have hlim := (deltaT_small hη).const_mul (C ^ 2)
  rw [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ), hs.small (by norm_num : (0 : ℝ) < 1/2),
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4)), hb]
    with R hR hbox hsmall H
  obtain ⟨hw, hp, hx, hm, hsource⟩ := H
  refine PartnerIncidence.relativeError_ge_one _ _ _ hp.le hw ?_
    (PartnerIncidence.mainMass_pos _ _ _ hp hw hsource)
  intro D hD
  have hD' := (abs_le.mp (hbox D hD)).1
  calc
    _ ≤ C * X η R * (C * T R) :=
      mul_le_mul hx hm (sum_nonneg fun _ _ => Nat.cast_nonneg _) (hp.le.trans hx)
    _ = C ^ 2 * (delta η R * T R) * R ^ 2 := by rw [delta]; field_simp
    _ ≤ 1 / 4 * R ^ 2 := mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _)
    _ ≤ _ := by linarith only [hD']

end GrossCrossings.Directional.PartnerScale
