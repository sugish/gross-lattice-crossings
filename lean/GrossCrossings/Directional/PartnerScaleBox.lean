import GrossCrossings.Directional.PartnerScale

/-!
# Uniform interior support on all occurring grids

An error of size O(B) in the determinant is small compared with the
fixed margins of a test supported strictly inside the gap interval.
The left endpoint in the sharp count is open.
-/

open Filter Finset
open scoped Topology

namespace GrossCrossings.Directional.PartnerScale
noncomputable section

variable {a b l u C : ℝ}

/-- A uniform box estimate expressed directly on the finite rows. -/
def Box (s : ℝ → Finset ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ R in atTop, ∀ D ∈ s R, |(D : ℝ) - R ^ 2| ≤ C * B R

theorem h_zero : Tendsto h atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6 / 7)

theorem Box.small {s : ℝ → Finset ℕ} (hs : Box s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ D ∈ s R, |(D : ℝ) - R ^ 2| ≤ ε * R ^ 2 := by
  obtain ⟨C, hc⟩ := hs
  have hlim := h_zero.const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hc, hlim.eventually (gt_mem_nhds hε)] with R hR hsmall
  intro D hD
  refine (hR D hD).trans ?_
  rw [B, mul_comm (R ^ 2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _)

/-- The same two fixed margins work simultaneously for all D. -/
theorem Box.inner {s : ℝ → Finset ℕ} (hs : Box s) (hl : 0 < l) (hu : 0 < u)
    (ha : a < l) (hb : u < b) :
    ∀ᶠ R in atTop, ∀ D ∈ s R,
      a * R ^ 2 < l * D ∧ u * D ≤ b * R ^ 2 := by
  let ε := min ((l - a) / (2 * l)) ((b - u) / (2 * u))
  have hε : 0 < ε := lt_min (div_pos (sub_pos.mpr ha) (by positivity))
    (div_pos (sub_pos.mpr hb) (by positivity))
  have h₁ : ε * (2 * l) ≤ l - a :=
    (le_div_iff₀ (by positivity : 0 < 2 * l)).mp (min_le_left _ _)
  have h₂ : ε * (2 * u) ≤ b - u :=
    (le_div_iff₀ (by positivity : 0 < 2 * u)).mp (min_le_right _ _)
  have ha' : a < l - l * ε := by linarith only [ha, h₁]
  have hb' : u + u * ε < b := by linarith only [hb, h₂]
  filter_upwards [eventually_gt_atTop (0 : ℝ), hs.small hε] with R hR hbound
  intro D hD
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hbound D hD)
  constructor
  · linarith only [mul_lt_mul_of_pos_right ha' (sq_pos_of_pos hR),
      mul_le_mul_of_nonneg_left hlo hl.le]
  · linarith only [mul_lt_mul_of_pos_right hb' (sq_pos_of_pos hR),
      mul_le_mul_of_nonneg_left hhi hu.le]

end
end GrossCrossings.Directional.PartnerScale
