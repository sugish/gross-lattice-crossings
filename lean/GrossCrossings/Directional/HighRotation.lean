import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Powers for the simultaneous rotation estimate

The parameters q,v,d,a below are the logarithms of Q,V,d,A to base
R = P^(1/8). In contrast, α, δ and δ₁ are exponents to base P.
These checks use the analytic bounds for the multiplicity, the pooled
moments and the two duality estimates, before subpower losses.
-/

namespace GrossCrossings.Directional.HighRotation
noncomputable section

def scale (α : ℝ) : ℝ := min (1 / 10) ((16 * α - 4) / 2)
def saving (α : ℝ) : ℝ := (scale α - 4 / 1000) / 32
def common (α κ : ℝ) : ℝ := min (saving α) (κ / 16)

/-- Exact threshold of the stated bound before subpower losses. -/
theorem threshold (α κ : ℝ) :
    saving α = min (3 / 1000) ((α - 2505 / 10000) / 4) ∧
    (0 < saving α ↔ 2505 / 10000 < α) ∧
    (0 < common α κ ↔ 2505 / 10000 < α ∧ 0 < κ) := by
  have h : saving α = min (3 / 1000) ((α - 2505 / 10000) / 4) := by
    unfold saving scale
    rcases le_total (1 / 10) ((16 * α - 4) / 2) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right h, min_eq_right (by linarith)]
      linarith
  have hs : 0 < saving α ↔ 2505 / 10000 < α := by
    rw [h, lt_min_iff]
    exact ⟨fun ⟨_, ha⟩ => by linarith, fun ha => ⟨by linarith, by linarith⟩⟩
  refine ⟨h, hs, ?_⟩
  unfold common
  rw [lt_min_iff, hs]
  exact and_congr Iff.rfl (by constructor <;> intro hκ <;> linarith)

/-- Arc tolerance, one point per row, the small denominator threshold
and the conductor-error inequality R/A ≤ R^(-κ). -/
theorem geometry {α a κ : ℝ} (ha : 2505 / 10000 < α) (hA : 8 * α ≤ a)
    (hk : κ ≤ 1 / 2) :
    let s := scale α
    4 / 1000 < s ∧ s ≤ 1 / 10 ∧ 4 - 2 * a ≤ -2 * s ∧ 2 < a ∧
    9 * s < 1 ∧ 8 * s < 4 - 8 * s ∧ 1 - a ≤ -κ := by
  dsimp only [scale]
  have h₁ := min_le_left (1 / 10) ((16 * α - 4) / 2)
  have h₂ := min_le_right (1 / 10) ((16 * α - 4) / 2)
  refine ⟨lt_min (by linarith) (by linarith), h₁, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- (V + QΔ + √Q)(1 + (R/Q) min(1,QΔ/V)), with Δ = R^(-2s). -/
def smallCount (s q v : ℝ) : ℝ :=
  max (max v (q - 2 * s)) (q / 2) + max 0 (1 - q + min 0 (q - 2 * s - v))

theorem small {s q v : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 10)
    (hq : q ≤ 9 * s) (hv : 0 ≤ v) (hv' : v ≤ 8 * s) :
    smallCount s q v ≤ 1 - s := by
  have h₁ := min_le_left (0 : ℝ) (q - 2 * s - v)
  have h₂ := min_le_right (0 : ℝ) (q - 2 * s - v)
  unfold smallCount
  simp only [add_max, max_add, max_le_iff]
  repeat' first | constructor | linarith

/-- The zero shifts and the threefold differencing estimate
R^4(1+R^3/d)(R+d log(2d)). -/
def weyl (d : ℝ) : ℝ := max 7 (4 + max 0 (3 - d) + max 1 d)

theorem large {s d : ℝ} (hs : s ≤ 1 / 10)
    (hl : 8 * s ≤ d) (hu : d ≤ 4 - 8 * s) :
    weyl d ≤ 8 - 8 * s ∧ max (1 - s) (weyl d / 8) ≤ 1 - s := by
  have hw : weyl d ≤ 8 - 8 * s := by
    unfold weyl
    simp only [add_max, max_add, max_le_iff]
    repeat' first | constructor | linarith
  exact ⟨hw, max_le le_rfl (by linarith)⟩

/-- From arc multiplicities to (3), (4) and the fourth moment q/J². -/
theorem pooled (s a κ : ℝ) :
    (1 - s) + 2 * a + 2 * a - 1 - 4 * a = -s ∧
    (1 - κ) + a + a - 1 - 2 * a = -κ ∧
    1 / 2 - 2 * (24975 / 100000 : ℝ) = 1 / 2000 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The two moment costs, the weaker saving for their sum and the
exponent after comparing the exceptional fraction with a prescribed
positive density power. -/
theorem duality {α κ ε : ℝ} (ha : 2505 / 10000 < α) (hk : 0 < κ) (he : 0 < ε) :
    1 / 8000 - scale α / (8 * 4) = -saving α ∧
    -κ / (8 * 2) = -(κ / 16) ∧
    max (1 / 8000 - scale α / (8 * 4)) (-κ / (8 * 2)) = -common α κ ∧
    0 < common α κ ∧ -2 * common α κ - (-2 * common α κ + ε) < 0 := by
  have h : 1 / 8000 - scale α / (8 * 4) = -saving α := by unfold saving; linarith
  refine ⟨h, by linarith, ?_, (threshold α κ).2.2.mpr ⟨ha, hk⟩, by linarith⟩
  unfold common
  rw [h]
  rcases le_total (saving α) (κ / 16) with h' | h'
  · rw [min_eq_left h', max_eq_left (by linarith)]
  · rw [min_eq_right h', max_eq_right (by linarith)]
    linarith

theorem example_value :
    saving (26 / 100) = 2375 / 1000000 ∧
    saving (2505 / 10000) = 0 ∧ saving (2625 / 10000) = 3 / 1000 := by
  norm_num [saving, scale, min_def]

end
end GrossCrossings.Directional.HighRotation
