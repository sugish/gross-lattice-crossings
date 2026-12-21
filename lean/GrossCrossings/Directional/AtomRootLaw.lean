import GrossCrossings.Directional.AtomRoot
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distribution of the squared centered root

With uniform counting measure on the allowed residue classes, the
statistic 4 T²/q² has distribution function within 2/q of √u on [0,1].
Here T is the absolute value of a centered root, not an arbitrary lift.
-/

namespace GrossCrossings.Directional.AtomRoot

variable {q : ℕ} {u : ℝ}

private theorem score_le_iff (hp : 0 < q) (hu : 0 ≤ u) (n : ℕ) :
    4 * (n : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤ u ↔ n ≤ ⌊(q : ℝ) * √u / 2⌋₊ := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast hp
  rw [show 4 * (n : ℝ) ^ 2 / (q : ℝ) ^ 2 = (2 * (n : ℝ) / q) ^ 2 by ring,
    ← Real.le_sqrt (by positivity) hu, Nat.le_floor_iff (by positivity),
    div_le_iff₀ hq, le_div_iff₀ (by norm_num), mul_comm (2 : ℝ), mul_comm (√u)]

private theorem floor_cap (hq : q % 2 = 1) (hu : u ≤ 1) :
    ⌊(q : ℝ) * √u / 2⌋₊ ≤ (q - 1) / 2 := by
  have ha := Nat.floor_le (show 0 ≤ (q : ℝ) * √u / 2 by positivity)
  have hb : (⌊(q : ℝ) * √u / 2⌋₊ : ℝ) * 2 ≤ q := by
    linarith only [ha, mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hu)
      (Nat.cast_nonneg (α := ℝ) q)]
  have hc : ⌊(q : ℝ) * √u / 2⌋₊ * 2 ≤ q := by exact_mod_cast hb
  omega

variable [Fact q.Prime]

/-- Classes with squared centered root at most u in the normalized scale. -/
noncomputable def sublevel (c : ZMod q) (u : ℝ) : Finset (ZMod q) :=
  (allowed c).filter fun p => 4 * (center c p : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤ u

/-- Conditional distribution for a uniformly sampled allowed residue class. -/
noncomputable def cdf (c : ZMod q) (u : ℝ) : ℝ :=
  ((sublevel c u).card : ℝ) / (allowed c).card

/-- Exact count, including both endpoints of the unit interval. -/
theorem sublevel_card (hq : q % 2 = 1) {c : ZMod q} (hc : c ≠ 0)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (sublevel c u).card = ⌊(q : ℝ) * √u / 2⌋₊ := by
  have hp : 0 < q := (Fact.out : q.Prime).pos
  unfold sublevel
  simp_rw [score_le_iff hp hu]
  exact card_center_le hq hc (floor_cap hq hu')

/-- A uniform strict discrepancy bound.  Scaling the count first by 2/q
costs less than 2/q below the limit, and the change to 2/(q-1) adds at
most 1/q above it. -/
theorem cdf_error (hq : q % 2 = 1) {c : ZMod q} (hc : c ≠ 0)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |cdf c u - √u| < 2 / (q : ℝ) := by
  let n := ⌊(q : ℝ) * √u / 2⌋₊
  let m := (q - 1) / 2
  have hp := (Fact.out : q.Prime).two_le
  have hm : 0 < m := by unfold m; omega
  have hqR : 0 < (q : ℝ) := by positivity
  have hmR : 0 < (m : ℝ) := by positivity
  have he : (q : ℝ) = (m : ℝ) * 2 + 1 := by
    exact_mod_cast (show q = m * 2 + 1 by unfold m; omega)
  have hn : (n : ℝ) ≤ m := by exact_mod_cast floor_cap hq hu'
  have hl : 2 * (n : ℝ) / q ≤ (n : ℝ) / m := by
    rw [div_le_div_iff₀ hqR hmR, he]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hr : (n : ℝ) / m ≤ 2 * (n : ℝ) / q + 1 / q := by
    rw [← add_div, div_le_div_iff₀ hmR hqR, he]
    linarith only [hn]
  have h₁ : √u < 2 * (n : ℝ) / q + 2 / q := by
    rw [← add_div, lt_div_iff₀ hqR]
    have h : (q : ℝ) * √u / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h]
  have h₂ : 2 * (n : ℝ) / q ≤ √u := by
    rw [div_le_iff₀ hqR]
    have h : (n : ℝ) ≤ (q : ℝ) * √u / 2 := Nat.floor_le (by positivity)
    linarith only [h]
  rw [cdf, sublevel_card hq hc hu hu', card_allowed hq hc]
  change |(n : ℝ) / m - √u| < 2 / (q : ℝ)
  rw [abs_lt]
  exact ⟨by linarith only [hl, h₁], by
    linarith only [hr, h₂, div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hqR]⟩

theorem five_cdf_error (hq : q % 24 = 23) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    |cdf (fiveCoeff q) u - √u| < 2 / (q : ℝ) :=
  cdf_error (by omega) (five_coeff_ne_zero hq) hu hu'

end GrossCrossings.Directional.AtomRoot
