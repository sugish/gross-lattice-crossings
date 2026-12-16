import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exponent comparison for two Dirichlet polynomials

This is the real linear arithmetic of Section 6 of spaced-centers.md.
The measure, length, height and inverse amplitude have exponents β, x, τ
and v, respectively. The bounds on limiting exponents are hypotheses.
In particular, this file does not prove any analytic large-value theorem.
-/

namespace GrossCrossings.Directional.SpacedCenters

/-- The two mean squares of powers, the mean square of the original
polynomial, the Montgomery–Halász–Huxley bound, and the Guth–Maynard
bound, in that order. Each right side retains the diagonal term. -/
structure Level (τ β x v : ℝ) : Prop where
  eighth : β ≤ 8 * v + max 0 (τ - 4 * x)
  sixth : β ≤ 6 * v + max 0 (τ - 3 * x)
  mean : β ≤ max (2 * v) (τ - x + 2 * v)
  classical : β ≤ max (2 * v) (τ - 2 * x + 6 * v)
  guthMaynard : β ≤ max (2 * v) (max (4 * v - 2 * x / 5) (τ + 4 * v - 8 * x / 5))

variable {τ β x y v w κ : ℝ}

private theorem eighth_floor (h : Level τ β x v) (hτ : τ ≤ 4/5)
    (hx : 1/5 ≤ x) : β / 8 ≤ v := by
  have he := h.eighth
  rw [max_eq_left (show τ - 4 * x ≤ 0 by linarith)] at he
  linarith

private theorem below_cut (h : Level τ β x v) (hv : v < β/2)
    (hx : x ≤ 5 * τ / 6) : β + 8 * x / 5 - τ ≤ 4 * v := by
  have h' := (le_max_iff.mp h.guthMaynard).resolve_left (show ¬ β ≤ 2 * v by linarith)
  rcases le_max_iff.mp h' with h₁ | h₂ <;> linarith

/-- At the two scale cutoffs, constant multipliers suffice to eliminate τ. -/
private theorem above_cut (h : Level τ β x v) (hv : v < β/2) :
    (5 * τ / 6 ≤ x → 5 * β / 14 ≤ v) ∧
    (11 * τ / 12 ≤ x → 11 * β / 26 ≤ v) := by
  have hn : ¬ β ≤ 2 * v := by linarith
  have h₁ := (le_max_iff.mp h.mean).resolve_left hn
  have h₂ := (le_max_iff.mp h.classical).resolve_left hn
  constructor <;> intro hx <;> linarith

/-- A quantitative version of the strict inequality in the large-measure
case of (5). The two factors have limiting lengths P^x and P^y. -/
theorem exponent_margin (hτ : τ ≤ 4/5) (hβ : 0 ≤ β)
    (hsum : x + y = 1) (horder : y ≤ x) (hy : 1/5 ≤ y)
    (h₁ : Level τ β x v) (h₂ : Level τ β y w) :
    β/2 + min (β/42) ((4/5 - τ)/2) ≤ v + w := by
  have ha := eighth_floor h₁ hτ (hy.trans horder)
  have hb := eighth_floor h₂ hτ hy
  have hm := min_le_left (β/42) ((4/5 - τ)/2)
  rcases lt_or_ge v (β/2) with hv | hv
  · rcases lt_or_ge w (β/2) with hw | hw
    · rcases le_or_gt x (5 * τ / 6) with hx | hx
      · linarith only [below_cut h₁ hv hx, below_cut h₂ hw (horder.trans hx),
          hsum, min_le_right (β/42) ((4/5 - τ)/2)]
      · rcases le_or_gt (τ/3) y with hshort | hshort
        · have hs := h₂.sixth
          rw [max_eq_left (show τ - 3 * y ≤ 0 by linarith)] at hs
          linarith only [hs, hm, (above_cut h₁ hv).1 hx.le]
        · have hx' : 11 * τ / 12 ≤ x := by linarith
          linarith only [hb, hm, hβ, (above_cut h₁ hv).2 hx']
    · linarith
  · linarith

/-- Combine the pointwise bound P^(-κ) for the center sum with (5).
This covers all β, including negative exponents of the measure. -/
theorem uniform_saving (hκ : 0 < κ) (hτ : τ < 4/5)
    (hsum : x + y = 1) (horder : y ≤ x) (hy : 1/5 ≤ y)
    (h₁ : Level τ β x v) (h₂ : Level τ β y w) :
    let saving := min (κ/84) ((4/5 - τ)/2)
    0 < saving ∧ min (β - κ) (β/2 - v - w) ≤ -saving := by
  dsimp
  refine ⟨lt_min (by linarith) (by linarith), ?_⟩
  rcases le_or_gt β (κ/2) with hsmall | hlarge
  · apply le_trans (min_le_left _ _)
    linarith [min_le_left (κ/84) ((4/5 - τ)/2)]
  · apply le_trans (min_le_right _ _)
    have hm := exponent_margin hτ.le (show 0 ≤ β by linarith) hsum horder hy h₁ h₂
    have hs : min (κ/84) ((4/5 - τ)/2) ≤ min (β/42) ((4/5 - τ)/2) :=
      min_le_min (by linarith) le_rfl
    linarith only [hm, hs]

/-- These inputs alone do not force strict saving at τ = 4/5.
This is an example for the inequalities, not an assertion about primes. -/
theorem endpoint_example :
    Level (4/5) (1/2) (1/2) (1/8) ∧
    (1/2 : ℝ) / 2 = 1/8 + 1/8 := by
  constructor
  · constructor <;> norm_num [max_def]
  · norm_num

end GrossCrossings.Directional.SpacedCenters
