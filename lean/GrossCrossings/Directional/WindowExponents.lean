import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Three Dirichlet polynomials on one level set

The exponents in Sections 6 and 7 of general-windows.md are limiting
real exponents. A factor of length P^α has normalized size P^(-v)
on a set of measure P^β up to height P^τ. Here the four large-value
inequalities are inputs. The proof checks the optimization without
rounding exponents or selecting an ordering of the three lengths.
-/

namespace GrossCrossings.Directional.WindowExponents

variable {τ β a b c x y z : ℝ}

/-- The bounds after excluding a dominant diagonal term.
The last inequality comes from the mean square of the square. -/
structure Factor (τ β α v : ℝ) : Prop where
  second : β + α - τ ≤ 2 * v
  sixth : β + 2 * α - τ ≤ 6 * v
  gm : β + min (2 * α / 5) (8 * α / 5 - τ) ≤ 4 * v
  fourth : β - max 0 (τ - 2 * α) ≤ 4 * v

private theorem alternatives (f : Factor τ β a x) :
    β + 8 * a / 5 - τ ≤ 4 * x ∨ β + τ / 3 ≤ 4 * x := by
  by_cases h : 2 * a / 5 ≤ 8 * a / 5 - τ
  · right
    have k := f.gm
    rw [min_eq_left h] at k
    linarith
  · left
    simpa only [min_eq_right (le_of_not_ge h), add_sub_assoc] using f.gm

private theorem fourth_cases (f : Factor τ β a x) :
    β ≤ 4 * x ∨ β + 2 * a - τ ≤ 4 * x := by
  by_cases h : τ - 2 * a ≤ 0
  · left
    simpa only [max_eq_left h, sub_zero] using f.fourth
  · right
    have k := f.fourth
    rw [max_eq_right (le_of_not_ge h)] at k
    linarith

/-- Bound all three groups using the second inequality alone on the
long side of the measure range and the sixth moment on the short side. -/
theorem classical (ht : τ ≤ 5/12) (hs : a + b + c = 1)
    (f : Factor τ β a x) (g : Factor τ β b y) (h : Factor τ β c z) :
    β ≤ x + y + z := by
  linarith only [ht, hs, f.second, g.second, h.second, f.sixth, g.sixth, h.sixth]

/-- A high-measure level permits a common linear lower bound on both
branches of the Guth–Maynard estimate. -/
private theorem high (f : Factor τ β a x) (hb : 2 * τ / 3 ≤ β) :
    β + 8 * a / 5 - τ ≤ 4 * x := by
  by_cases h : 2 * a / 5 ≤ 8 * a / 5 - τ
  · linarith only [f.second, h, hb]
  · simpa only [min_eq_right (le_of_not_ge h), add_sub_assoc] using f.gm

/-- The analytic estimate of Section 6 needs no extra saving here,
as the center polynomial is already small on the complementary set. -/
theorem three_groups (ht : τ ≤ 13/30) (hs : a + b + c = 1)
    (f : Factor τ β a x) (g : Factor τ β b y) (h : Factor τ β c z) :
    β ≤ x + y + z := by
  have f2 := f.second
  have g2 := g.second
  have h2 := h.second
  by_cases hb : 2 * τ / 3 ≤ β
  · linarith only [ht, hs, f2, g2, h2, high f hb, high g hb, high h hb]
  have h6 : 3 * β + 2 - 3 * τ ≤ 6 * (x + y + z) := by
    linarith only [hs, f.sixth, g.sixth, h.sixth]
  rcases fourth_cases f with f4 | f4
  case inr => linarith only [ht, hs, f4, g2, h2, h6]
  rcases fourth_cases g with g4 | g4
  case inr => linarith only [ht, hs, g4, f2, h2, h6]
  rcases fourth_cases h with h4 | h4
  case inr => linarith only [ht, hs, h4, f2, g2, h6]
  rcases alternatives f with fx | fx <;>
    rcases alternatives g with gy | gy <;>
    rcases alternatives h with hz | hz <;>
    linarith only [ht, hs, hb, f2, g2, h2, f4, g4, h4, fx, gy, hz]

/-- The eighth moment of the centers leaves a factor P^(7β/8).
This quantitative form allows a small loss in that moment. -/
theorem eighth_moment (ht : τ ≤ 10/21) (hs : a + b + c = 1)
    (f : Factor τ β a x) (g : Factor τ β b y) (h : Factor τ β c z) :
    7 * β / 8 + (10 - 21 * τ) / 120 ≤ x + y + z := by
  have f2 := f.second
  have g2 := g.second
  have h2 := h.second
  have h6 : 3 * β + 2 - 3 * τ ≤ 6 * (x + y + z) := by
    linarith only [hs, f.sixth, g.sixth, h.sixth]
  rcases fourth_cases f with f4 | f4
  case inr => linarith only [ht, hs, f4, g2, h2, h6]
  rcases fourth_cases g with g4 | g4
  case inr => linarith only [ht, hs, g4, f2, h2, h6]
  rcases fourth_cases h with h4 | h4
  case inr => linarith only [ht, hs, h4, f2, g2, h6]
  rcases alternatives f with fx | fx <;>
    rcases alternatives g with gy | gy <;>
    rcases alternatives h with hz | hz <;>
    linarith only [ht, hs, f2, g2, h2, f4, g4, h4, fx, gy, hz]

/-- For a moment loss σ, check exactly when the supplied margin
strictly beats the contribution from the center polynomial. -/
theorem eighth_saving {σ : ℝ} (ht : τ ≤ 10/21)
    (hσ : 15 * σ < 10 - 21 * τ) (hs : a + b + c = 1)
    (f : Factor τ β a x) (g : Factor τ β b y) (h : Factor τ β c z) :
    7 * β / 8 + σ / 8 < x + y + z := by
  linarith only [hσ, eighth_moment ht hs f g h]

/-- Exponent data at the two limiting heights. These equalities do
not assert the existence of polynomials attaining the estimates. -/
theorem boundary_examples :
    Factor (13/30) (3/10) (1/3) (1/10) ∧
    (3:ℝ) * (1/10) = 3/10 ∧
    Factor (10/21) (12/35) (1/3) (1/10) ∧
    (3:ℝ) * (1/10) = 7 * (12/35) / 8 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num

/-- Three equal lengths and a common level remain feasible as τ
increases. They then violate the target inequalities, so a further
improvement needs additional input. -/
theorem limiting_obstruction (ht : 13/30 < τ) (hu : τ ≤ 1/2) :
    Factor τ (τ - 2/15) (1/3) (1/10) ∧
    2 * (1/10) < τ - 2/15 ∧ τ - 2/15 ≤ 4 * (1/10) ∧
    3 * (1/10) < τ - 2/15 ∧
    (10/21 < τ → 3 * (1/10) < 7 * (τ - 2/15) / 8) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith [min_le_right ((2:ℝ) * (1/3) / 5) (8 * (1/3) / 5 - τ)]
  · linarith [le_max_left (0:ℝ) (τ - 2 * (1/3))]
  · linarith
  · linarith
  · linarith
  · intro h
    linarith

/-- Lowering the height and measure exponents by the same amount
preserves all four inequalities, including both changes of branch. -/
theorem Factor.shift {δ : ℝ} (f : Factor τ β a x) (hd : 0 ≤ δ) :
    Factor (τ - δ) (β - δ) a x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [f.second]
  · linarith only [f.sixth]
  · have k := f.gm
    rcases le_total (2 * a / 5) (8 * a / 5 - τ) with h | h
    · rw [min_eq_left h] at k
      linarith only [hd, k, min_le_left (2 * a / 5) (8 * a / 5 - (τ - δ))]
    · rw [min_eq_right h] at k
      linarith only [k, min_le_right (2 * a / 5) (8 * a / 5 - (τ - δ))]
  · have k := f.fourth
    rcases le_total (τ - 2 * a) 0 with h | h
    · rw [max_eq_left h] at k
      linarith only [hd, k, le_max_left 0 (τ - δ - 2 * a)]
    · rw [max_eq_right h] at k
      linarith only [k, le_max_right 0 (τ - δ - 2 * a)]

/-- Section 9, multiplied through by the positive moment exponent ν. -/
theorem interpolated {ν σ : ℝ} (hν : 8 ≤ ν)
    (ht : 13/30 ≤ τ) (hu : τ ≤ 10/21)
    (hσ : (120 * ν - 792) * τ + 120 * σ < 52 * ν - 336)
    (hs : a + b + c = 1)
    (f : Factor τ β a x) (g : Factor τ β b y) (h : Factor τ β c z) :
    (ν - 1) * β + σ < ν * (x + y + z) := by
  have hd : 0 ≤ τ - 13/30 := sub_nonneg.mpr ht
  have hw := three_groups (by linarith : τ - (τ - 13/30) ≤ 13/30)
    hs (f.shift hd) (g.shift hd) (h.shift hd)
  have hm := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hν)
  linarith only [hm, eighth_moment hu hs f g h, hσ]

end GrossCrossings.Directional.WindowExponents
