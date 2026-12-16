import GrossCrossings.Directional.WindowExponents
import Mathlib.Tactic.Ring

/-!
# The moment-dependent threshold

For r = 1/ν the normalized center polynomial costs (1-r)β in
the Hölder step. The hypotheses on a, b, c and x, y, z are the
three lengths and amplitudes of WindowExponents. The arguments
below use the same four input estimates for each group.
-/

namespace GrossCrossings.Directional.OptimalWindow
open GrossCrossings.Directional.WindowExponents

variable {τ β r G a b c x y z : ℝ}

noncomputable def margin (r τ : ℝ) := (13 - 4*r)/30 - (1-r)*τ

private theorem standard (hr : 0 ≤ r) (hu : r ≤ 1/8)
    (hd : 0 ≤ margin r τ)
    (g₁ : (2+4*r)*β + 2 - 6*τ ≤ G)
    (g₂ : 8/5 - 3*τ - (1-4*r)*β ≤ G) :
    2 * margin r τ ≤ G := by
  unfold margin at *
  linarith only [hd, mul_le_mul_of_nonneg_left g₁ (by linarith : 0 ≤ 1-4*r),
    mul_le_mul_of_nonneg_left g₂ (by linarith : 0 ≤ 2+4*r)]

private theorem short (hr : 0 ≤ r) (hu : r ≤ 1/8)
    (hd : 0 ≤ margin r τ)
    (g₁ : 4/3 - 2*τ - (2-4*r)*β ≤ G)
    (g₂ : (1+4*r)*β + 2 - 5*τ ≤ G) :
    2 * margin r τ ≤ G := by
  unfold margin at *
  linarith only [hd, hu, mul_le_mul_of_nonneg_left g₁ (by linarith : 0 ≤ 1+4*r),
    mul_le_mul_of_nonneg_left g₂ (by linarith : 0 ≤ 2-4*r)]

private theorem two_large (hr : 0 ≤ r) (hu : r ≤ 1/8)
    (ht : 13/30 ≤ τ) (hb : β ≤ 2*τ/3)
    (hg : 2*τ/3 - (1-4*r)*β ≤ G) :
    2 * margin r τ ≤ G := by
  unfold margin
  linarith only [hg, ht, hr, mul_le_mul_of_nonneg_left ht hr,
    mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-4*r)]

private theorem one_large (hr : 0 ≤ r) (hu : r ≤ 1/8)
    (hd : 0 ≤ margin r τ) (hb : β ≤ 2*τ/3)
    (g₁ : 8/5 - 7*τ/2 + (4*r-1/4)*β ≤ G)
    (g₂ : τ/3 - (1-4*r)*β ≤ G) :
    2 * margin r τ ≤ G := by
  have hp : 0 < 1-r := by linarith
  apply le_of_mul_le_mul_left _ hp
  rcases le_total r (1/16) with h | h
  · have g : 8/5 - (11-8*r)*τ/3 ≤ G := by
      linarith only [g₁, mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1/4-4*r)]
    have g' := mul_le_mul_of_nonneg_left g hp.le
    have d' := mul_nonneg (by linarith : 0 ≤ 5-2*r) hd
    unfold margin at *
    linarith only [g', d', mul_nonneg hr (by linarith : 0 ≤ 1-8*r)]
  · have g : 32*(1-4*r)/15 - (43-184*r)*τ/9 ≤ G := by
      linarith only [mul_le_mul_of_nonneg_left g₁ (by linarith : 0 ≤ 1-4*r),
        mul_le_mul_of_nonneg_left g₂ (by linarith : 0 ≤ 4*r-1/4)]
    have g' := mul_le_mul_of_nonneg_left g hp.le
    have d' := mul_nonneg (by linarith : 0 ≤ 25-166*r) hd
    unfold margin at *
    linarith only [g', d', sq_nonneg (784*r-79)]

private theorem fourth (f : Factor τ β a x) :
    β ≤ 4*x ∨ β + 2*a - τ ≤ 4*x := by
  have k := f.fourth
  rcases le_total (τ - 2*a) 0 with h | h
  · rw [max_eq_left h] at k
    left
    linarith
  · rw [max_eq_right h] at k
    right
    linarith

private theorem branches (f : Factor τ β a x) :
    β + 8*a/5 - τ ≤ 4*x ∨ (β + 2*a/5 ≤ 4*x ∧ β + τ/3 ≤ 4*x) := by
  have k := f.gm
  rcases le_total (2*a/5) (8*a/5 - τ) with h | h
  · rw [min_eq_left h] at k
    right
    constructor <;> linarith
  · rw [min_eq_right h] at k
    left
    linarith

private theorem high (f : Factor τ β a x) (hb : 2*τ/3 ≤ β) :
    β + 8*a/5 - τ ≤ 4*x := by
  rcases le_total (2*a/5) (8*a/5 - τ) with h | h
  · linarith only [f.second, h, hb]
  · have k := f.gm
    rw [min_eq_right h] at k
    linarith

/-- All three amplitudes are considered in their original order.
Only a one-large-factor branch needs the quadratic positivity argument. -/
theorem three_groups (hr : 0 ≤ r) (hu : r ≤ 1/8)
    (ht : 13/30 ≤ τ) (hd : 0 ≤ margin r τ) (hs : a+b+c = 1)
    (f : Factor τ β a x) (g : Factor τ β b y) (h : Factor τ β c z) :
    2 * margin r τ ≤ 4*(x+y+z) - 4*(1-r)*β := by
  set G := 4*(x+y+z) - 4*(1-r)*β with hG
  have f2 := f.second
  have g2 := g.second
  have h2 := h.second
  have gm : (2+4*r)*β + 2 - 6*τ ≤ G := by
    linarith only [hs, hG, f2, g2, h2]
  have gs : 4/3 - 2*τ - (2-4*r)*β ≤ G := by
    linarith only [hs, hG, f.sixth, g.sixth, h.sixth]
  rcases fourth f with f4 | f4
  case inr => exact short hr hu hd gs (by linarith only [hs, hG, f4, g2, h2])
  rcases fourth g with g4 | g4
  case inr => exact short hr hu hd gs (by linarith only [hs, hG, f2, g4, h2])
  rcases fourth h with h4 | h4
  case inr => exact short hr hu hd gs (by linarith only [hs, hG, f2, g2, h4])
  rcases le_total (2*τ/3) β with hb | hb
  · exact standard hr hu hd gm (by
      linarith only [hs, hG, high f hb, high g hb, high h hb])
  have single := one_large (G := G) hr hu hd hb
  have two := two_large (G := G) hr hu ht hb
  rcases branches f with fx | ⟨fx,fx'⟩
  · rcases branches g with gy | ⟨gy,gy'⟩
    · rcases branches h with hz | ⟨hz,hz'⟩
      · exact standard hr hu hd gm (by linarith only [hs, hG, fx, gy, hz])
      · apply single
        · linarith only [hs, hG, fx, gy, hz, h2]
        · linarith only [hG, f4, g4, hz']
    · rcases branches h with hz | ⟨_,hz'⟩
      · apply single
        · linarith only [hs, hG, fx, gy, hz, g2]
        · linarith only [hG, f4, gy', h4]
      · exact two (by linarith only [hG, f4, gy', hz'])
  · rcases branches g with gy | ⟨_,gy'⟩
    · rcases branches h with hz | ⟨_,hz'⟩
      · apply single
        · linarith only [hs, hG, fx, gy, hz, f2]
        · linarith only [hG, fx', g4, h4]
      · exact two (by linarith only [hG, fx', g4, hz'])
    · exact two (by linarith only [hG, fx', gy', h4])

/-- A loss σ in the moment is harmless whenever rσ is smaller
than half the positive margin. -/
theorem saving {σ : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/8)
    (ht : 13/30 ≤ τ) (hd : 0 ≤ margin r τ) (hσ : 2*r*σ < margin r τ)
    (hs : a+b+c = 1)
    (f : Factor τ β a x) (g : Factor τ β b y) (h : Factor τ β c z) :
    (1-r)*β + r*σ < x+y+z := by
  linarith only [three_groups hr hu ht hd hs f g h, hσ]

/-- The same equal-factor data give equality exactly when the
margin vanishes, throughout the indicated range of heights. -/
theorem endpoint (r : ℝ) (ht : 13/30 ≤ τ) (hu : τ ≤ 1/2) :
    Factor τ (τ-2/15) (1/3) (1/10) ∧
    2*(1/10) < τ-2/15 ∧ τ-2/15 ≤ 4*(1/10) ∧
    3*(1/10) - (1-r)*(τ-2/15) = margin r τ := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith [min_le_right ((2:ℝ) * (1/3) / 5) (8 * (1/3) / 5 - τ)]
  · linarith [le_max_left (0:ℝ) (τ - 2 * (1/3))]
  · linarith
  · linarith
  · unfold margin
    ring

/-- Feasible exponent data above the threshold, without asserting
the existence of Dirichlet polynomials attaining those exponents. -/
theorem barrier (ht : 13/30 < τ) (hu : τ ≤ 1/2)
    (h : margin r τ < 0) :
    Factor τ (τ-2/15) (1/3) (1/10) ∧
    2*(1/10) < τ-2/15 ∧ τ-2/15 ≤ 4*(1/10) ∧
    3*(1/10) < (1-r)*(τ-2/15) := by
  obtain ⟨hf,hx,hy,he⟩ := endpoint r ht.le hu
  exact ⟨hf,hx,hy,by linarith only [he,h]⟩

end GrossCrossings.Directional.OptimalWindow
