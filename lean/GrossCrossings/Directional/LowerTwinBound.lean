import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Product bound for two diagonal summands

The two mixed terms together cost at most 8 U³/R. The lower-order
product retains its dependence on the smaller scale and the first
minimum, so either exceptional range saves a factor K.
-/

namespace GrossCrossings.Directional.LowerTwinBound

variable {U R r s lam mu K : ℝ}

theorem product_explicit (hu : 0 ≤ U) (hR : 0 < R) (hr : 0 < r) (hs : 0 < s)
    (hrs : R^2/2 ≤ r*s) (hrR : r ≤ 2*R)
    (hl : 1 ≤ lam) (hm : R*lam/(4*r) ≤ mu) :
    (U^2/r + U/lam)*(U^2/s + U/mu) ≤
      2*U^4/R^2 + 8*U^3/R + 4*U^2*r/(R*lam^2) := by
  have hl' : 0 < lam := zero_lt_one.trans_le hl
  have hm' : 0 < mu := lt_of_lt_of_le (by positivity) hm
  have h0 : 1/(r*s) ≤ 2/R^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hrs]
  have hrm : R*lam ≤ mu*(4*r) := (div_le_iff₀ (by positivity)).mp hm
  have h1 : 1/(r*mu) ≤ 4/R := by
    rw [div_le_div_iff₀ (by positivity) hR]
    linarith only [hrm, mul_le_mul_of_nonneg_left hl hR.le]
  have h2 : 1/(lam*s) ≤ 4/R := by
    rw [div_le_div_iff₀ (by positivity) hR]
    apply (mul_le_mul_iff_left₀ hR).mp
    linarith only [hrs, mul_le_mul_of_nonneg_right hrR hs.le,
      mul_le_mul_of_nonneg_right hl (mul_pos hR hs).le]
  have h3 : 1/(lam*mu) ≤ 4*r/(R*lam^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hrm hl'.le]
  calc
    _ = U^4*(1/(r*s)) + U^3*(1/(r*mu)) + U^3*(1/(lam*s)) +
        U^2*(1/(lam*mu)) := by ring
    _ ≤ U^4*(2/R^2) + U^3*(4/R) + U^3*(4/R) + U^2*(4*r/(R*lam^2)) := by
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h0 (by positivity))
        (mul_le_mul_of_nonneg_left h1 (by positivity)))
        (mul_le_mul_of_nonneg_left h2 (by positivity)))
        (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = _ := by ring

theorem product_bound (hu : 0 ≤ U) (hR : 0 < R) (hr : 0 < r) (hs : 0 < s)
    (hrs : R^2/2 ≤ r*s) (hrR : r ≤ 2*R)
    (hl : 1 ≤ lam) (hm : R*lam/(4*r) ≤ mu) :
    (U^2/r + U/lam)*(U^2/s + U/mu) ≤
      8*(U^4/R^2 + U^3/R + U^2*r/(R*lam^2)) := by
  refine (product_explicit hu hR hr hs hrs hrR hl hm).trans ?_
  have hl' : 0 < lam := zero_lt_one.trans_le hl
  rw [show 2*U^4/R^2 = 2*(U^4/R^2) by ring,
    show 8*U^3/R = 8*(U^3/R) by ring,
    show 4*U^2*r/(R*lam^2) = 4*(U^2*r/(R*lam^2)) by ring]
  linarith only [show 0 ≤ U^4/R^2 by positivity, show 0 ≤ U^2*r/(R*lam^2) by positivity]

theorem tail_factor (hR : 0 < R) (hrR : r ≤ 2*R) (hl : 1 ≤ lam)
    (hk : 1 ≤ K) (hor : r ≤ R/K ∨ K ≤ lam) :
    r/(R*lam^2) ≤ 2/K := by
  have hl' : 0 < lam := zero_lt_one.trans_le hl
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hs : lam ≤ lam^2 := by nlinarith only [mul_le_mul_of_nonneg_right hl hl'.le]
  rw [div_le_div_iff₀ (by positivity) hk']
  rcases hor with h | h
  · linarith only [(le_div_iff₀ hk').mp h, hR,
      mul_le_mul_of_nonneg_left (hl.trans hs) hR.le]
  · linarith only [mul_le_mul_of_nonneg_right hrR hk'.le,
      mul_le_mul_of_nonneg_left (h.trans hs) hR.le]

theorem product_tail (hu : 0 ≤ U) (hR : 0 < R) (hr : 0 < r) (hs : 0 < s)
    (hrs : R^2/2 ≤ r*s) (hrR : r ≤ 2*R)
    (hl : 1 ≤ lam) (hm : R*lam/(4*r) ≤ mu)
    (hk : 1 ≤ K) (hor : r ≤ R/K ∨ K ≤ lam) :
    (U^2/r + U/lam)*(U^2/s + U/mu) ≤ 2*U^4/R^2 + 8*U^3/R + 8*U^2/K := by
  refine (product_explicit hu hR hr hs hrs hrR hl hm).trans (add_le_add le_rfl ?_)
  calc
    _ = 4*U^2*(r/(R*lam^2)) := by ring
    _ ≤ 4*U^2*(2/K) := mul_le_mul_of_nonneg_left (tail_factor hR hrR hl hk hor) (by positivity)
    _ = _ := by ring

end GrossCrossings.Directional.LowerTwinBound
