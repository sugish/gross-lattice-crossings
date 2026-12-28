import GrossCrossings.Directional.PartnerScale
import Mathlib.Data.Nat.Totient

/-!
# Restoring the smooth mean on each partner grid

The real parameter I is the integral of the test in the application.
The arithmetic lower bound concerns all rows, independently of the
source weights.
-/

open Finset

namespace GrossCrossings.Directional.PartnerScale
noncomputable section

def unitMass (s : Finset ℕ) (m : ℕ → ℕ) (D : ℕ) : ℝ :=
  ∑ E ∈ s.filter (Nat.Coprime D), (m E : ℝ) * Nat.totient E / E

def smoothMean (s : Finset ℕ) (m : ℕ → ℕ) (x R I : ℝ) (D : ℕ) :=
  x / R ^ 2 * I * unitMass s m D

/-- A possibly shorter actual width x, with fixed comparison constant k.
The nominal power scale belongs to the right-hand side of the estimate. -/
theorem smoothMean_lower (s : Finset ℕ) (m : ℕ → ℕ) {D : ℕ}
    {η R I c k x : ℝ} (hR : 0 < R) (hI : 0 < I) (hc : 0 < c) (hk : 0 < k)
    (hx : k * X η R ≤ x) (hm : c * T R ≤ Real.log R ^ 2 * unitMass s m D) :
    k * I * c * (delta η R * T R) ≤ Real.log R ^ 2 * smoothMean s m x R I D := by
  have ht : 0 < T R := by rw [T_eq hR]; positivity
  have hp : 0 < X η R := by rw [X]; positivity
  have hpos := (mul_pos hk hp).trans_le hx
  calc
    _ = k * X η R / R ^ 2 * I * (c * T R) := by rw [delta]; ring
    _ ≤ x / R ^ 2 * I * (Real.log R ^ 2 * unitMass s m D) :=
      mul_le_mul (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hx (sq_nonneg _)) hI.le) hm
        (mul_pos hc ht).le (by positivity)
    _ = _ := by rw [smoothMean]; ring

end
end GrossCrossings.Directional.PartnerScale
