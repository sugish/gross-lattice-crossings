import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real bounds for dropping low divisors in the diagonal asymptotic

The geometry-of-numbers bound on the number of points in a subkernel
is an input here. No claim about different minors enters these inequalities.
-/

namespace GrossCrossings.Directional.Diagonal

/-- Multiply the two different slice estimates at factors of a common
divisor d. Both point counts are allowed to include the zero vector. -/
theorem refined_product {X Y R U r q d K : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hU : 0 ≤ U) (hr : 1 ≤ r) (hq : 1 ≤ q) (he : r*q = d)
    (hx : X*r ≤ K*(U^2+U*r)) (hy : Y*q ≤ K*(U^2+U*q))
    (hx' : X*r ≤ K*(r+U*R)) (hy' : Y*q ≤ K*(q+U*R)) :
    d*X*Y ≤ 4*K^2*U^2*(d+U*R) := by
  have hr0 := zero_le_one.trans hr
  have hq0 := zero_le_one.trans hq
  have hd : 0 ≤ d := he ▸ mul_nonneg hr0 hq0
  have hsmall (a b A B : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hB : 0 ≤ B)
      (hab : a*b = d) (hA : A*a ≤ K*(U^2+U*a))
      (hB' : B*b ≤ K*(b+U*R)) (hs : a ≤ U) :
      d*A*B ≤ 4*K^2*U^2*(d+U*R) := by
    have hb0 := zero_le_one.trans hb
    have h₁ : A*a ≤ 4*K*U^2 := by
      linarith only [hA,mul_le_mul_of_nonneg_left hs (mul_nonneg hK hU),
        mul_nonneg hK (sq_nonneg U)]
    have h₂ : B*b ≤ K*(d+U*R) := by
      apply hB'.trans
      rw [← hab]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_left hb0 ha) _) hK
    calc
      _ = (A*a)*(B*b) := by rw [← hab]; ring
      _ ≤ (4*K*U^2)*(K*(d+U*R)) := mul_le_mul h₁ h₂ (mul_nonneg hB hb0) (by positivity)
      _ = _ := by ring
  rcases le_total r U with h|h
  · exact hsmall r q X Y hr hq hY he hx hy' h
  rcases le_total q U with k|k
  · rw [mul_right_comm]
    exact hsmall q r Y X hq hr hX ((mul_comm ..).trans he) hy hx' k
  have h₁ : X*r ≤ 2*K*U*r := by
    linarith only [hx,mul_le_mul_of_nonneg_left h (mul_nonneg hK hU)]
  have h₂ : Y*q ≤ 2*K*U*q := by
    linarith only [hy,mul_le_mul_of_nonneg_left k (mul_nonneg hK hU)]
  calc
    _ = (X*r)*(Y*q) := by rw [← he]; ring
    _ ≤ (2*K*U*r)*(2*K*U*q) := mul_le_mul h₁ h₂ (mul_nonneg hY hq0) (by positivity)
    _ = 4*K^2*U^2*d := by rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hU hR))
      (by positivity)

/-- Insert the factor d/D² from orthogonality. Here E counts collisions
and K includes the divisor and slice constants. -/
theorem divisor_energy {d E D R U K : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hU : 0 ≤ U) (hd : 0 ≤ d)
    (hD : R^2 ≤ 2*D) (he : d*E ≤ K*U^2*(d+U*R)) :
    d*E/D^2 ≤ 4*K*(U/R)^2*(d/R^2+U/R) := by
  have hD' : 0 < D := by nlinarith only [hD,sq_pos_of_pos hR]
  calc
    _ ≤ (K*U^2*(d+U*R))/D^2 := div_le_div_of_nonneg_right he (sq_nonneg D)
    _ ≤ (K*U^2*(d+U*R))/(R^2/2)^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by field_simp; ring

/-- Once Q ≤ U R, summation over the leading minors costs
O(U/R + H²/R) relative to the Th scale. -/
theorem discarded_ratio {R U H Q : ℝ}
    (hR : 0 < R) (hU : 0 < U) (hq : Q ≤ U*R) :
    (1+H^2/U)*(Q/R^2+U/R) ≤ 2*(U/R+H^2/R) := by
  have h : Q/R^2 ≤ U/R := by
    rw [div_le_div_iff₀ (by positivity) hR]
    linarith only [mul_le_mul_of_nonneg_right hq hR.le]
  apply (mul_le_mul_of_nonneg_left (add_le_add_left h (U/R)) (by positivity : 0 ≤ 1+H^2/U)).trans
  apply le_of_eq
  field_simp
  ring

end GrossCrossings.Directional.Diagonal
