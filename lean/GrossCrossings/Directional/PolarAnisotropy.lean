import GrossCrossings.Directional.MarkedPlane
import GrossCrossings.Directional.PadicBinaryObstruction

/-!
# Anisotropy at the determinant prime in axis coordinates

The adjugate form plus a square decomposes, up to a scalar, into two
copies of the binary norm of discriminant −4d. Their multipliers have
valuations of opposite parity. The change of variables is triangular.
-/

namespace GrossCrossings.Directional.GrossBridge

open Matrix

set_option maxHeartbeats 1500000 in
/-- Complete the square in the last coordinate of the adjugate, then
in the second coordinate of the remaining binary form. Doubling both
sides keeps the identity valid over an arbitrary commutative ring. -/
private theorem polar_squares {R : Type} [CommRing R] (k d c W b v u : ℤ)
    (he : d = 4*k*b-W^2) (x : Fin 3 → R) (a : R) :
    2 * (k : R) * d * (a^2 + x ⬝ᵥ
        (((polar c k W b v u).adjugate.map (fun z => (z : R))) *ᵥ x)) =
    2 * (k : R) * ((((W*u-2*b*v : ℤ) : R) * x 0 +
        ((W*v-2*k*u : ℤ) : R) * x 1 + d * x 2)^2 + d*a^2) +
      ((polar c k W b v u).det : R) *
        ((2 * (k : R) * x 1 - W * x 0)^2 + d * (x 0)^2) := by
  subst d
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
    polar, Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.cons_val,
    Matrix.of_apply]
  push_cast
  ring

/-- The scalar square plus the adjugate form is anisotropic at p when
the leading binary block has determinant d with −d nonsquare modulo p. -/
theorem polar_anisotropic {p : ℕ} [Fact p.Prime] {k d c W b v u : ℤ}
    (hk : 0 < k) (hkp : k < (p : ℤ)) (hd : legendreSym p (-d) = -1)
    (he : d = 4*k*b-W^2) (hdet : (polar c k W b v u).det = 2*(p : ℤ))
    {x : Fin 3 → ℚ_[p]} {a : ℚ_[p]}
    (h : a^2 + x ⬝ᵥ
      (((polar c k W b v u).adjugate.map (fun z => (z : ℚ_[p]))) *ᵥ x) = 0) :
    a = 0 ∧ x = 0 := by
  have hsq := polar_squares k d c W b v u he x a
  rw [h, mul_zero, hdet, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    mul_assoc 2 (k : ℚ_[p]), mul_assoc 2 (p : ℚ_[p]), ← mul_add] at hsq
  have hbin := (mul_eq_zero.mp hsq.symm).resolve_left (by norm_num)
  obtain ⟨hA,ha,hC,h0⟩ := padic_binary_obstruction hk hkp hd hbin
  have hk' : (k : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hk.ne'
  have hd' : (d : ℚ_[p]) ≠ 0 := by
    apply Int.cast_ne_zero.mpr
    rintro rfl
    simp [legendreSym.at_zero] at hd
  rw [h0, mul_zero, sub_zero] at hC
  have h1 := (mul_eq_zero.mp hC).resolve_left (mul_ne_zero (by norm_num) hk')
  rw [h0, h1, mul_zero, mul_zero, zero_add, zero_add] at hA
  have h2 := (mul_eq_zero.mp hA).resolve_left hd'
  refine ⟨ha, funext fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end GrossCrossings.Directional.GrossBridge
