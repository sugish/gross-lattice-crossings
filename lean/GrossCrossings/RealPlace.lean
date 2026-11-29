import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real quaternion algebra of the symbol \((-15,-p)\) is a division
algebra for every positive real parameter \(p\). -/

namespace GrossCrossings.RealPlace

abbrev AlgebraAt (p : ℝ) := QuaternionAlgebra ℝ (-15) 0 (-p)

theorem reducedNorm_eq (p : ℝ) (q : AlgebraAt p) :
    (q * star q).re = q.re^2 + 15*q.imI^2 + p*q.imJ^2 + 15*p*q.imK^2 := by
  simp [QuaternionAlgebra.re_mul]
  ring

theorem reducedNorm_pos {p : ℝ} (hp : 0 < p) {q : AlgebraAt p} (hq : q ≠ 0) :
    0 < (q * star q).re := by
  rw [reducedNorm_eq]
  by_cases h : q.re = 0
  · by_cases hi : q.imI = 0
    · by_cases hj : q.imJ = 0
      · have hk : q.imK ≠ 0 := by
          intro hk
          exact hq (QuaternionAlgebra.ext h hi hj hk)
        positivity
      · positivity
    · positivity
  · positivity

/-- Conjugation followed by division by the norm supplies a two-sided inverse. -/
theorem isUnit_of_ne_zero {p : ℝ} (hp : 0 < p) {q : AlgebraAt p} (hq : q ≠ 0) :
    IsUnit q := by
  let n := (q * star q).re
  have hn : n ≠ 0 := (reducedNorm_pos hp hq).ne'
  have hqstar : q * star q = (n : AlgebraAt p) := QuaternionAlgebra.mul_star_eq_coe q
  have hstarq : star q * q = (n : AlgebraAt p) := star_comm_self.trans hqstar
  refine ⟨⟨q, n⁻¹ • star q, ?_, ?_⟩, rfl⟩
  · rw [Algebra.mul_smul_comm, hqstar, QuaternionAlgebra.smul_coe, inv_mul_cancel₀ hn,
      QuaternionAlgebra.coe_one]
  · rw [smul_mul_assoc, hstarq, QuaternionAlgebra.smul_coe, inv_mul_cancel₀ hn,
      QuaternionAlgebra.coe_one]

end GrossCrossings.RealPlace
