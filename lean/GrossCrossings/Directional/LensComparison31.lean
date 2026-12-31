import GrossCrossings.Directional.LensProj31
import GrossCrossings.Directional.LensNorm31

/-!
# Comparing twisted and untwisted cyclic norm powers

Only the common unit is cancelled. The order of the group and the
integer coefficient of the norm element may be zero divisors.
-/

namespace GrossCrossings.Directional.LensComparison31

open GrossCrossings.Directional.LensProj31 GrossCrossings.Directional.LensNorm31

variable {R : Type*} [CommRing R] {N : ℕ}

/-- Powers agree after multiplication by a common unit precisely when
the integer coefficient annihilates the scalar difference. -/
theorem comparison_iff (hN : 2 ≤ N) (a : R) (ha : a ^ N = 1) (n : ℕ)
    (u : AddMonoidAlgebra R (ZMod N)) (hu : IsUnit u) :
    (1 + S N (a • η R N)) ^ n * u = (1 + S N (η R N)) ^ n * u ↔
      coeff N n • (a - 1) = 0 := by
  have hpos : 0 < N := by omega
  rw [hu.mul_left_inj, one_add_S_pow hpos (twist_period a ha),
    one_add_S_pow hpos (η_period R N), add_right_inj,
    ← nsmul_eq_mul, ← nsmul_eq_mul]
  exact proj_iff hN a (coeff N n)

#print axioms comparison_iff

end GrossCrossings.Directional.LensComparison31
