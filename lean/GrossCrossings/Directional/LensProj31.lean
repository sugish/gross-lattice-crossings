import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Projection onto the generator of a cyclic group algebra

The first nonconstant coefficient of a twisted orbit sum detects the
scalar. No cancellation of the integer multiplier in the coefficient ring
is needed. The projection itself works for every scalar.
-/

namespace GrossCrossings.Directional.LensProj31

open Finset

noncomputable section

/-- The basis element corresponding to the additive generator of the cyclic group. -/
def η (R : Type*) [CommRing R] (N : ℕ) : AddMonoidAlgebra R (ZMod N) :=
  AddMonoidAlgebra.single 1 1

variable {R : Type*} [CommRing R] {N : ℕ}

theorem twist_pow (a : R) (N i : ℕ) :
    (a • η R N) ^ i = AddMonoidAlgebra.single (i : ZMod N) (a ^ i) := by
  rw [η, AddMonoidAlgebra.smul_single', mul_one, AddMonoidAlgebra.single_pow,
    nsmul_eq_mul, mul_one]

theorem η_pow (R : Type*) [CommRing R] (N i : ℕ) :
    η R N ^ i = AddMonoidAlgebra.single (i : ZMod N) (1 : R) := by
  simpa only [one_smul, one_pow] using twist_pow (1 : R) N i

theorem twist_period (a : R) (ha : a ^ N = 1) :
    (a • η R N) ^ N = 1 := by
  rw [twist_pow, ha, ZMod.natCast_self]
  rfl

theorem η_period (R : Type*) [CommRing R] (N : ℕ) : η R N ^ N = 1 := by
  simpa only [one_smul] using twist_period (1 : R) (one_pow N)

/-- The i-th coefficient comes from the unique exponent i in the given range. -/
theorem coeff_orbit (a : R) {i : ℕ} (hi : i < N) :
    (∑ j ∈ range N, (a • η R N) ^ j).coeff (i : ZMod N) = a ^ i := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [twist_pow, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  intro j hj hji
  have hne : (j : ZMod N) ≠ (i : ZMod N) := by
    intro he
    apply hji
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hj), ZMod.val_natCast_of_lt hi]
      using congrArg ZMod.val he
  rw [twist_pow, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]

theorem coeff_one (hN : 2 ≤ N) (a : R) :
    (∑ i ∈ range N, (a • η R N) ^ i).coeff 1 = a := by
  simpa only [Nat.cast_one, pow_one] using coeff_orbit a (show 1 < N from hN)

/-- Equality of scaled orbit sums is equivalent to annihilating the first difference. -/
theorem proj_iff (hN : 2 ≤ N) (a : R) (c : ℕ) :
    c • (∑ i ∈ range N, (a • η R N) ^ i) = c • (∑ i ∈ range N, η R N ^ i) ↔
      c • (a - 1) = 0 := by
  rw [smul_sub, sub_eq_zero]
  constructor
  · intro he
    have hh : (∑ i ∈ range N, η R N ^ i).coeff 1 = (1 : R) := by
      simpa only [one_smul] using coeff_one hN (1 : R)
    have hc := congrArg (fun f : AddMonoidAlgebra R (ZMod N) => f.coeff 1) he
    simpa only [AddMonoidAlgebra.coeff_smul_apply, coeff_one hN, hh] using hc
  · intro ha
    have hpow (i : ℕ) : c • (a ^ i) = c • (1 : R) := by
      induction i with
      | zero => rw [pow_zero]
      | succ i ih =>
        rw [pow_succ, ← smul_mul_assoc, ih, smul_mul_assoc, one_mul, ha]
    rw [smul_sum, smul_sum]
    apply sum_congr rfl
    intro i _
    rw [twist_pow, η_pow, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single,
      hpow]

theorem proj_diff_iff (hN : 2 ≤ N) (a : R) (c : ℕ) :
    c • (∑ i ∈ range N, ((a • η R N) ^ i - η R N ^ i)) = 0 ↔
      c • (a - 1) = 0 := by
  rw [sum_sub_distrib, smul_sub, sub_eq_zero, proj_iff hN]

theorem proj (hN : 2 ≤ N) {a : R} {c : ℕ}
    (he : c • (∑ i ∈ range N, (a • η R N) ^ i) = c • (∑ i ∈ range N, η R N ^ i)) :
    c • (a - 1) = 0 :=
  (proj_iff hN a c).mp he

end
end GrossCrossings.Directional.LensProj31
