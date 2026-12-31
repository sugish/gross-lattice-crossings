import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Descent using the degrees of products of prime-power covers -/

namespace GrossCrossings.Directional.LensCovers34

/-- The degrees of the product covers associated to the Sylow subgroups of a
cyclic group admit an integral linear combination equal to one. -/
theorem degrees {N : ℕ} (hn : 1 < N) :
    ∃ a : ℕ → ℤ, ∑ p ∈ N.primeFactors, a p * (((N / p ^ N.factorization p)^2 : ℕ) : ℤ) = 1 := by
  let D : ℕ → ℤ := fun p => (((N / p ^ N.factorization p)^2 : ℕ) : ℤ)
  have hN : N ≠ 0 := by omega
  have hd (r : ℕ) (hr : r ∈ N.primeFactors) :
      (N.primeFactors.gcd D).natAbs ∣ (N / r ^ N.factorization r)^2 := by
    simpa only [D, Int.natAbs_natCast] using
      Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (f := D) hr)
  have habs : (N.primeFactors.gcd D).natAbs = 1 := by
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hn
    have hpN : p ∣ N :=
      (hp.dvd_of_dvd_pow (hpd.trans (hd r hr))).trans (Nat.ordCompl_dvd N r)
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpN, hN⟩
    exact Nat.not_dvd_ordCompl hp hN (hp.dvd_of_dvd_pow (hpd.trans (hd p hmem)))
  have hg : N.primeFactors.gcd D = 1 := by
    have hnonneg : 0 ≤ N.primeFactors.gcd D := Finset.Int.finsetGcd_nonneg
    omega
  obtain ⟨a, ha⟩ := Finset.gcd_eq_sum_mul N.primeFactors D
  refine ⟨a, ?_⟩
  exact (Finset.sum_congr rfl fun p _ => mul_comm (a p) (D p)).trans (ha.symm.trans hg)

/-- An integral combination of the transfers has rank one. If every element
of rank zero is nilpotent, that combination is a unit, so the transfers
cannot all annihilate a nonzero module element. -/
theorem eq_zero_of_transfers {N : ℕ} (hn : 1 < N)
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (rank : R →+* ℤ) (T : ℕ → R) (x : M)
    (hdeg : ∀ p ∈ N.primeFactors, rank (T p) = (((N / p ^ N.factorization p)^2 : ℕ) : ℤ))
    (hnil : ∀ y : R, rank y = 0 → IsNilpotent y)
    (hkill : ∀ p ∈ N.primeFactors, T p • x = 0) : x = 0 := by
  obtain ⟨a, ha⟩ := degrees hn
  let y : R := ∑ p ∈ N.primeFactors, (a p : R) * T p
  have hy : rank y = 1 := by
    unfold y
    rw [map_sum, ← ha]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_mul, map_intCast, Int.cast_id, hdeg p hp]
  have hny := hnil (1 - y) (by rw [map_sub, map_one, hy, sub_self])
  have hu : IsUnit y := by simpa only [sub_sub_cancel] using hny.isUnit_one_sub
  apply hu.smul_eq_zero.mp
  unfold y
  rw [Finset.sum_smul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mul_smul, hkill p hp, smul_zero]

end GrossCrossings.Directional.LensCovers34
