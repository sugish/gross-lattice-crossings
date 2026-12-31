import GrossCrossings.Directional.LensNil31
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# An integral polynomial identity for a prime cyclic action

In the quotient by the two displayed relations, the class of `X-1`
is nilpotent and `X` is a `p`th root of unity. The nilpotence estimate
kills the class of `p(X-1)`.
-/

namespace GrossCrossings.Directional.LensIdeal33

open Polynomial

/-- The witnesses lie in the integral polynomial ring, without inverting `p`. -/
theorem exists_polys {p : ℕ} (hp : p.Prime) :
    ∃ U V : ℤ[X], (p : ℤ[X]) * (X - 1) = (X ^ p - 1) * U + (X - 1) ^ p * V := by
  let I := Ideal.span ({X ^ p - 1, (X - 1) ^ p} : Set ℤ[X])
  let q := Ideal.Quotient.mk I
  have hx : q (X - 1) ^ p = 0 := by
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
  have hu : (1 + q (X - 1)) ^ p = 1 := by
    have hr : q (X ^ p - 1) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.subset_span (by simp)
    rw [map_sub, map_pow, map_one, sub_eq_zero] at hr
    rwa [map_sub, map_one, add_sub_cancel]
  have hd := LensNil31.pow_dvd_nsmul hp (show IsNilpotent (q (X - 1)) from ⟨p, hx⟩) hu
  rw [hx, zero_dvd_iff, nsmul_eq_mul] at hd
  have hm : (p : ℤ[X]) * (X - 1) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, map_natCast]
    exact hd
  obtain ⟨U, V, he⟩ := Ideal.mem_span_pair.mp hm
  exact ⟨U, V, by rw [← he, mul_comm U, mul_comm V]⟩

#print axioms exists_polys

end GrossCrossings.Directional.LensIdeal33
