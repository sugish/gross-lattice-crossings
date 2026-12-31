import GrossCrossings.Directional.LensIdeal36
import GrossCrossings.Directional.LensIdealRel33
import GrossCrossings.Directional.LensKoszul33
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum

namespace GrossCrossings.Directional.LensTwist36

open Polynomial

/-- Substitute the weight `t` character into the integral identity. The two
terms are multiples of the period relation and the Koszul relation on S c. -/
theorem realize {p b c t : ℕ} [NeZero c] (hp : p.Prime) (hc : Odd c)
    (he : c = 1 + b * (p - 1)) (ht : t * p = c) :
    LensRep33.Realizes c (((p ^ b : ℕ) : ℤ[X]) * (X ^ t - 1)) := by
  obtain ⟨A, B, h⟩ := LensIdeal36.exists_polys hp b
  have hs := congrArg (fun F : ℤ[X] => F.comp (X ^ t)) h
  simp only [mul_comp, add_comp, sub_comp, pow_comp, natCast_comp, X_comp, one_comp,
    ← pow_mul, ht, ← he] at hs
  rw [hs, mul_comm (A.comp _), mul_comm (B.comp _)]
  refine ((LensRep33.realize_period c).mul _).add ?_
  obtain ⟨D, hD⟩ := sub_one_dvd_pow_sub_one (X : ℤ[X]) t
  rw [hD, mul_pow, mul_assoc]
  exact (LensKoszul33.koszul hc).mul _

#print axioms realize

end GrossCrossings.Directional.LensTwist36
