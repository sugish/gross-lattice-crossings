import GrossCrossings.Directional.LensAdvanceDelta54
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic

/-! # A reduced-power step on the right-hand side

Multiplication by the signed difference introduces exactly one more
difference. Combined with the p-1 differences of the next row, this
makes p differences, whose middle coefficients vanish modulo p.
-/

namespace GrossCrossings.Directional.LensAdvance54

open Finset LensContradiction47

variable {p : ℕ}

/-- The p-th finite difference acts as subtraction of the p-step shift. -/
theorem step_prime (hp : p.Prime) (f : ℕ → ℤ) (i : ℕ) :
    red p (step^[p] f) i = red p f i - red p f (i+p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [red, step_iterate, Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [sum_range_succ, sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp [red, ZMod.pow_card, sub_eq_add_neg]
  · intro j hj hj₀
    have hz : (p.choose j : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self hj₀ (mem_range.mp hj))
    rw [hz, mul_zero]

theorem rhs_step (hp : p.Prime) (f : ℕ → ℤ) (a i : ℕ) :
    rhs p (step f) (a+1) i = rhs p f a i - rhs p f a (i+p) := by
  have hp' := hp.pos
  have he : ((p-1)*(a+1)).succ = p+(p-1)*a := by rw [Nat.mul_succ]; omega
  rw [rhs_eq,rhs_eq,rhs_eq, ← Function.iterate_succ_apply, he, Function.iterate_add_apply]
  exact step_prime hp _ i

#print axioms step_prime
#print axioms rhs_step

end GrossCrossings.Directional.LensAdvance54
