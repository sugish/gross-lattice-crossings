import GrossCrossings.Directional.LensAdvance54
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Module.End

/-! # Iterated signed differences in the reduced-power rows

The sign convention is `step f i = f i - f (i+1)`. Expand over the
integers first, then reduce modulo any modulus.
-/

namespace GrossCrossings.Directional.LensAdvance54

open Finset LensContradiction47

/-- Integer shift by one index. -/
def shiftZ : Module.End ℤ (ℕ → ℤ) where
  toFun f i := f (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftZ_pow (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    (shiftZ^n) f i = f (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shiftZ^n) f (i+1) = _
    rw [ih, show i+1+n = i+n.succ by omega]

theorem step_iterate (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    (step^[n] f) i = ∑ j ∈ range (n+1), (-1 : ℤ)^j * f (i+j) * (n.choose j : ℤ) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    have hs := sum_choose_succ_mul (fun j _ => (-1:ℤ)^j * f (i+j)) n
    refine Eq.trans ?_ (hs.symm.trans ?_)
    · rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [step, pow_succ, Nat.add_assoc i j 1]
      ring
    · apply sum_congr rfl
      intro j _
      exact mul_comm _ _

theorem delta_pow (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    ((1-shiftZ)^n) f i =
      ∑ j ∈ range (n+1), (-1 : ℤ)^j * f (i+j) * (n.choose j : ℤ) := by
  rw [Module.End.pow_apply]
  exact step_iterate n f i

theorem rhs_eq (p : ℕ) (f : ℕ → ℤ) (a i : ℕ) :
    rhs p f a i = red p (step^[(p-1)*a] f) i := by
  unfold red rhs
  rw [step_iterate]
  simp only [red, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]

#print axioms shiftZ_pow
#print axioms step_iterate
#print axioms delta_pow
#print axioms rhs_eq

end GrossCrossings.Directional.LensAdvance54
