import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Binomial expansion for symmetric additive list operations

The target is only an additive commutative monoid. Addition in the
first slot and permutation invariance supply all required identities.
The tail may contain an arbitrary fixed list of further inputs.
-/

namespace GrossCrossings.Directional.LensBorsuk37

open List (replicate)
open Finset (range)

variable {A B : Type*} [AddCommGroup A] [AddCommMonoid B]

/-- Expand a repeated sum without a multiplication on the codomain. -/
theorem expand (Ψ : List A → B)
    (sym : ∀ l l' : List A, l.Perm l' → Ψ l = Ψ l')
    (add : ∀ x y xs, Ψ ((x + y) :: xs) = Ψ (x :: xs) + Ψ (y :: xs))
    (n : ℕ) (u v : A) (xs : List A) :
    Ψ (replicate n (u + v) ++ xs) =
      ∑ i ∈ range (n + 1), n.choose i • Ψ (replicate i u ++ replicate (n - i) v ++ xs) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    have move (z : A) :
        Ψ (z :: (replicate n (u + v) ++ xs)) = Ψ (replicate n (u + v) ++ z :: xs) :=
      sym _ _ List.perm_middle.symm
    rw [List.replicate_succ, List.cons_append, add, move, move, ih, ih,
      Finset.sum_choose_succ_nsmul (fun i j => Ψ (replicate i u ++ replicate j v ++ xs)) n]
    conv_lhs => rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
    · intro i hi
      have := Finset.mem_range.mp hi
      rw [show n + 1 - i = n - i + 1 by omega, List.replicate_succ]
      simp only [List.append_assoc, List.cons_append]
      exact congrArg (n.choose i • ·) (sym _ _ (List.perm_middle.append_left _))
    · intro i _
      rw [List.replicate_succ]
      simp only [List.cons_append]
      exact congrArg (n.choose i • ·) (sym _ _ List.perm_middle)

/-- Vanishing of the ternary expansion follows from annihilation by the
multinomial coefficients, without cancellation of either binomial factor. -/
theorem expand_zero (Ψ : List A → B)
    (sym : ∀ l l' : List A, l.Perm l' → Ψ l = Ψ l')
    (add : ∀ x y xs, Ψ ((x + y) :: xs) = Ψ (x :: xs) + Ψ (y :: xs))
    (t : ℕ) (u v w : A) (xs : List A)
    (term : ∀ j k l : ℕ, k + l + j = t →
      (t.choose j * (t - j).choose k) •
        Ψ (replicate k u ++ replicate l v ++ replicate j w ++ xs) = 0) :
    Ψ (replicate t (u + v + w) ++ xs) = 0 := by
  rw [add_comm (u + v), expand Ψ sym add]
  apply Finset.sum_eq_zero
  intro j hj
  have hjt := Finset.mem_range.mp hj
  rw [sym _ _ (List.perm_append_comm.append_right xs), List.append_assoc,
    expand Ψ sym add, Finset.smul_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have hkt := Finset.mem_range.mp hk
  rw [← mul_smul]
  simpa only [List.append_assoc] using term j k (t - j - k) (by omega)

#print axioms expand
#print axioms expand_zero

end GrossCrossings.Directional.LensBorsuk37
