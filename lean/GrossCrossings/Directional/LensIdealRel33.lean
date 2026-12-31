import GrossCrossings.Directional.LensRep33
import GrossCrossings.Directional.LensRel33
import GrossCrossings.Directional.LensSum33
import GrossCrossings.Directional.LensIdeal33
import Mathlib.Tactic.Abel

/-!
# Realized character differences form an ideal

The identity on one copy of the scalar field intertwines weights zero and
`p`. A direct sum adds character differences, swapping the families negates
a difference, and twisting both actions shifts all exponents. Thus the
polynomial identity in `LensIdeal33` applies to actual continuous families.
-/

namespace GrossCrossings.Directional.LensRep33

open Polynomial

variable {p : ℕ} [NeZero p] {P Q : ℤ[X]}

/-- The scalar character has period `p`. -/
theorem realize_period (p : ℕ) [NeZero p] : Realizes p (X ^ p - 1) := by
  refine ⟨Fin 1, Fin 1, inferInstance, inferInstance, fun _ => 0, fun _ => p, ?_, ?_⟩
  · refine ⟨fun _ => LinearEquiv.refl ℂ (Fin 1 → ℂ), continuous_snd, ?_⟩
    intro w x v
    have hw : (w.val : ℂ) ^ p = 1 := (mem_rootsOfUnity' p w.val).mp w.property
    funext i
    change (w.val : ℂ) ^ 0 * v i = (w.val : ℂ) ^ p * v i
    rw [pow_zero, hw]
  · simp [mark]

theorem Realizes.add (hP : Realizes p P) (hQ : Realizes p Q) :
    Realizes p (P + Q) := by
  obtain ⟨I, J, iI, iJ, a, b, hab, rfl⟩ := hP
  obtain ⟨K, L, iK, iL, c, d, hcd, rfl⟩ := hQ
  refine ⟨I ⊕ K, J ⊕ L, inferInstance, inferInstance, Sum.elim a c, Sum.elim b d,
    hab.sum hcd, ?_⟩
  rw [mark_sum, mark_sum]
  abel

theorem Realizes.neg (hP : Realizes p P) : Realizes p (-P) := by
  obtain ⟨I, J, iI, iJ, a, b, hab, rfl⟩ := hP
  exact ⟨J, I, iJ, iI, b, a, hab.symm, (neg_sub _ _).symm⟩

theorem Realizes.mul_X_pow (hP : Realizes p P) (n : ℕ) :
    Realizes p (P * X ^ n) := by
  obtain ⟨I, J, iI, iJ, a, b, hab, rfl⟩ := hP
  refine ⟨I, J, iI, iJ, fun i => a i + n, fun j => b j + n, hab.shift n, ?_⟩
  rw [mark_shift, mark_shift, sub_mul]

theorem Realizes.mul_C (hP : Realizes p P) (z : ℤ) :
    Realizes p (P * C z) := by
  induction z using Int.induction_on with
  | zero =>
    rw [map_zero, mul_zero]
    simpa only [add_neg_cancel] using hP.add hP.neg
  | succ n ih =>
    rw [map_add, map_one, mul_add, mul_one]
    exact ih.add hP
  | pred n ih =>
    rw [map_sub, map_one, mul_sub, mul_one, sub_eq_add_neg]
    exact ih.add hP.neg

/-- Twisting and taking signed sums realizes every polynomial multiple. -/
theorem Realizes.mul (hP : Realizes p P) (Q : ℤ[X]) : Realizes p (P * Q) := by
  induction Q using Polynomial.induction_on' with
  | add A B hA hB =>
    rw [mul_add]
    exact hA.add hB
  | monomial n z =>
    rw [← C_mul_X_pow_eq_monomial, ← mul_assoc]
    exact (hP.mul_C z).mul_X_pow n

/-- A realization of the Koszul difference suffices for the linear relation. -/
theorem realize_linear (hp : p.Prime) (hk : Realizes p ((X - 1) ^ p)) :
    Realizes p ((p : ℤ[X]) * (X - 1)) := by
  obtain ⟨U, V, h⟩ := LensIdeal33.exists_polys hp
  rw [h]
  exact ((realize_period p).mul U).add (hk.mul V)

#print axioms realize_period
#print axioms Realizes.mul
#print axioms realize_linear

end GrossCrossings.Directional.LensRep33
