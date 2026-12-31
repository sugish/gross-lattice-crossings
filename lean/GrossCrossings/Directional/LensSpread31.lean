import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Ring

/-!
# Substituting a difference in a homogeneous ideal membership test

At each induction step keep the powers of Z already extracted, so the
total degree is unchanged in every branch.
-/

namespace GrossCrossings.Directional.LensSpread31

theorem spread {R : Type*} [CommRing R] {I : Ideal R} {X Y Z : R} {n : ℕ}
    (hall : ∀ a b c : ℕ, a + b + c = n → X ^ a * Y ^ b * Z ^ c ∈ I) :
    ∀ A B r : ℕ, A + B + r = n → X ^ A * Y ^ B * (Z - X - Y) ^ r ∈ I := by
  have aux : ∀ r a b c : ℕ, a + b + c + r = n →
      X ^ a * Y ^ b * Z ^ c * (Z - X - Y) ^ r ∈ I := by
    intro r
    induction r with
    | zero =>
      intro a b c h
      rw [pow_zero, mul_one]
      exact hall a b c h
    | succ r ih =>
      intro a b c h
      have hz := ih a b (c + 1) (by omega)
      have hx := ih (a + 1) b c (by omega)
      have hy := ih a (b + 1) c (by omega)
      convert I.sub_mem (I.sub_mem hz hx) hy using 1
      ring
  intro A B r hr
  simpa only [pow_zero, mul_one] using aux r A B 0 hr

#print axioms spread

end GrossCrossings.Directional.LensSpread31
