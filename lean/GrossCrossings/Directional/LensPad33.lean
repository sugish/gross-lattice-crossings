import GrossCrossings.Directional.LensIdealRel33
import GrossCrossings.Directional.LensMark33
import Mathlib.Tactic.Ring

/-!
A virtual relation is witnessed by a genuine family of isomorphisms.
Reindexing matching multisets leaves a single common representation.
-/

namespace GrossCrossings.Directional.LensRep33

open Polynomial

theorem pad_common {p : ℕ} [NeZero p] (h : Realizes p ((p : ℤ[X]) * (X - 1))) :
    ∃ (I : Type) (_ : Fintype I) (a : I → ℕ),
      Rel p (Sum.elim (fun _ : Fin p => 0) a) (Sum.elim (fun _ : Fin p => 1) a) := by
  obtain ⟨I, J, hI, hJ, a, b, hab, hmark⟩ := h
  let zero : Fin p → ℕ := fun _ => 0
  let one : Fin p → ℕ := fun _ => 1
  have heq : mark (Sum.elim zero b) = mark (Sum.elim one a) := by
    unfold zero one
    rw [mark_sum, mark_sum, mark_const, mark_const, pow_zero, pow_one, mul_one]
    rw [show mark b = (p : ℤ[X]) * (X - 1) + mark a from sub_eq_iff_eq_add.mp hmark]
    ring
  obtain ⟨e, he⟩ := equiv_of_mark _ _ heq
  exact ⟨I, hI, a, ((Rel.refl zero).sum hab).trans (Rel.equiv e he)⟩

#print axioms pad_common

end GrossCrossings.Directional.LensRep33
