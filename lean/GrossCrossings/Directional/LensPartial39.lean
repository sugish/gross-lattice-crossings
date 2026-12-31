import Mathlib.Algebra.Group.Defs

/-!
# Descent of a partially defined fold to a commutative monoid

The fold only has to be defined on apart representatives. The simultaneous
choice of three representatives is used for associativity, and it allows
repetitions of the same class.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPartial39

/-- The laws on representatives, including both admissible iterated folds. -/
structure Partial (S : Type*) where
  apart : S → S → Prop
  fold : ∀ x y, apart x y → S
  symm : ∀ {x y}, apart x y → apart y x
  south : S
  apart_south : ∀ x, apart x south
  fold_south : ∀ x, fold x south (apart_south x) = x
  fold_comm : ∀ {x y} (h : apart x y), fold x y h = fold y x (symm h)
  apart_fold_left : ∀ {x y z} (hxy : apart x y), apart x z → apart y z →
    apart (fold x y hxy) z
  apart_fold_right : ∀ {x y z}, apart x y → apart x z → ∀ hyz : apart y z,
    apart x (fold y z hyz)
  fold_assoc : ∀ {x y z} (hxy : apart x y) (hxz : apart x z) (hyz : apart y z),
    fold (fold x y hxy) z (apart_fold_left hxy hxz hyz) =
      fold x (fold y z hyz) (apart_fold_right hxy hxz hyz)

variable {S A : Type*}

/-- Separate geometric inputs for the passage to classes. Neither an operation
on classes nor a global compatible choice of representatives is required. -/
structure Descent (P : Partial S) (π : S → A) : Prop where
  onto : Function.Surjective π
  triple : ∀ a b c : A, ∃ x y z : S, π x = a ∧ π y = b ∧ π z = c ∧
    P.apart x y ∧ P.apart x z ∧ P.apart y z
  congr : ∀ {x y x' y' : S} (h : P.apart x y) (h' : P.apart x' y'),
    π x = π x' → π y = π y' → π (P.fold x y h) = π (P.fold x' y' h')

namespace Descent

variable {P : Partial S} {π : S → A} (D : Descent P π)

include D in
private theorem exists_sum (a b : A) :
    ∃ c : A, ∀ {x y : S} (h : P.apart x y), π x = a → π y = b → π (P.fold x y h) = c := by
  obtain ⟨x, y, _, hx, hy, _, hxy, _, _⟩ := D.triple a b b
  exact ⟨π (P.fold x y hxy), fun h hx' hy' =>
    D.congr h hxy (hx'.trans hx.symm) (hy'.trans hy.symm)⟩

/-- The class of an admissible fold does not depend on the chosen pair. -/
def add (a b : A) : A := Classical.choose (D.exists_sum a b)

theorem add_rep {x y : S} (h : P.apart x y) :
    D.add (π x) (π y) = π (P.fold x y h) :=
  (Classical.choose_spec (D.exists_sum (π x) (π y)) h rfl rfl).symm

theorem add_comm (a b : A) : D.add a b = D.add b a := by
  obtain ⟨x, y, _, hx, hy, _, hxy, _, _⟩ := D.triple a b b
  rw [← hx, ← hy, D.add_rep hxy, D.add_rep (P.symm hxy), P.fold_comm hxy]

theorem add_assoc (a b c : A) : D.add (D.add a b) c = D.add a (D.add b c) := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := D.triple a b c
  rw [← hx, ← hy, ← hz, D.add_rep hxy, D.add_rep hyz,
    D.add_rep (P.apart_fold_left hxy hxz hyz), D.add_rep (P.apart_fold_right hxy hxz hyz),
    P.fold_assoc hxy hxz hyz]

theorem add_south (a : A) : D.add a (π P.south) = a := by
  obtain ⟨x, rfl⟩ := D.onto a
  rw [D.add_rep (P.apart_south x), P.fold_south]

/-- Install locally with `letI := D.monoid` to avoid an ambient instance on A. -/
@[instance_reducible] def monoid : AddCommMonoid A where
  add := D.add
  zero := π P.south
  add_comm := D.add_comm
  add_assoc := D.add_assoc
  add_zero := D.add_south
  zero_add := fun a => (D.add_comm _ a).trans (D.add_south a)
  nsmul := @nsmulRec A ⟨π P.south⟩ ⟨D.add⟩

theorem fold_eq {x y : S} (h : P.apart x y) :
    letI := D.monoid
    π (P.fold x y h) = π x + π y :=
  (D.add_rep h).symm

theorem south_eq :
    letI := D.monoid
    π P.south = 0 := rfl

/-- Any total operation that computes the class of every admissible fold
must be the one just constructed. -/
theorem unique_add (f : A → A → A)
    (hf : ∀ {x y : S} (h : P.apart x y), π (P.fold x y h) = f (π x) (π y)) :
    f = D.add := by
  funext a b
  obtain ⟨x, y, _, hx, hy, _, hxy, _, _⟩ := D.triple a b b
  rw [← hx, ← hy, ← hf hxy, D.add_rep hxy]

end Descent

#print axioms Descent.monoid
#print axioms Descent.fold_eq
#print axioms Descent.unique_add

end GrossCrossings.Directional.LensPartial39
