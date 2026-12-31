import GrossCrossings.Directional.LensPartial39
import GrossCrossings.Directional.LensWedge39

/-! # Addition on the path components of the actual section space

Two geometric conditions remain explicit: simultaneous disjoint representatives
for any triple, and invariance of the folded class under changes of representatives.
-/

noncomputable section

namespace GrossCrossings.Directional.LensDescent39

open LensSphere31 LensPoleClass38 LensWedge39

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- The actual projection onto path components, with its target named explicitly. -/
def mk (f : Sections p q n Z hs) : Classes p q n Z hs := ZerothHomotopy.mk f

theorem onto : Function.Surjective (mk (n := n) (hs := hs)) :=
  ZerothHomotopy.mk_surjective

section

variable (n : ℕ) (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)

/-- The fold of disjointly supported sections satisfies all partial laws. -/
def wedge : LensPartial39.Partial (Sections p q n Z hs) where
  apart := apart
  fold := fold
  symm := apart.symm
  south := southPole n hs
  apart_south := apart_south
  fold_south := fold_south
  fold_comm := fold_comm
  apart_fold_left := apart_fold_left
  apart_fold_right := apart_fold_right
  fold_assoc := fold_assoc

/-- Allow the three original sections to coincide. Only their new
representatives must be pairwise apart. -/
def Triple : Prop :=
  ∀ f g h : Sections p q n Z hs, ∃ f' g' h',
    mk f' = mk f ∧ mk g' = mk g ∧ mk h' = mk h ∧
    apart f' g' ∧ apart f' h' ∧ apart g' h'

/-- Two admissible pairs representing the same ordered pair of classes
give equal folded classes. -/
def Congruent : Prop :=
  ∀ {f g f' g' : Sections p q n Z hs} (u : apart f g) (v : apart f' g'),
    mk f = mk f' → mk g = mk g' → mk (fold f g u) = mk (fold f' g' v)

end

variable (ht : Triple n hs) (hc : Congruent n hs)

include ht hc in
theorem descent : LensPartial39.Descent (wedge n hs) mk where
  onto := onto
  triple := by
    intro a b c
    obtain ⟨f, rfl⟩ := onto a
    obtain ⟨g, rfl⟩ := onto b
    obtain ⟨h, rfl⟩ := onto c
    exact ht f g h
  congr := fun u v => hc u v

/-- The class of the south pole is zero for this local monoid structure. -/
@[instance_reducible] def monoid : AddCommMonoid (Classes p q n Z hs) :=
  (descent ht hc).monoid

theorem fold_eq {f g : Sections p q n Z hs} (h : apart f g) :
    letI := monoid ht hc
    mk (fold f g h) = mk f + mk g :=
  (descent ht hc).fold_eq h

theorem south_eq :
    letI := monoid ht hc
    south n hs = 0 :=
  (descent ht hc).south_eq

#print axioms monoid
#print axioms fold_eq
#print axioms south_eq

end GrossCrossings.Directional.LensDescent39
