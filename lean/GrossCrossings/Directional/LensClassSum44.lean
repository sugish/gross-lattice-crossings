import GrossCrossings.Directional.LensBinary44
import GrossCrossings.Directional.LensPartial39

/-!
# Addition of relative classes on the product of two joins

Disjoint representatives give a partial sum. The triple and uniqueness
conditions let it descend to an associative operation. A relative
nullhomotopy of a suitable folded pair then supplies the additive inverse.
-/

noncomputable section
namespace GrossCrossings.Directional.LensClassSum44

open LensSphere31 LensBased44 LensBinary44

/-- All hypotheses are statements about representatives. No operation
on the quotient is part of the input. -/
structure Laws (p N m n s : ℕ) [Fintype (C p)] : Prop where
  pair : ∀ f g : Rep p N m n s, ∃ u v, Rel f u ∧ Rel g v ∧ Apart u v
  triple : ∀ f g h : Rep p N m n s, ∃ u v w, Rel f u ∧ Rel g v ∧ Rel h w ∧
    Apart u v ∧ Apart u w ∧ Apart v w
  unique : ∀ {f g a b : Rep p N m n s} (h : Apart f g) (k : Apart a b),
    Rel f a → Rel g b → Rel (fold f g h) (fold a b k)
  inverse : ∀ f : Rep p N m n s, ∃ u v : Rep p N m n s, ∃ h : Apart u v,
    Rel f u ∧ Rel (fold u v h) (base p N m n s)

variable {p N m n s : ℕ} [Fintype (C p)]

private def wedge (p N m n s : ℕ) [Fintype (C p)] :
    LensPartial39.Partial (Rep p N m n s) where
  apart := Apart
  fold := fold
  symm := Apart.symm
  south := base p N m n s
  apart_south := apart_base
  fold_south := fold_base
  fold_comm := fold_comm
  apart_fold_left := apart_fold_left
  apart_fold_right := apart_fold_right
  fold_assoc := fold_assoc

theorem onto : Function.Surjective (cls (p := p) (N := N) (m := m) (n := n) (s := s)) :=
  Quotient.mk_surjective

variable (W : Laws p N m n s)

include W in
private theorem descent : LensPartial39.Descent (wedge p N m n s) cls where
  onto := onto
  triple := by
    intro a b c
    obtain ⟨f,rfl⟩ := onto a
    obtain ⟨g,rfl⟩ := onto b
    obtain ⟨h,rfl⟩ := onto c
    obtain ⟨u,v,w,hfu,hgv,hhw,huv,huw,hvw⟩ := W.triple f g h
    exact ⟨u,v,w,(cls_eq_iff.mpr hfu).symm,(cls_eq_iff.mpr hgv).symm,
      (cls_eq_iff.mpr hhw).symm,huv,huw,hvw⟩
  congr := fun h k hf hg =>
    cls_eq_iff.mpr (W.unique h k (cls_eq_iff.mp hf) (cls_eq_iff.mp hg))

private theorem exists_neg (a : Cl p N m n s) :
    ∃ b, (descent W).add b a = cls (base p N m n s) := by
  obtain ⟨f,rfl⟩ := onto a
  obtain ⟨u,v,h,hfu,hb⟩ := W.inverse f
  refine ⟨cls v,?_⟩
  rw [(descent W).add_comm, cls_eq_iff.mpr hfu, (descent W).add_rep (x := u) (y := v) h]
  exact cls_eq_iff.mpr hb

/-- The class of the south pole is zero. Use the instance locally. -/
@[instance_reducible] def group : AddCommGroup (Cl p N m n s) := by
  let _ := (descent W).monoid
  let _ : Neg (Cl p N m n s) := ⟨fun a => (exists_neg W a).choose⟩
  exact {
    (descent W).monoid with
    neg := fun a => (exists_neg W a).choose
    neg_add_cancel := fun a => (exists_neg W a).choose_spec
    zsmul := zsmulRec }

theorem cls_fold {f g : Rep p N m n s} (h : Apart f g) :
    letI := group W
    cls (fold f g h) = cls f + cls g :=
  ((descent W).add_rep (x := f) (y := g) h).symm

theorem cls_base :
    letI := group W
    cls (base p N m n s) = 0 := rfl

#print axioms group
#print axioms cls_fold
#print axioms cls_base

end GrossCrossings.Directional.LensClassSum44
