import GrossCrossings.Directional.LensClassSum44
import GrossCrossings.Directional.LensWedgeUnique44
import GrossCrossings.Directional.LensTripleChoice44
import GrossCrossings.Directional.LensBasedInverse44
import GrossCrossings.Directional.LensFoldSum44

/-! # Relative cohomotopy on the two-factor skeleton

The room inequality is the only geometric hypothesis needed for the
abelian group structure. The group law evaluates finite folds, so a
labelled transfer along the cyclic cover really is multiplication by p.
-/

noncomputable section
namespace GrossCrossings.Directional.LensAddition44

open LensSphere31 LensBased44 LensBinary44 LensClassSum44

theorem laws (p N m n s : ℕ) [Fintype (C p)] (hd : m+1 < 4*n) :
    Laws p N m n s where
  pair f g := by
    obtain ⟨u,v,w,hu,hv,_,huv,_⟩ := LensTripleChoice44.triple hd f g g
    exact ⟨u,v,hu,hv,huv⟩
  triple := LensTripleChoice44.triple hd
  unique := fun h k hf hg => LensWedgeUnique44.unique hd h k hf hg
  inverse := LensBasedInverse44.inverse (by omega)

@[instance_reducible] def addition (p N m n s : ℕ) [Fintype (C p)] (hd : m+1 < 4*n) :
    AddCommGroup (Cl p N m n s) := group (laws p N m n s hd)

variable {p N m n s : ℕ} [Fintype (C p)]

theorem sum (hd : m+1 < 4*n) {ι : Type*} [Fintype ι] (F : ι → Rep p N m n s)
    (hap : ∀ i j, i ≠ j → Apart (F i) (F j)) (u : Rep p N m n s)
    (hu : ∀ x, u.val x = (0,-1) + ∑ i, ((F i).val x - (0,-1))) :
    letI := addition p N m n s hd
    cls u = ∑ i, cls (F i) := by
  let _ := addition p N m n s hd
  have W := laws p N m n s hd
  exact LensFoldSum44.fold_sum (fun v : Rep p N m n s => cls v)
    (cls_base W) (fun _ _ h => cls_fold W h) F hap u hu

theorem copies [NeZero p] (hd : m+1 < 4*n) {f g : Rep p N m n s}
    (F : C p → Rep p N m n s) (hF : ∀ i, Rel f (F i))
    (hap : ∀ i j, i ≠ j → Apart (F i) (F j)) (u : Rep p N m n s)
    (hu : ∀ x, u.val x = (0,-1) + ∑ i, ((F i).val x - (0,-1))) (hg : Rel u g) :
    letI := addition p N m n s hd
    cls g = p • cls f := by
  let _ := addition p N m n s hd
  have heq (i : C p) : cls (F i) = cls f := (cls_eq_iff.mpr (hF i)).symm
  calc
    cls g = cls u := (cls_eq_iff.mpr hg).symm
    _ = ∑ i, cls (F i) := sum hd F hap u hu
    _ = ∑ _ : C p, cls f := Finset.sum_congr rfl (fun i _ => heq i)
    _ = p • cls f := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        show Nat.card (C p) = p from Complex.card_rootsOfUnity p]

#print axioms laws
#print axioms addition
#print axioms sum
#print axioms copies

end GrossCrossings.Directional.LensAddition44
