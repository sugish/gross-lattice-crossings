import GrossCrossings.Directional.LensWedge39
import GrossCrossings.Directional.LensProduct40

/-! # Distribution over a fold in one slot

At each base point one of the two sections in the chosen slot is the south
pole. Its entire product is then the south pole. The other product has the
same input values as the product of the fold at that point.
-/

namespace GrossCrossings.Directional.LensDistribute40

open LensSphere31 LensPoleClass38 LensWedge39 Function

variable {p q n m t : ℕ} [NeZero p] {Z : Set (S q × S q)}
    {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

private theorem fold_at_left {f g : Sections p q n Z hs} (ha : apart f g)
    (z : Z) (hf : f.val z = (0,-1)) : (fold f g ha).val z = g.val z := by
  rw [fold_apply, hf, add_comm (0,-1)]
  apply Prod.ext <;> simp

private theorem fold_at_right {f g : Sections p q n Z hs} (ha : apart f g)
    (z : Z) (hg : g.val z = (0,-1)) : (fold f g ha).val z = f.val z := by
  rw [fold_comm ha]
  exact fold_at_left ha.symm z hg

section

variable (F : (Fin t → Sections p q n Z hs) → Sections p q m Z hs)
    (hsouth : ∀ s z (i : Fin t), (s i).val z = (0,-1) → (F s).val z = (0,-1))

include hsouth in
theorem apart_update (s : Fin t → Sections p q n Z hs) (i : Fin t)
    {f g : Sections p q n Z hs} (ha : apart f g) :
    apart (F (update s i f)) (F (update s i g)) := by
  intro z
  rcases ha z with hf | hg
  · left
    apply hsouth _ z i
    rwa [update_self]
  · right
    apply hsouth _ z i
    rwa [update_self]

theorem fold_update
    (hlocal : ∀ (s s' : Fin t → Sections p q n Z hs) z,
      (∀ j, (s j).val z = (s' j).val z) → (F s).val z = (F s').val z)
    (s : Fin t → Sections p q n Z hs) (i : Fin t)
    {f g : Sections p q n Z hs} (ha : apart f g) :
    F (update s i (fold f g ha)) =
      fold (F (update s i f)) (F (update s i g)) (apart_update F hsouth s i ha) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  have hupdate (u v : Sections p q n Z hs) (hu : u.val z = v.val z) :
      (F (update s i u)).val z = (F (update s i v)).val z := by
    apply hlocal
    intro j
    by_cases h : j = i
    · simpa only [h, update_self] using hu
    · rw [update_of_ne h, update_of_ne h]
  rcases ha z with hf | hg
  · have hf' := hsouth (update s i f) z i (by rwa [update_self])
    rw [fold_at_left _ z hf']
    exact hupdate _ _ (fold_at_left ha z hf)
  · have hg' := hsouth (update s i g) z i (by rwa [update_self])
    rw [fold_at_right _ z hg']
    exact hupdate _ _ (fold_at_right ha z hg)

end

open LensProduct40

/-- Two products are apart when one pair of corresponding inputs is apart. -/
theorem product_apart (s : Fin t → Sections p q n Z hs) (i : Fin t)
    {f g : Sections p q n Z hs} (ha : apart f g) :
    apart (product (update s i f)) (product (update s i g)) :=
  apart_update product product_south_at s i ha

/-- Distribution holds as an equality of sections before taking path components. -/
theorem product_fold (s : Fin t → Sections p q n Z hs) (i : Fin t)
    {f g : Sections p q n Z hs} (ha : apart f g) :
    product (update s i (fold f g ha)) =
      fold (product (update s i f)) (product (update s i g)) (product_apart s i ha) :=
  fold_update product product_south_at (fun _ _ z => product_congr_at z) s i ha

#print axioms product_apart
#print axioms product_fold

end GrossCrossings.Directional.LensDistribute40
