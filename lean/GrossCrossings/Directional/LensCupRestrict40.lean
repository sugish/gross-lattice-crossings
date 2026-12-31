import GrossCrossings.Directional.LensCup40
import GrossCrossings.Directional.LensRestrict40
import GrossCrossings.Directional.LensLocalNorth40
import GrossCrossings.Directional.LensLocalData40

/-! # Restricting global and local products of sections

The cup operation is natural even outside the additive range. In that
range the same equality holds for the actual restriction homomorphisms.
For local inputs the comparison with a global product requires global
representatives only on the smaller region.
-/

namespace GrossCrossings.Directional.LensCupRestrict40

open LensSphere31 LensPoleClass38 LensDescent39 LensProduct40 LensCup40
  LensRestrict40 LensLocalSmash40 LensLocalData40 LensZero38

variable {p q n t m : ℕ} [NeZero p] {Z Z' : Set (S q × S q)}
  {hs' : ∀ (a b : C p) x y, (x,y) ∈ Z' → (a • x,b • y) ∈ Z'}

section

variable (h : Z ⊆ Z')
  (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)

theorem sectionMap_product (s : Fin t → Sections p q n Z' hs') :
    sectionMap h hs (product s) = product (fun i => sectionMap h hs (s i)) := by
  exact Subtype.ext (ContinuousMap.ext fun _ => rfl)

/-- The product commutes with restriction on path components. -/
theorem map_cup (x : Fin t → Classes p q n Z' hs') :
    LensRestrict40.map h hs (cup x) = cup (fun i => LensRestrict40.map h hs (x i)) := by
  choose s he using fun i => onto (x i)
  rw [cup_of_reps x s he, map_mk, sectionMap_product]
  exact (cup_of_reps _ (fun i => sectionMap h hs (s i)) fun i => by
    rw [← he i, map_mk]).symm

end

/-- Both sides use the canonical Borsuk additions in the respective ranks. -/
theorem hom_cup (h : Z ⊆ Z') (hc : IsClosed Z) (hc' : IsClosed Z')
    (hin : q < n) (hout : q < t*n)
    (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)
    (hs' : ∀ (a b : C p) x y, (x,y) ∈ Z' → (a • x,b • y) ∈ Z')
    (x : Fin t → Classes p q n Z' hs') :
    hom h hc hc' hout hs hs' (cup x) = cup (fun i => hom h hc hc' hin hs hs' (x i)) :=
  map_cup h hs x

theorem onFaces_cup {r R : ℕ} (hin : q < n) (hout : q < t*n) (hr : r ≤ R)
    (x : Fin t → Classes p q n (region q r) (stable p q r)) :
    onFaces p hout hr (cup x) = cup (fun i => onFaces p hin hr (x i)) :=
  map_cup (region_subset q hr) (stable p q R) x

section

variable {X Y : Type*} (dim : Fin t → X → ℕ) (m : ℕ) (f : Fin t → X → E n × ℝ) (u : Y → X)

/-- Pullback preserves both branches of the local product, including the
constant south pole on the complement of the common domain. -/
theorem prod_comp : (prod dim m f) ∘ u =
    prod (fun i => dim i ∘ u) m (fun i => f i ∘ u) := by
  funext y
  rw [Function.comp_apply]
  by_cases h : ∀ i, dim i (u y) ≤ m
  · rw [prod_in _ _ _ _ h, prod_in _ _ _ _ (show ∀ i, (dim i ∘ u) y ≤ m from h)]
    rfl
  · rw [prod_out _ _ _ _ h, prod_out _ _ _ _ (show ¬∀ i, (dim i ∘ u) y ≤ m from h)]

/-- The prescribed values need only agree on their own sublevel sets. -/
theorem prod_comp_of_eq (g : Fin t → Y → E n × ℝ)
    (he : ∀ i y, dim i (u y) ≤ m → f i (u y) = g i y) :
    (prod dim m f) ∘ u = prod (fun i => dim i ∘ u) m g := by
  rw [prod_comp]
  exact prod_congr _ _ he

end

section

variable (h : Z ⊆ Z')
  (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)

theorem sectionMap_prod (dim : Fin t → Z' → ℕ) (m : ℕ) (f : Fin t → Z' → E n × ℝ)
    (F : Sections p q (t*n) Z' hs') (hF : ∀ z, F.val z = prod dim m f z) (z : Z) :
    (sectionMap h hs F).val z =
      prod (fun i => dim i ∘ Set.inclusion h) m (fun i => f i ∘ Set.inclusion h) z :=
  (hF (Set.inclusion h z)).trans (congrFun (prod_comp dim m f (Set.inclusion h)) z)

/-- A restriction of a local product agrees with the cup of any representatives
on the smaller set that match the prescribed local data there. -/
theorem map_local_cup (dim : Fin t → Z' → ℕ) (cost : Fin t → ℕ)
    (hd : ∀ i, cost i ≤ m)
    (hb : ∀ (z : Z) j, (∑ i, dim i (Set.inclusion h z)) + cost j ≤ m + ∑ i, cost i)
    (f : Fin t → Z' → E n × ℝ)
    (hl : ∀ i (z : Z), dim i (Set.inclusion h z) < cost i → f i (Set.inclusion h z) = (0,-1))
    (s : Fin t → Sections p q n Z hs)
    (he : ∀ i (z : Z), dim i (Set.inclusion h z) ≤ m → (s i).val z = f i (Set.inclusion h z))
    (F : Sections p q (t*n) Z' hs') (hF : ∀ z, F.val z = prod dim m f z) :
    LensRestrict40.map h hs (mk F) = cup (fun i => mk (s i)) := by
  rw [map_mk, cup_mk]
  exact congrArg mk (LensLocalNorth40.eq_product (fun i => dim i ∘ Set.inclusion h) cost hd hb
    (fun i => f i ∘ Set.inclusion h) hl s he _ (sectionMap_prod h hs dim m f F hF))

end

#print axioms map_cup
#print axioms hom_cup
#print axioms onFaces_cup
#print axioms prod_comp
#print axioms map_local_cup

end GrossCrossings.Directional.LensCupRestrict40
