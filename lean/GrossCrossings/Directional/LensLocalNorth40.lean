import GrossCrossings.Directional.LensLocalSmash40
import GrossCrossings.Directional.LensProduct40

/-! # Identifying a local product with the product of global representatives

Agreement is required only on each slot's own sublevel set. A high slot
forces a distinct low slot, which sends the global product to the south
pole wherever the local product is defined by its exterior value.
-/

namespace GrossCrossings.Directional.LensLocalNorth40

open LensSphere31 LensPoleClass38 LensDescent39 LensProduct40

variable {t m d : ℕ}

/-- A slot above the cap forces some other slot below its budget. -/
theorem low_of_high (dim cost : Fin t → ℕ)
    (hb : ∀ j, (∑ i, dim i) + cost j ≤ m + ∑ i, cost i)
    {j : Fin t} (hj : m < dim j) : ∃ i, i ≠ j ∧ dim i < cost i := by
  by_contra h
  have hs := Finset.sum_le_sum (s := Finset.univ.erase j) (f := cost) (g := dim)
    (fun i hi => le_of_not_gt fun hx => h ⟨i, (Finset.mem_erase.mp hi).1, hx⟩)
  have he := hb j
  rw [← Finset.add_sum_erase _ dim (Finset.mem_univ j),
    ← Finset.add_sum_erase _ cost (Finset.mem_univ j)] at he
  omega

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- The patched product is literally the product of global sections, even
if the local data have arbitrary values outside their domains. -/
theorem eq_product (dim : Fin t → Z → ℕ) (cost : Fin t → ℕ)
    (hd : ∀ i, cost i ≤ m)
    (hbound : ∀ z j, (∑ i, dim i z) + cost j ≤ m + ∑ i, cost i)
    (f : Fin t → Z → E n × ℝ)
    (hsmall : ∀ i z, dim i z < cost i → f i z = (0,-1))
    (s : Fin t → Sections p q n Z hs)
    (he : ∀ i z, dim i z ≤ m → (s i).val z = f i z)
    (F : Sections p q (t*n) Z hs)
    (hF : ∀ z, F.val z = LensLocalSmash40.prod dim m f z) :
    F = product s := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  rw [hF]
  by_cases h : ∀ i, dim i z ≤ m
  · rw [LensLocalSmash40.prod_in dim m f z h, product_apply]
    exact congrArg LensSmash40.smash (funext fun i => (he i z (h i)).symm)
  · rw [LensLocalSmash40.prod_out dim m f z h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    obtain ⟨i, _, hi⟩ := low_of_high (fun i => dim i z) cost (hbound z) (lt_of_not_ge hj)
    exact (product_south_at s z i ((he i z (hi.le.trans (hd i))).trans (hsmall i z hi))).symm

/-- If each global section represents the north class, so does the
local product. The representative sections need not equal the north pole. -/
theorem north_eq (dim : Fin t → Z → ℕ) (hd : d ≤ m)
    (hbound : ∀ z, (∑ i, dim i z) + d ≤ m + ∑ _i : Fin t, d)
    (f : Fin t → Z → E n × ℝ)
    (hsmall : ∀ i z, dim i z < d → f i z = (0,-1))
    (s : Fin t → Sections p q n Z hs)
    (he : ∀ i z, dim i z ≤ m → (s i).val z = f i z)
    (hc : ∀ i, mk (s i) = north n hs)
    (F : Sections p q (t*n) Z hs)
    (hF : ∀ z, F.val z = LensLocalSmash40.prod dim m f z) :
    mk F = north (t*n) hs := by
  rw [eq_product dim (fun _ => d) (fun _ => hd) (fun z _ => hbound z) f hsmall s he F hF]
  have h := class_eq (s := s) (s' := fun _ => pole n hs 1 (by simp)) hc
  rw [product_north] at h
  exact h

#print axioms low_of_high
#print axioms eq_product
#print axioms north_eq

end GrossCrossings.Directional.LensLocalNorth40
