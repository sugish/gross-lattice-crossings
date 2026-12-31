import GrossCrossings.Directional.LensBorsuk39

/-! # Naturality of Borsuk addition under restriction

Restriction and its functorial laws on classes need no rank or closedness
assumption. In the stable range the restriction preserves the canonical
addition because it commutes with the fold on disjoint representatives.
-/

noncomputable section

namespace GrossCrossings.Directional.LensRestrict40

open LensSphere31 LensPoleClass38 LensWedge39 LensDescent39 LensBorsuk39 LensZero38

variable {p q n : ℕ} [NeZero p] {Z Z' Z'' : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}
  {hs' : ∀ (a b : C p) x y, (x,y) ∈ Z' → (a • x,b • y) ∈ Z'}
  {hs'' : ∀ (a b : C p) x y, (x,y) ∈ Z'' → (a • x,b • y) ∈ Z''}

private def inc (h : Z ⊆ Z') : ContinuousMap ↥Z ↥Z' :=
  ⟨fun z => ⟨z.val,h z.property⟩, continuous_subtype_val.subtype_mk _⟩

section

variable (h : Z ⊆ Z')
  (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)

/-- Pull back the section by the inclusion of invariant regions. -/
def sectionMap (f : Sections p q n Z' hs') : Sections p q n Z hs :=
  ⟨f.val.comp (inc h), fun z => f.property.1 (inc h z),
    fun a b x y hz => f.property.2 a b x y (h hz)⟩

theorem sectionMap_apply (f : Sections p q n Z' hs') (z : Z) :
    (sectionMap h hs f).val z = f.val ⟨z.val,h z.property⟩ := rfl

theorem continuous_sectionMap :
    Continuous (sectionMap (n := n) (hs' := hs') h hs) := by
  have hf : Continuous fun f : Sections p q n Z' hs' => f.val.comp (inc h) :=
    (ContinuousMap.continuous_precomp (inc h)).comp continuous_subtype_val
  exact hf.subtype_mk _

/-- Restriction on path components, obtained by restricting each path. -/
def map : Classes p q n Z' hs' → Classes p q n Z hs :=
  ZerothHomotopy.lift (fun f : Sections p q n Z' hs' => mk (sectionMap h hs f))
    (fun _ _ γ => ZerothHomotopy.sound (γ.map (continuous_sectionMap h hs)))

theorem map_mk (f : Sections p q n Z' hs') :
    map h hs (mk f) = mk (sectionMap h hs f) := rfl

theorem map_north : map h hs (north n hs') = north n hs := rfl

theorem map_south : map h hs (south n hs') = south n hs := rfl

theorem map_id (a : Classes p q n Z hs) : map (Set.Subset.refl Z) hs a = a := by
  obtain ⟨f, rfl⟩ := onto a
  rfl

theorem map_comp (h' : Z' ⊆ Z'')
    (hs' : ∀ (a b : C p) x y, (x,y) ∈ Z' → (a • x,b • y) ∈ Z')
    (a : Classes p q n Z'' hs'') : map h hs (map h' hs' a) = map (h.trans h') hs a := by
  obtain ⟨f, rfl⟩ := onto a
  rfl

theorem apart_map {f g : Sections p q n Z' hs'} (ha : apart f g) :
    apart (sectionMap h hs f) (sectionMap h hs g) := fun z => ha (inc h z)

theorem sectionMap_fold {f g : Sections p q n Z' hs'} (ha : apart f g) :
    sectionMap h hs (fold f g ha) =
      fold (sectionMap h hs f) (sectionMap h hs g) (apart_map h hs ha) := by
  exact Subtype.ext (ContinuousMap.ext fun _ => rfl)

end

section

variable (h : Z ⊆ Z') (hc : IsClosed Z) (hc' : IsClosed Z') (hq : q < n)
  (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)
  (hs' : ∀ (a b : C p) x y, (x,y) ∈ Z' → (a • x,b • y) ∈ Z')

/-- Restriction preserves Borsuk addition on the actual path components. -/
def hom :
    letI := addition hc hq hs
    letI := addition hc' hq hs'
    Classes p q n Z' hs' →+ Classes p q n Z hs := by
  letI := addition hc hq hs
  letI := addition hc' hq hs'
  refine { toFun := map h hs, map_zero' := ?_, map_add' := ?_ }
  · exact map_south h hs
  · intro a b
    obtain ⟨f, rfl⟩ := onto a
    obtain ⟨g, rfl⟩ := onto b
    obtain ⟨f',g',_,ef,eg,_,ha,_⟩ := LensTriple39.triple hc' hq f g g
    rw [← ef, ← eg, ← fold_add hc' hq ha, map_mk, sectionMap_fold h hs ha,
      fold_add hc hq (apart_map h hs ha), map_mk, map_mk]

theorem hom_mk (f : Sections p q n Z' hs') :
    hom h hc hc' hq hs hs' (mk f) = mk (sectionMap h hs f) := rfl

theorem hom_north : hom h hc hc' hq hs hs' (north n hs') = north n hs := rfl

theorem hom_south : hom h hc hc' hq hs hs' (south n hs') = south n hs := rfl

end

variable {r R : ℕ}

theorem region_subset (q : ℕ) (hr : r ≤ R) : region q R ⊆ region q r := by
  rintro ⟨x,y⟩ h
  exact (mem_iff x y).mpr (hr.trans ((mem_iff x y).mp h))

/-- Larger vanishing orders cut out smaller regions. -/
def onFaces (p : ℕ) [NeZero p] (hq : q < n) (hr : r ≤ R) :
    letI := addition (closed q R) hq (stable p q R)
    letI := addition (closed q r) hq (stable p q r)
    Classes p q n (region q r) (stable p q r) →+
      Classes p q n (region q R) (stable p q R) :=
  hom (region_subset q hr) (closed q R) (closed q r) hq (stable p q R) (stable p q r)

theorem onFaces_north (p : ℕ) [NeZero p] (hq : q < n) (hr : r ≤ R) :
    onFaces p hq hr (north n (stable p q r)) = north n (stable p q R) := rfl

theorem onFaces_south (p : ℕ) [NeZero p] (hq : q < n) (hr : r ≤ R) :
    onFaces p hq hr (south n (stable p q r)) = south n (stable p q R) := rfl

#print axioms hom
#print axioms hom_north
#print axioms hom_south
#print axioms onFaces

end GrossCrossings.Directional.LensRestrict40
