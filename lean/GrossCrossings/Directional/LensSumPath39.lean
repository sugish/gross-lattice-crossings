import GrossCrossings.Directional.LensMask39
import GrossCrossings.Directional.LensNormalize39
import GrossCrossings.Directional.LensWedge39
import GrossCrossings.Directional.LensCapped39

/-!
# Comparing folds along two paths of sections

Absence of simultaneous north poles on the compact cylinder supplies a
single cap height. Applying that cap throughout the paths gives a path of
folds whose endpoints represent the original two folded classes.
-/

namespace GrossCrossings.Directional.LensSumPath39

open LensSphere31 LensPoleClass38 LensWedge39

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- A common height works for both families, including an empty base. -/
theorem common_height (hc : IsClosed Z) (u v : unitInterval → Sections p q n Z hs)
    (hu : Continuous u) (hv : Continuous v)
    (hn : ∀ z t, ((u t).val z).2 < 1 ∨ ((v t).val z).2 < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ t z,
      ((u t).val z).2 ≤ a ∨ ((v t).val z).2 ≤ a := by
  let : CompactSpace ↥Z := isCompact_iff_compactSpace.mp hc.isCompact
  have height (w : unitInterval → Sections p q n Z hs) (hw : Continuous w) :
      Continuous (fun r : unitInterval × Z => ((w r.1).val r.2).2) := by
    have h : Continuous (fun t => (w t).val) := continuous_subtype_val.comp hw
    exact ((h.comp continuous_fst).eval continuous_snd).snd
  obtain ⟨a, ha, ha', he⟩ :=
    LensMask39.common (height u hu) (height v hv) (fun r => hn r.2 r.1)
  exact ⟨a, ha, ha', fun t z => he (t,z)⟩

open LensCapped39

/-- A cap leaves each section in its original path component. -/
theorem capped_class {a : ℝ} (ha : 0 < a) (ha' : a < 1) (f : Sections p q n Z hs) :
    ZerothHomotopy.mk (capped ha ha' f) = ZerothHomotopy.mk f := by
  apply LensNormalize39.class_eq
  intro z
  rw [capped_apply]
  exact LensCap39.ne_neg ha ha' _ (f.property.1 z)

/-- The original two sections need only be apart at the endpoints. -/
theorem fold_eq {f g f' g' : Sections p q n Z hs} (hc : IsClosed Z)
    (h : apart f g) (h' : apart f' g')
    (u v : unitInterval → Sections p q n Z hs) (hu : Continuous u) (hv : Continuous v)
    (hu₀ : u 0 = f) (hv₀ : v 0 = g) (hu₁ : u 1 = f') (hv₁ : v 1 = g')
    (hn : ∀ z t, ((u t).val z).2 < 1 ∨ ((v t).val z).2 < 1) :
    ZerothHomotopy.mk (fold f g h) = ZerothHomotopy.mk (fold f' g' h') := by
  subst f g f' g'
  obtain ⟨a, ha, ha', he⟩ := common_height hc u v hu hv hn
  have hd (t : unitInterval) : apart (capped ha ha' (u t)) (capped ha ha' (v t)) :=
    apart_of_height ha ha' (he t)
  let W (t : unitInterval) := fold (capped ha ha' (u t)) (capped ha ha' (v t)) (hd t)
  have hW : Continuous W :=
    continuous_fold (continuous_family ha ha' hu) (continuous_family ha ha' hv) hd
  have h₀ : W 0 = capped ha ha' (fold (u 0) (v 0) h) := fold_capped ha ha' _ _ h
  have h₁ : W 1 = capped ha ha' (fold (u 1) (v 1) h') := fold_capped ha ha' _ _ h'
  have path : Path (W 0) (W 1) := ⟨⟨W, hW⟩, rfl, rfl⟩
  have eq := ZerothHomotopy.sound path
  rwa [h₀, h₁, capped_class ha ha', capped_class ha ha'] at eq

#print axioms common_height
#print axioms capped_class
#print axioms fold_eq

end GrossCrossings.Directional.LensSumPath39
