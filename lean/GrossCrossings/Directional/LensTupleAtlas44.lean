import GrossCrossings.Directional.LensAtlasPair43
import GrossCrossings.Directional.LensProductDomain43

/-! # A finite atlas for distinct labels over the product skeleton -/

noncomputable section

namespace GrossCrossings.Directional.LensTupleAtlas44

open LensSphere31 LensProductDomain43 LensOrbitBatch40
open scoped Classical

/-- The coordinate vector for a label. -/
def tag {L : Type*} (l i : L) : ℝ := if i = l then 1 else 0

@[simp] theorem tag_self {L : Type*} (l : L) : tag l l = 1 := by simp [tag]

theorem tag_ne {L : Type*} {l i : L} (h : i ≠ l) : tag l i = 0 := if_neg h

/-- An original chart and an ordered pair of distinct labels. -/
abbrev I (p N : ℕ) (L : Type*) :=
  LensAtlasPair43.I p N × {ll : L × L // ll.1 ≠ ll.2}

theorem finite_I (p N : ℕ) (L : Type*) [Fintype (C p)] [Fintype L] :
    Finite (I p N L) := by infer_instance

/-- Both maps use the first parametrization of the same original chart.
Only their label coordinates differ. -/
def atlas (p N k : ℕ) (L : Type*) [Fintype (C p)] [Fintype L] (i : I p N L) :
    Chart (LensAtlasPair43.U k) (Ambient p N × (L → ℝ)) where
  K := (LensAtlasPair43.atlas p N k i.1).K
  g₀ z := ((LensAtlasPair43.atlas p N k i.1).g₀ z, tag i.2.val.1)
  g₁ z := ((LensAtlasPair43.atlas p N k i.1).g₀ z, tag i.2.val.2)
  β₀ y := y.2 i.2.val.1
  β₁ y := y.2 i.2.val.2
  compact := (LensAtlasPair43.atlas p N k i.1).compact
  hg₀ := (LensAtlasPair43.atlas p N k i.1).hg₀.prodMk contDiff_const
  hg₁ := (LensAtlasPair43.atlas p N k i.1).hg₀.prodMk contDiff_const
  hb₀ := (contDiff_apply ℝ ℝ i.2.val.1).comp contDiff_snd
  hb₁ := (contDiff_apply ℝ ℝ i.2.val.2).comp contDiff_snd
  h0 _ _ := ⟨tag_self _, tag_ne i.2.property.symm⟩
  h1 _ _ := ⟨tag_ne i.2.property, tag_self _⟩

variable {p N k : ℕ} {L : Type*} [Fintype (C p)] [Fintype L]

/-- The two separating functions ignore the ambient point everywhere. -/
theorem beta_ambient (k : ℕ) (i : I p N L) (x x' : Ambient p N) (y : L → ℝ) :
    (atlas p N k L i).β₀ (x,y) = (atlas p N k L i).β₀ (x',y) ∧
    (atlas p N k L i).β₁ (x,y) = (atlas p N k L i).β₁ (x',y) :=
  ⟨rfl, rfl⟩

/-- A nonidentity translation supplies a first-chart parameter for every point. -/
theorem cover_of_ne (g : C p) (hg : g ≠ 1) (x : B p N k) (t : unitInterval)
    (l l' : L) (h : l ≠ l') :
    ∃ i : I p N L, ∃ z ∈ (atlas p N k L i).K,
      (atlas p N k L i).g₀ z = (emb (x,t), tag l) ∧
      (atlas p N k L i).g₁ z = (emb (x,t), tag l') := by
  obtain ⟨i,z,hz,hz0,_⟩ :=
    LensAtlasPair43.cover x.val.1 x.val.2 x.property t g hg
  exact ⟨(i,⟨(l,l'),h⟩),z,hz,Prod.ext hz0 rfl,Prod.ext hz0 rfl⟩

theorem cover [Nontrivial (C p)] (x : B p N k) (t : unitInterval)
    (l l' : L) (h : l ≠ l') :
    ∃ i : I p N L, ∃ z ∈ (atlas p N k L i).K,
      (atlas p N k L i).g₀ z = (emb (x,t), tag l) ∧
      (atlas p N k L i).g₁ z = (emb (x,t), tag l') := by
  obtain ⟨g, hg⟩ := exists_ne (1 : C p)
  exact cover_of_ne g hg x t l l' h

#print axioms finite_I
#print axioms atlas
#print axioms beta_ambient
#print axioms cover

end GrossCrossings.Directional.LensTupleAtlas44
