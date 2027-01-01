import GrossCrossings.Directional.LensTupleAtlas44

/-! # Adding distinct labels to an arbitrary finite parametrization -/

namespace GrossCrossings.Directional.LensThinLabels44

open LensSphere31 LensProductDomain43 LensOrbitBatch40
open LensTupleAtlas44 (tag tag_self tag_ne)

universe u

/-- Label separation preserves the parameter space of the original cover.
The separating functions only read label coordinates. -/
theorem exists_atlas {p N k : ℕ} [Fintype (C p)]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : Type u) [Fintype L] (I : Type) [Finite I]
    (K : I → Set U) (g : I → U → Ambient p N)
    (hK : ∀ i, IsCompact (K i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hcover : ∀ (x : B p N k) (t : unitInterval),
      ∃ i, ∃ z ∈ K i, g i z = emb (x,t)) :
    ∃ J : Type u, ∃ _ : Finite J, ∃ C : J → Chart U (Ambient p N × (L → ℝ)),
      (∀ i (w w' : Ambient p N) (v : L → ℝ),
        (C i).β₀ (w,v) = (C i).β₀ (w',v) ∧ (C i).β₁ (w,v) = (C i).β₁ (w',v)) ∧
      ∀ (x : B p N k) (t : unitInterval) (l l' : L), l ≠ l' →
        ∃ i, ∃ z ∈ (C i).K, (C i).g₀ z = (emb (x,t), tag l) ∧
          (C i).g₁ z = (emb (x,t), tag l') := by
  let J := I × {ll : L × L // ll.1 ≠ ll.2}
  let C : J → Chart U (Ambient p N × (L → ℝ)) := fun i =>
    { K := K i.1
      g₀ := fun z => (g i.1 z, tag i.2.val.1)
      g₁ := fun z => (g i.1 z, tag i.2.val.2)
      β₀ := fun y => y.2 i.2.val.1
      β₁ := fun y => y.2 i.2.val.2
      compact := hK i.1
      hg₀ := (hg i.1).prodMk contDiff_const
      hg₁ := (hg i.1).prodMk contDiff_const
      hb₀ := (contDiff_apply ℝ ℝ i.2.val.1).comp contDiff_snd
      hb₁ := (contDiff_apply ℝ ℝ i.2.val.2).comp contDiff_snd
      h0 := fun _ _ => ⟨tag_self _, tag_ne i.2.property.symm⟩
      h1 := fun _ _ => ⟨tag_ne i.2.property, tag_self _⟩ }
  refine ⟨J, inferInstance, C, fun _ _ _ _ => ⟨rfl,rfl⟩, ?_⟩
  intro x t l l' h
  obtain ⟨i,z,hz,he⟩ := hcover x t
  exact ⟨(i,⟨(l,l'),h⟩),z,hz,Prod.ext he rfl,Prod.ext he rfl⟩

#print axioms exists_atlas

end GrossCrossings.Directional.LensThinLabels44
