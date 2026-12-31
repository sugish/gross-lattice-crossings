import GrossCrossings.Directional.LensJoinModel41

/-! # Pulling back a north-pole homotopy to the output slots

The homotopy is defined over every valid pair of join points. Only its
last slice has to match the chosen representative on the low set.
-/

namespace GrossCrossings.Directional.LensJoinNorth41

open LensSphere31 LensFormal40 LensNormalize39 LensJoinModel41 LensLocalPath40
open LensPoleClass38

variable {p N n d w q t : ℕ} [NeZero p] [Fintype (C p)]

def North (M : Model p N n d w) (x : A₀) : Prop :=
  ∃ f, M.rep x f ∧ ∃ H : Pair p N × unitInterval → E n × ℝ,
    ContinuousOn H {z | Good z.1} ∧
    (∀ a b u v s, Good u → MovesBy a b u v →
      H (v,s) = (((a⁻¹*b).val : ℂ) • (H (u,s)).1, (H (u,s)).2)) ∧
    (∀ u, Good u → ∀ s, normSq (H (u,s)) = 1) ∧
    (∀ u, Good u → H (u,0) = (0,1)) ∧
    ∀ u ∈ lowSet p N (d+w+1), H (u,1) = f u

variable {D : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ D → (a • x,b • y) ∈ D}

/-- One homotopy on the join model gives compatible extensions of the
same representative on all slots, independently of their number. -/
theorem north (O : Outputs N t hs) (M : Model p N n d w)
    (h : ∀ z, (∑ i, ht (O.atSlot i z)) ≤ t*d+w)
    {x : A₀} (hv : North M x) : (O.chart M h).ExtendsNorth x := by
  obtain ⟨f, hf, H, hc, he, hu, h₀, h₁⟩ := hv
  refine ⟨fun i => f ∘ O.atSlot i, fun i => ⟨f, hf, rfl⟩, ?_⟩
  intro i
  let F (z : D × unitInterval) := H (O.atSlot i z.1, z.2)
  have hF : Continuous F :=
    hc.comp_continuous (((O.cont i).comp continuous_fst).prodMk continuous_snd)
      (fun z => O.good i z.1)
  have hact (a b : C p) (z : D) (s : unitInterval) :
      F (act hs a b z,s) = (((a⁻¹*b).val : ℂ) • (F (z,s)).1, (F (z,s)).2) :=
    he a b _ _ s (O.good i z) (O.equiv a b z i)
  let g : Sections p q n D hs :=
    ⟨⟨fun z => F (z,1), hF.comp (continuous_id.prodMk continuous_const)⟩,
      fun z => hu _ (O.good i z) 1, fun a b u v hz => hact a b ⟨(u,v),hz⟩ 1⟩
  have path : LensHom39.Hom (pole n hs 1 (by simp)) g := {
    V := fun z => (F z).1
    H := fun z => (F z).2
    hV := hF.fst
    hH := hF.snd
    eV := fun a b u v hz s => congrArg Prod.fst (hact a b ⟨(u,v),hz⟩ s)
    eH := by
      intro a b u v hz s
      have hheight := congrArg Prod.snd (hact a b ⟨(u,v),hz⟩ s)
      exact hheight
    start := fun z => h₀ _ (O.good i z)
    finish := fun _ => rfl
    norm := fun z => hu _ (O.good i z.1) z.2
  }
  exact ⟨g, path.eq.symm, fun z hz => h₁ _ ⟨O.good i z, hz⟩⟩

#print axioms north

end GrossCrossings.Directional.LensJoinNorth41
