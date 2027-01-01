import GrossCrossings.Directional.LensModel45

/-! # Relative paths in the chart on a pair of joins -/

namespace GrossCrossings.Directional.LensPaths45

open LensSphere31 LensJoinModel41 LensProductDomain43 LensBased44 LensBridge45

variable {p N n w : ℕ} [NeZero p] [Fintype (C p)] {hd : 2*n+w+1+1 < 4*n}

/-- Equal labels give an invariant homotopy relative to the lower skeleton.
Changing frame along it gives the required equivariant path. -/
theorem paths (C₀ : Chart p N (2*n+w+1) n) (L : Labels p N (2*n+w+1) n hd) :
    LensJoinPaths41.Paths (LensModel45.model (w := w) C₀ L) := by
  classical
  intro a f g hf hg
  obtain ⟨u,hu,_,huf⟩ := hf
  obtain ⟨v,hv,_,hvg⟩ := hg
  obtain ⟨H,hc,hu₁,hl,hr,h₀,h₁,hs⟩ := cls_eq_iff.mp (hu.trans hv.symm)
  let F (z : B p N (2*n+w+1) × unitInterval) := C₀.V z.1 (H z)
  have hF : Continuous F := C₀.path H hc hs
  let D : Set (Pair p N × unitInterval) := {z | z.1 ∈ lowSet p N (2*n+w+1)}
  let lift (z : D) : B p N (2*n+w+1) × unitInterval := (point ⟨z.val.1,z.property⟩,z.val.2)
  have hLift : Continuous lift :=
    (continuous_point.comp (continuous_subtype_val.fst.subtype_mk _)).prodMk
      continuous_subtype_val.snd
  let G (z : Pair p N × unitInterval) := if hz : z ∈ D then F (lift ⟨z,hz⟩) else (0,-1)
  have he (z : D) : G z.val = F (lift z) := dif_pos z.property
  have ev (x : Pair p N) (s : unitInterval) (hx : x ∈ lowSet p N (2*n+w+1)) :
      G (x,s) = C₀.V (point ⟨x,hx⟩) (H (point ⟨x,hx⟩,s)) := he ⟨(x,s),hx⟩
  refine ⟨G,?_,?_,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,
      show D.domRestrict G = F ∘ lift from funext he]
    exact hF.comp hLift
  · intro b c x y s hx hxy
    let X := point ⟨x,hx⟩
    let Y := point ⟨y,hxy.mem_lowSet hx⟩
    have heq : H (Y,s) = H (X,s) := by rw [point_move b c X Y hxy,hr,hl]
    rw [ev y s (hxy.mem_lowSet hx),ev x s hx,heq]
    exact C₀.equiv b c X Y hxy _ (fun h => hs X h s)
  · intro x s hx
    rw [ev x s hx]
    exact (C₀.unit _ _ (fun h => hs _ h s)).trans (hu₁ _)
  · intro x hx
    rw [ev x 0 hx,h₀]
    exact (huf (point ⟨x,hx⟩)).symm
  · intro x hx
    rw [ev x 1 hx,h₁]
    exact (hvg (point ⟨x,hx⟩)).symm
  · intro x s hx h
    have hx' : x ∈ lowSet p N (2*n+w+1) := ⟨hx,by omega⟩
    rw [ev x s hx',hs (point ⟨x,hx'⟩) (show ht x ≤ 2*n-2 by omega) s,C₀.south]

#print axioms paths

end GrossCrossings.Directional.LensPaths45
