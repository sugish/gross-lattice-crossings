import GrossCrossings.Directional.LensPaths45
import GrossCrossings.Directional.LensWedges45

/-! # A single family on the product of joins

The same scalar labels and the same chart work simultaneously on all
slots. The relative homotopies only need to stay south through height
2n−2, while each representative is chosen south through height 2n−1.
-/

noncomputable section
namespace GrossCrossings.Directional.LensFamily45

open LensSphere31 LensBased44 LensBridge45 LensJoinModel41 LensModel45
open LensFormal40 LensJoinRealize41 LensProductDomain43 LensJoinDim41

variable {p N n w : ℕ} [NeZero p] [Fintype (C p)] {hd : 2*n+w+1+1 < 4*n}

private theorem south (C₀ : Chart p N (2*n+w+1) n)
    (u : Rep p N (2*n+w+1) n (2*n-2)) (x : B p N (2*n+w+1))
    (hx : u.val x = (0,-1)) : out C₀ u (raw x) = (0,-1) := by
  rw [out_raw, hx, C₀.south]

def family (C₀ : Chart p N (2*n+w+1) n) (L : Labels p N (2*n+w+1) n hd)
    (z : Rep p N (2*n+w+1) n (2*n-2)) (hz : Low z) (hZ : L.send Z = cls z)
    (hp : Pole C₀ z) : Family p N n w where
  model := model C₀ L
  paths := LensPaths45.paths C₀ L
  wedges := LensWedges45.wedges C₀ L
  north := by
    obtain ⟨H,hc,he,hu,h0,h1⟩ := hp
    refine ⟨out C₀ z, ⟨z,hZ.symm,hz,out_raw C₀ z⟩, H,hc,he,hu,h0,?_⟩
    intro x hx
    let y := point ⟨x,hx⟩
    exact (h1 y).trans (out_raw C₀ z y).symm
  left := by
    intro i hi a
    obtain ⟨u,hu,hs⟩ := L.left i (by omega) a
    refine ⟨out C₀ u, ⟨u,hu,?_,out_raw C₀ u⟩,?_⟩
    · intro x hx
      apply hs
      change dim x.val.1.val + dim x.val.2.val < 2*n at hx
      omega
    · intro x hx h
      exact south C₀ u (point ⟨x,hx⟩) (hs _ h)
  right := by
    obtain ⟨u,hu,hs⟩ := L.right
    refine ⟨out C₀ u, ⟨u,hu,?_,out_raw C₀ u⟩,?_⟩
    · intro x hx
      apply hs
      change dim x.val.1.val + dim x.val.2.val < 2*n at hx
      omega
    · intro x hx h
      exact south C₀ u (point ⟨x,hx⟩) (hs _ h)
  extra := by
    intro v ha hb
    obtain ⟨u,hu,hs⟩ := L.extra v ha hb
    refine ⟨out C₀ u, ⟨u,hu,fun x hx => hs x hx.le,out_raw C₀ u⟩,?_⟩
    intro x hx h
    let y : B p N (2*n+w+1) := point ⟨x,hx,by omega⟩
    exact south C₀ u y (hs y h.le)

#print axioms family

end GrossCrossings.Directional.LensFamily45
