import GrossCrossings.Directional.LensBridge45

/-! # From relative representatives in one chart to the local join model -/

noncomputable section
namespace GrossCrossings.Directional.LensModel45

open LensSphere31 LensNormalize39 LensJoinModel41
open LensProductDomain43 LensBased44 LensBridge45

variable {p N n w : ℕ} [NeZero p] [Fintype (C p)] {hd : 2*n+w+1+1 < 4*n}

/-- The model only tests values on the skeleton. Extend by the south pole elsewhere. -/
def out (C₀ : Chart p N (2*n+w+1) n) (u : Rep p N (2*n+w+1) n (2*n-2)) :
    MapTo p N n := by
  classical
  exact fun y => if hy : y ∈ lowSet p N (2*n+w+1) then
    C₀.V (point ⟨y,hy⟩) (u.val (point ⟨y,hy⟩)) else (0,-1)

theorem out_raw (C₀ : Chart p N (2*n+w+1) n) (u : Rep p N (2*n+w+1) n (2*n-2))
    (x : B p N (2*n+w+1)) : out C₀ u (raw x) = C₀.V x (u.val x) := by
  unfold out
  rw [dif_pos (LensBridge45.mem x)]
  rfl

def model (C₀ : Chart p N (2*n+w+1) n) (L : Labels p N (2*n+w+1) n hd) :
    Model p N n (2*n) w where
  rep a f := ∃ u : Rep p N (2*n+w+1) n (2*n-2),
    cls u = L.send a ∧ Low u ∧ ∀ x, f (raw x) = C₀.V x (u.val x)
  exists_rep a := by
    obtain ⟨u,hu,hl⟩ := L.low a
    exact ⟨out C₀ u,u,hu,hl,out_raw C₀ u⟩
  cont _ f h := by
    obtain ⟨u,_,_,hf⟩ := h
    have hc := C₀.path (fun z => u.val z.1) (u.cont.comp continuous_fst)
      (fun x hx _ => u.low x hx)
    have he : (lowSet p N (2*n+w+1)).domRestrict f =
        fun x => C₀.V (point x) (u.val (point x)) := funext fun x => hf (point x)
    rw [continuousOn_iff_continuous_domRestrict,he]
    have hp : Continuous (fun x : ↥(lowSet p N (2*n+w+1)) => (point x,(0 : unitInterval))) :=
      continuous_point.prodMk continuous_const
    exact hc.comp hp
  unit _ _ h x hx := by
    obtain ⟨u,_,_,hf⟩ := h
    let z := point ⟨x,hx⟩
    exact (congrArg normSq (hf z)).trans
      ((C₀.unit z _ (u.low z)).trans (u.unit z))
  low _ _ h x hx ht' := by
    obtain ⟨u,_,hl,hf⟩ := h
    let z : B p N (2*n+w+1) := point ⟨x,hx,by omega⟩
    exact (hf z).trans ((congrArg (C₀.V z) (hl z ht')).trans (C₀.south z))
  equiv _ f h a b x y hx hxy := by
    obtain ⟨u,_,_,hf⟩ := h
    let z := point ⟨x,hx⟩
    let z' := point ⟨y,hxy.mem_lowSet hx⟩
    have he : u.val z' = u.val z := by
      rw [point_move a b z z' hxy,u.rightInv,u.left]
    change f (raw z') = (((a⁻¹*b).val : ℂ) • (f (raw z)).1, (f (raw z)).2)
    rw [hf z',hf z,he]
    exact C₀.equiv a b z z' hxy _ (u.low z)

#print axioms out
#print axioms out_raw
#print axioms model

end GrossCrossings.Directional.LensModel45
