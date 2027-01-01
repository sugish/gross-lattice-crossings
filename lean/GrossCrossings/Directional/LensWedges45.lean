import GrossCrossings.Directional.LensModel45
import GrossCrossings.Directional.LensJoinPaths41

/-! # Separated representatives in a single chart on the join sublevel -/

namespace GrossCrossings.Directional.LensWedges45

open LensSphere31 LensBased44 LensBinary44 LensAddition44 LensBridge45 LensModel45

variable {p N n w : ℕ} [NeZero p] [Fintype (C p)] {hd : 2*n+w+1+1 < 4*n}

private theorem south_right (v : E n × ℝ) : v + (0,-1) + (0,1) = v := by
  apply Prod.ext <;> simp

private theorem south_left (v : E n × ℝ) : (0,-1) + v + (0,1) = v := by
  rw [add_comm (0,-1), south_right]

/-- Separation preserves all south values, including the extra layer.
The chart carries the fold to the fold because one input is always south. -/
theorem wedges (C₀ : Chart p N (2*n+w+1) n) (L : Labels p N (2*n+w+1) n hd) :
    LensJoinPaths41.Wedges (model (w := w) C₀ L) := by
  intro a b
  let _ := addition p N (2*n+w+1) n (2*n-2) hd
  obtain ⟨f,hf,hfl⟩ := L.low a
  obtain ⟨g,hg,hgl⟩ := L.low b
  let F (i : Multiplicative (ZMod 2)) := if i.toAdd = 0 then f else g
  obtain ⟨G,hrel,hsep,hfix⟩ := LensTripleChoice44.choose hd F
  let u := G (.ofAdd 0)
  let v := G (.ofAdd 1)
  have hu : cls u = L.send a :=
    (cls_eq_iff.mpr (show Rel f u from hrel (.ofAdd 0))).symm.trans hf
  have hv : cls v = L.send b :=
    (cls_eq_iff.mpr (show Rel g v from hrel (.ofAdd 1))).symm.trans hg
  have hlu : Low u := fun x hx => hfix (.ofAdd 0) x (hfl x hx)
  have hlv : Low v := fun x hx => hfix (.ofAdd 1) x (hgl x hx)
  have huv : Apart u v := hsep (.ofAdd 0) (.ofAdd 1) (by decide)
  have hk : cls (fold u v huv) = L.send (a+b) := by
    calc
      cls (fold u v huv) = cls u + cls v :=
        LensClassSum44.cls_fold (laws p N (2*n+w+1) n (2*n-2) hd) huv
      _ = L.send (a+b) := by rw [hu, hv, map_add]
  have hlk : Low (fold u v huv) := by
    intro x hx
    rw [fold_apply, hlv x hx, south_right, hlu x hx]
  refine ⟨out C₀ u, out C₀ v, out C₀ (fold u v huv),
    ⟨u,hu,hlu,out_raw C₀ u⟩, ⟨v,hv,hlv,out_raw C₀ v⟩,
    ⟨_,hk,hlk,out_raw C₀ (fold u v huv)⟩, ?_⟩
  intro x hx
  let y := point (m := 2*n+w+1) ⟨x,hx⟩
  rw [← show raw y = x from rfl, out_raw, out_raw, out_raw, fold_apply]
  rcases huv y with h | h
  · rw [h, C₀.south, south_left, south_left]
    exact ⟨Or.inl rfl, rfl⟩
  · rw [h, C₀.south, south_right, south_right]
    exact ⟨Or.inr rfl, rfl⟩

#print axioms wedges

end GrossCrossings.Directional.LensWedges45
