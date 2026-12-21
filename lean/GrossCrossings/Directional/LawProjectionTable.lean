import GrossCrossings.Directional.LawLayerDef

/-!
# A finite box for the projected layers

For every admitted label, completing either square gives strict
coordinate bounds below the layer d / 8. In particular the full
primitive-lift search has no binary coordinates outside this box.
-/

namespace GrossCrossings.Directional.LongAxis

theorem proj_squares {d k W b x y : ℤ} (hd : 3 ≤ d)
    (he : d = 4*k*b-W^2) (hk : 0 < k) (hb : k ≤ b)
    (hm : 8*(b*x^2-W*x*y+k*y^2) < d) :
    2*x^2 < k ∧ 2*y^2 < b := by
  have hp : 0 < d := by omega
  constructor
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [congrArg (fun z => z*x^2) he, sq_nonneg (2*k*y-W*x),
      mul_lt_mul_of_pos_left hm hk]
  · apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [congrArg (fun z => z*y^2) he, sq_nonneg (2*b*x-W*y),
      mul_lt_mul_of_pos_left hm (hk.trans_le hb)]

theorem proj_bounds {r d x y : ℤ} {A : ShortLabel} (hd : 3 ≤ d) (hd' : d < 300)
    (ha : A ∈ labels r d) (hm : 0 < proj A x y) (hm' : 8*proj A x y < d) :
    |x| ≤ 2 ∧ |y| ≤ 6 := by
  obtain ⟨k,W,b,v,u⟩ := A
  obtain ⟨he,hk,hb,_⟩ := (show fits r d (k,W,b,v,u) from ha.2)
  obtain ⟨hx,hy⟩ := proj_squares (x := x) (y := y) hd he hk hb hm'
  have hbox := ha.1
  simp only [labelBox, Set.mem_prod, Set.mem_Icc] at hbox
  have hx' : x^2 ≤ 4 := by omega
  have hy' : y^2 ≤ 37 := by omega
  refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩⟩
  · by_contra! h
    nlinarith only [hx', show x ≤ -3 by omega]
  · by_contra! h
    nlinarith only [hx', show 3 ≤ x by omega]
  · by_contra! h
    nlinarith only [hy', show y ≤ -7 by omega]
  · by_contra! h
    nlinarith only [hy', show 7 ≤ y by omega]

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.proj_bounds
