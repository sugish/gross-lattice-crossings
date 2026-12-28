import GrossCrossings.Directional.ExcessCountSigns
import GrossCrossings.Directional.ThreeIncidence
import GrossCrossings.Directional.ThreeFrameRealization
import GrossCrossings.Directional.PlaneExcessTest

/-!
# The excess test on an actual plane

The target consists of all real lines containing a short nonzero lattice
point, whether or not that point was primitive. Taking a shortest generator
on that line recovers the marked vector.
-/

namespace GrossCrossings.Directional.ExcessCount

open scoped RealInnerProductSpace
open Module ThreeIncidence ThreeFrameRealization ThreePlaneUnique PlaneExcess

noncomputable section

variable {L M : Lattice} {W D : Plane} {u v x y : V} {b : ℝ}

/-- Real lines with at least one nonzero representative in the closed ball. -/
def lines (M : Lattice) (b : ℝ) : Set Plane :=
  {D | ∃ x ∈ M, x ≠ 0 ∧ ‖x‖ ≤ b ∧ line x = D}

theorem lines_finite (M : Lattice) [DiscreteTopology M] (b : ℝ) :
    (lines M b).Finite := by
  apply ((finite_ball M b).image line).subset
  rintro _ ⟨x,hx,_,hb,rfl⟩
  exact ⟨_,⟨hx,hb⟩,rfl⟩

theorem generator_exists [DiscreteTopology M] (hD : D ∈ lines M b) :
    ∃ x, Generator M x ∧ ‖x‖ ≤ b ∧ line x = D := by
  obtain ⟨z,hz,hz0,hzb,rfl⟩ := hD
  let s := {x : V | x ∈ M ∧ x ≠ 0 ∧ ‖x‖ ≤ b ∧ line x = line z}
  have hf : s.Finite := (finite_ball M b).subset fun _ h => ⟨h.1,h.2.2.1⟩
  obtain ⟨x,hx,hm⟩ := Set.exists_min_image s norm hf ⟨z,hz,hz0,hzb,rfl⟩
  refine ⟨x,⟨hx.1,hx.2.1,?_⟩,hx.2.2⟩
  intro y hy hy0 hline
  by_cases hb : ‖y‖ ≤ b
  · apply hm y
    refine ⟨hy,hy0,hb,?_⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hline
    have hc : c ≠ 0 := by rintro rfl; simp at hy0
    rw [← hx.2.2.2]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) _
  exact hx.2.2.1.trans (le_of_not_ge hb)

theorem line_indep (hu : u ≠ 0) (hx : x ≠ 0) (he : line x ≠ line u) :
    LinearIndependent ℝ ![u,x] := by
  apply (LinearIndependent.pair_iff' hu).mpr
  rintro c rfl
  have hc : c ≠ 0 := by rintro rfl; simp at hx
  exact he (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) _)

theorem slice_discrete (L : Lattice) [DiscreteTopology L] (W : Plane) :
    DiscreteTopology (sliceL L W) := by
  have hd : IsDiscrete (L : Set V) := DiscreteTopology.isDiscrete
  exact isDiscrete_iff_discreteTopology.mp (hd.mono (show (sliceL L W : Set V) ⊆ L from fun _ h => h.1))

theorem spanning (hW : W ∈ planes L b b) (hx : x ∈ W) (hy : y ∈ W)
    (hi : LinearIndependent ℝ ![x,y]) : plane x y = W := by
  obtain ⟨u,_,v,_,hi',_,_,rfl⟩ := hW
  have hle : plane x y ≤ plane u v := by
    rw [plane,Matrix.range_cons_cons_empty,Submodule.span_le]
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_eq_card hi).trans (finrank_span_eq_card hi').symm)

theorem all_in_span (hW : W ∈ planes L b b) (hu : Generator (sliceL L W) u)
    (hv : v ∈ shorter (sliceL L W) u) (z : V) (hz : z ∈ sliceL L W) :
    z ∈ Submodule.span ℝ {u,v} := by
  have he := spanning hW hu.1.2 hv.1.2 hv.2.1
  rw [plane,Matrix.range_cons_cons_empty] at he
  rw [he]
  exact hz.2

def onPlane (L : Lattice) (W : Plane) (b : ℝ) :=
  {p ∈ primitive L ∩ test b | spanPair p = W}

theorem mem_onPlane (hW : W ∈ planes L b b) :
    (x,y) ∈ onPlane L W b ↔ Completion (sliceL L W) x y ∧ ‖x‖ ≤ b := by
  constructor
  · rintro ⟨⟨⟨hx,hy,hi,hs⟩,hb,ht,hr⟩,he⟩
    change plane x y = W at he
    subst W
    have hmem : x ∈ plane x y ∧ y ∈ plane x y := by
      rw [plane,Matrix.range_cons_cons_empty]
      exact ⟨Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩
    refine ⟨⟨⟨hx,hmem.1⟩,⟨hy,hmem.2⟩,hi,?_,ht,hr⟩,hb⟩
    rw [sliceL,plane,Matrix.range_cons_cons_empty]
    exact hs
  · rintro ⟨H,hb⟩
    have he := spanning hW H.first.2 H.second.2 H.indep
    refine ⟨⟨⟨H.first.1,H.second.1,H.indep,?_⟩,hb,H.shorter,H.reduced⟩,he⟩
    change ThreeSaturation.plane L x y = Submodule.span ℤ {x,y}
    rw [← H.generates, ← he, sliceL, plane, Matrix.range_cons_cons_empty]
    rfl

theorem finite_pairs (L : Lattice) [DiscreteTopology L] (b : ℝ) :
    (primitive L ∩ test b).Finite := by
  apply ((finite_ball L b).prod (finite_ball L b)).subset
  intro p h
  exact ⟨⟨h.1.1,h.2.1⟩,h.1.2.1,h.2.2.1.le.trans h.2.1⟩

theorem pair_planes (L : Lattice) (b : ℝ) :
    Set.MapsTo spanPair (primitive L ∩ test b) (planes L b b) := by
  intro p h
  exact ⟨_,h.1.1,_,h.1.2.1,h.1.2.2.1,h.2.1,h.2.2.1.le.trans h.2.1,rfl⟩

/-- All marks except the first line in the plane. -/
def marks (M : Lattice) (b : ℝ) (u : V) := lines M b \ {line u}

theorem marks_map (hW : W ∈ planes L b b)
    (H : ThreeSaturation.Frame (sliceL L W) u v) :
    Set.MapsTo (fun p => line p.1) (onPlane L W b) (marks (sliceL L W) b u) := by
  rintro ⟨x,y⟩ hp
  obtain ⟨h,hb⟩ := (mem_onPlane hW).mp hp
  refine ⟨⟨x,h.first,h.generator.2.1,hb,rfl⟩,?_⟩
  intro he
  change line x = line u at he
  have hu : u ∈ line x := he.symm ▸ self_line u
  have he' := h.generator.2.2 u H.left (H.indep.ne_zero 0) hu
  exact h.shorter.not_ge (he'.trans (H.first y h.second (h.indep.ne_zero 1)))

theorem marks_onto [DiscreteTopology L] (hW : W ∈ planes L b b)
    (H : ThreeSaturation.Frame (sliceL L W) u v) (hlt : ‖u‖ < ‖v‖)
    (hD : D ∈ marks (sliceL L W) b u) :
    ∃ p ∈ onPlane L W b, line p.1 = D := by
  let := slice_discrete L W
  obtain ⟨x,hx,hxb,hD'⟩ := generator_exists hD.1
  have hn : line x ≠ line u := by rw [hD']; exact hD.2
  have hu : u ≠ 0 := H.indep.ne_zero 0
  have hl := hlt.trans_le (H.second x hx.1 (line_indep hu hx.2.1 hn))
  have hs : (shorter (sliceL L W) x).Nonempty :=
    ⟨u,H.left,line_indep hx.2.1 hu hn.symm,hl⟩
  obtain ⟨y,h⟩ := completion_exists hx hs (fun _ h => all_in_span hW hx h)
  exact ⟨(x,y),(mem_onPlane hW).mpr ⟨h,hxb⟩,hD'⟩

def NoShear (L : Lattice) :=
  ∀ p ∈ primitive L, 2 * |⟪p.1,p.2⟫| ≠ ‖p.1‖ ^ 2

/-- Closed versus half-open shear has no effect under this hypothesis. -/
theorem strict_shear (hr : NoShear L) (hp : (x,y) ∈ onPlane L W b) :
    2 * |⟪x,y⟫| < ‖x‖ ^ 2 :=
  lt_of_le_of_ne hp.1.2.2.2 (hr _ hp.1.1)

theorem fiber (hW : W ∈ planes L b b) (hr : NoShear L) (hp : (x,y) ∈ onPlane L W b) :
    {p ∈ onPlane L W b | line p.1 = line x} =
      ({x,-x} : Set V) ×ˢ ({y,-y} : Set V) := by
  obtain ⟨h,hb⟩ := (mem_onPlane hW).mp hp
  ext ⟨z,w⟩
  simp only [Set.mem_ofPred_eq,Set.mem_prod,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp',he⟩
    exact h.signs (strict_shear hr hp) ((mem_onPlane hW).mp hp').1 he
  · rintro ⟨hz,hw⟩
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    · exact ⟨hp,rfl⟩
    · exact ⟨(mem_onPlane hW).mpr ⟨h.neg_right,hb⟩,rfl⟩
    · exact ⟨(mem_onPlane hW).mpr ⟨h.neg_left,by simpa using hb⟩,line_neg _⟩
    · exact ⟨(mem_onPlane hW).mpr ⟨h.neg_left.neg_right,by simpa using hb⟩,line_neg _⟩

theorem count_plane [DiscreteTopology L] (hW : W ∈ planes L b b) (hr : NoShear L)
    (hreg : Regular L b b) :
    (onPlane L W b).ncard = 4 * ((lines (sliceL L W) b).ncard - 1) := by
  classical
  let := slice_discrete L W
  obtain ⟨⟨u,v⟩,hp,he⟩ := ThreeIncidence.exists_frame le_rfl hW
  have H : ThreeSaturation.Frame (sliceL L W) u v := by rw [← he]; exact hp.1
  have hlt : ‖u‖ < ‖v‖ := (hreg _ hp).1
  have hm : line u ∈ lines (sliceL L W) b := ⟨_,H.left,H.indep.ne_zero 0,hp.2.1,rfl⟩
  have hA : (onPlane L W b).Finite := (finite_pairs L b).subset (fun _ h => h.1)
  have hB : (marks (sliceL L W) b u).Finite :=
    (lines_finite (sliceL L W) b).subset (fun _ h => h.1)
  have hcard : (marks (sliceL L W) b u).ncard = (lines (sliceL L W) b).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hm
  rw [← hcard, Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hB]
  apply ThreePlaneCount.four_frames _ _ (fun p => line p.1)
  · simpa only [Set.Finite.coe_toFinset] using marks_map hW H
  intro D hD
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := marks_onto hW H hlt (hB.mem_toFinset.mp hD)
  have he' : (↑(hA.toFinset.filter fun p => line p.1 = line x) : Set (V × V)) =
      {p ∈ onPlane L W b | line p.1 = line x} := by
    ext p
    simp
  change (hA.toFinset.filter fun p => line p.1 = line x).card = 4
  rw [← Set.ncard_coe_finset, he', fiber hW hr hx]
  exact four_signs (hx.1.1.2.2.1.ne_zero 0) (hx.1.1.2.2.1.ne_zero 1)

end

end GrossCrossings.Directional.ExcessCount
