import GrossCrossings.Directional.ExcessCount
import GrossCrossings.Directional.FiveReal

/-!
# The finite plane list computes the geometric excess

The section of the actual lattice on a real plane and the corresponding
sublist of short directions have the same line count. Summing along the
plane bijection then gives the excess used in the primitive pair formula.
-/

namespace GrossCrossings.Directional.ExcessCount

open ThreeIncidence ThreePlaneUnique
open Module

noncomputable section

variable {L : Lattice} {W : Plane} {b : ℝ} {s : List Five.Vec} {r : Five.Vec → V}

private theorem plane_list (hs : s ∈ Five.configs) (hr : Five.Realizes s r)
    (hshort : ∀ v ∈ s, r v ∈ L ∧ ‖r v‖ ≤ b)
    (hl : Set.BijOn (fun v => line (r v)) {v | v ∈ s} (lines L b)) :
    Five.spanned s r = planes L b b := by
  ext W
  constructor
  · rintro ⟨x,hx,y,hy,hn,rfl⟩
    exact ⟨_,(hshort _ hx).1,_,(hshort _ hy).1,Five.pair_independent hs hr hx hy hn,
      (hshort _ hx).2,(hshort _ hy).2,by rw [plane,Matrix.range_cons_cons_empty]; rfl⟩
  · intro hW
    have hW₀ := hW
    obtain ⟨u,hu,v,hv,hi,hb,hb',he⟩ := hW
    have hu' : line u ∈ lines L b := ⟨u,hu,hi.ne_zero 0,hb,rfl⟩
    have hv' : line v ∈ lines L b := ⟨v,hv,hi.ne_zero 1,hb',rfl⟩
    obtain ⟨x,hx,hxe⟩ := hl.surjOn hu'
    obtain ⟨y,hy,hye⟩ := hl.surjOn hv'
    change line (r x) = line u at hxe
    change line (r y) = line v at hye
    have hn : x ≠ y := by
      intro hxy
      have hz := self_line v
      rw [← hye,← hxy,hxe] at hz
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hz
      exact (LinearIndependent.pair_iff' (show u ≠ 0 from hi.ne_zero 0)).mp hi a ha
    have huW : line u ≤ W := by
      rw [he,plane,Matrix.range_cons_cons_empty]
      exact Submodule.span_mono (by simp)
    have hvW : line v ≤ W := by
      rw [he,plane,Matrix.range_cons_cons_empty]
      exact Submodule.span_mono (by simp)
    rw [← hxe] at huW
    rw [← hye] at hvW
    have hp := spanning hW₀ (huW (self_line _)) (hvW (self_line _))
      (Five.pair_independent hs hr hx hy hn)
    rw [plane,Matrix.range_cons_cons_empty] at hp
    exact ⟨x,hx,y,hy,hn,hp⟩

private theorem lines_on_plane (hl :
    Set.BijOn (fun v => line (r v)) {v | v ∈ s} (lines L b)) (W : Plane) :
    Set.BijOn (fun v => line (r v)) {v | v ∈ Five.onPlane s r W} (lines (sliceL L W) b) := by
  constructor
  · intro v hv
    obtain ⟨hv,hW⟩ := Five.mem_onPlane.mp hv
    obtain ⟨x,hx,h0,hb,he⟩ := hl.mapsTo hv
    have hw : line x ≤ W := by
      rw [he]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hW)
    exact ⟨x,⟨hx,hw (self_line _)⟩,h0,hb,he⟩
  constructor
  · exact hl.injOn.mono (fun v hv => (Five.mem_onPlane.mp hv).1)
  · rintro _ ⟨x,hx,h0,hb,rfl⟩
    have hd : line x ∈ lines L b := ⟨x,hx.1,h0,hb,rfl⟩
    obtain ⟨v,hv,he⟩ := hl.surjOn hd
    have hw : line x ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx.2)
    change line (r v) = line x at he
    rw [← he] at hw
    exact ⟨v,Five.mem_onPlane.mpr ⟨hv,hw (self_line _)⟩,he⟩

private theorem line_count (t : List Five.Vec) (ht : t.Nodup)
    (hl : Set.BijOn (fun v => line (r v)) {v | v ∈ t} (lines L b)) :
    (lines L b).ncard = t.length := by
  rw [← hl.ncard_eq, show {v | v ∈ t} = (↑t.toFinset : Set Five.Vec) by ext; simp,
    Set.ncard_coe_finset,List.toFinset_card_of_nodup ht]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem list_planes_nodup : ∀ t ∈ Five.configs, (Five.planes t).Nodup := by
  decide +kernel

theorem finite_excess [DiscreteTopology L] (hs : s ∈ Five.configs) (hr : Five.Realizes s r)
    (hshort : ∀ v ∈ s, r v ∈ L ∧ ‖r v‖ ≤ b)
    (hl : Set.BijOn (fun v => line (r v)) {v | v ∈ s} (lines L b)) :
    excess L b = Five.planeExcess s := by
  classical
  have hp := Five.planes_bijective hs hr
  rw [plane_list hs hr hshort hl] at hp
  have hnodup : (Five.planes s).Nodup := list_planes_nodup _ hs
  rw [excess,Five.planeExcess, ← List.sum_toFinset _ hnodup]
  apply Finset.sum_bij (fun W _ => Five.onPlane s r W)
  · intro W hW
    exact List.mem_toFinset.mpr (hp.mapsTo (by simpa using hW))
  · intro W hW D hD he
    exact hp.injOn (by simpa using hW) (by simpa using hD) he
  · intro p hp'
    obtain ⟨W,hW,he⟩ := hp.surjOn (List.mem_toFinset.mp hp')
    exact ⟨W,by simpa using hW,he⟩
  · intro W _
    have hd : (Five.onPlane s r W).Nodup :=
      (Five.classified.2.1 s hs).1.filter _
    rw [line_count _ hd (lines_on_plane hl W)]

theorem lines_eq (L : Lattice) (b : ℝ) : lines L b = Five.shortLines L b := by
  ext W
  constructor
  · rintro ⟨x,hx,hx0,hb,rfl⟩
    exact ⟨⟨x,hx⟩,fun h => hx0 (congrArg Subtype.val h),hb,rfl⟩
  · rintro ⟨x,hx,hb,rfl⟩
    exact ⟨x,x.2,fun h => hx (Subtype.ext h),hb,rfl⟩

/-- Simultaneous identification from a genuine full-rank short triple.
The lists account for the actual lines, planes and plane excess. -/
theorem geometric_counts [DiscreteTopology L] [IsZLattice ℝ L]
    (hvol : ZLattice.covolume L = 1) (hb : b ^ 3 < 2) (w : Fin 3 → V)
    (hw : ∀ i, w i ∈ L) (hi : LinearIndependent ℝ w) (hs : ∀ i, ‖w i‖ ≤ b) :
    ∃ s ∈ Five.configs, (lines L b).ncard = s.length ∧
      (planes L b b).ncard = (Five.planes s).length ∧ excess L b = Five.planeExcess s ∧
      ∃ r : Five.Vec → V, Five.Realizes s r ∧
        Set.BijOn (fun v => line (r v)) {v | v ∈ s} (lines L b) := by
  obtain ⟨B,_,s,hc,he,_,_⟩ := Five.lattice hvol hb w hw hi hs
  obtain ⟨f,hf,hr⟩ := Five.realize B hvol he
  let r : Five.Vec → V := fun v => f v
  have hshort : ∀ v ∈ s, r v ∈ L ∧ ‖r v‖ ≤ b := fun v hv => ⟨(f v).2,(hf _ hv).2⟩
  have hl : Set.BijOn (fun v => line (r v)) {v | v ∈ s} (lines L b) :=
    (lines_eq L b).symm ▸ Five.lines_bijective B hc he f hf hr
  refine ⟨s,hc,line_count _ (Five.classified.2.1 s hc).1 hl,?_,
    finite_excess hc hr hshort hl,r,hr,hl⟩
  have hp := Five.planes_bijective hc hr
  rw [plane_list hc hr hshort hl] at hp
  rw [hp.ncard_eq,show {v | v ∈ Five.planes s} = (↑(Five.planes s).toFinset :
    Set (List Five.Vec)) by ext; simp,Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (list_planes_nodup s hc)]

end

end GrossCrossings.Directional.ExcessCount
