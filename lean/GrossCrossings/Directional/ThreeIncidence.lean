import GrossCrossings.Directional.ThreeBoxSigns
import GrossCrossings.Directional.ThreePlaneUnique
import GrossCrossings.Directional.ThreePlaneCount
import GrossCrossings.Directional.ThreeFrameIntegral
import GrossCrossings.Directional.ThreeUniformBox

/-!
# From short vectors to the number of incident frames

The radius event is defined using lattice vectors alone. We construct a
minimizing frame in every qualifying real plane by two finite minimizations
and identify its entire fiber of reduced primitive frames. This supplies the
multiplicity and determinant inputs to the probability calculation.
-/

namespace GrossCrossings.Directional.ThreeIncidence

open MeasureTheory ThreePlaneUnique ThreeSaturation.Frame
open scoped RealInnerProductSpace

noncomputable section

abbrev Space := ThreeReduced.Space
abbrev Lattice := Submodule ℤ Space
abbrev Plane := Submodule ℝ Space

/-- The full lattice in W. -/
def sliceL (L : Lattice) (W : Plane) : Lattice := L ⊓ W.restrictScalars ℤ

def spanPair (p : Space × Space) : Plane := plane p.1 p.2

/-- A qualifying frame is minimized within its own saturated section. -/
def frames (L : Lattice) (a b : ℝ) : Set (Space × Space) :=
  {p | ThreeSaturation.Frame (sliceL L (spanPair p)) p.1 p.2 ∧ ‖p.1‖ ≤ a ∧ ‖p.2‖ ≤ b}

/-- Two separate closed-ball tests for the ambient successive minima. -/
def jointEvent (L : Lattice) (a b : ℝ) : Prop :=
  (∃ x ∈ L, x ≠ 0 ∧ ‖x‖ ≤ a) ∧
    ∃ u ∈ L, ∃ v ∈ L, LinearIndependent ℝ ![u, v] ∧ ‖u‖ ≤ b ∧ ‖v‖ ≤ b

variable {L T : Lattice} {W : Plane} {u v x y : Space} {a b : ℝ}

private theorem companion (hx : x ≠ 0) (hi : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![x, u] ∨ LinearIndependent ℝ ![x, v] := by
  by_cases hu : LinearIndependent ℝ ![x, u]
  · exact .inl hu
  right
  rw [LinearIndependent.pair_iff' hx] at hu ⊢
  obtain ⟨c, hc⟩ := not_forall.mp hu
  have he : c • x = u := not_not.mp hc
  have hu0 : u ≠ 0 := hi.ne_zero 0
  have hc0 : c ≠ 0 := by
    intro hz
    exact hu0 (by rw [← he, hz, zero_smul])
  intro d hd
  apply (LinearIndependent.pair_iff' hu0).mp hi (d / c)
  rw [← he, smul_smul, div_mul_cancel₀ _ hc0, hd]

/-- The two radius tests are equivalent to incidence with a qualifying plane. -/
theorem joint_iff (hab : a ≤ b) : jointEvent L a b ↔ (planes L a b).Nonempty := by
  constructor
  · rintro ⟨⟨z, hz, hz0, hza⟩, u, hu, v, hv, hi, hub, hvb⟩
    rcases companion hz0 hi with h | h
    · exact ⟨plane z u, z, hz, u, hu, h, hza, hub, rfl⟩
    exact ⟨plane z v, z, hz, v, hv, h, hza, hvb, rfl⟩
  rintro ⟨W, u, hu, v, hv, hi, hua, hvb, _⟩
  exact ⟨⟨u, hu, hi.ne_zero 0, hua⟩, u, hu, v, hv, hi, hua.trans hab, hvb⟩

theorem frames_map (L : Lattice) (a b : ℝ) :
    Set.MapsTo spanPair (frames L a b) (planes L a b) := by
  intro p hp
  exact ⟨p.1, hp.1.left.1, p.2, hp.1.right.1, hp.1.indep, hp.2.1, hp.2.2, rfl⟩

private theorem plane_mem (hu : u ∈ L) (hv : v ∈ L) :
    u ∈ sliceL L (plane u v) ∧ v ∈ sliceL L (plane u v) := by
  rw [plane, Matrix.range_cons_cons_empty]
  exact ⟨⟨hu, Submodule.subset_span (by simp)⟩, ⟨hv, Submodule.subset_span (by simp)⟩⟩

private theorem same_plane (hi : LinearIndependent ℝ ![u, v])
    (hj : LinearIndependent ℝ ![x, y]) (hx : x ∈ plane u v) (hy : y ∈ plane u v) :
    plane x y = plane u v := by
  have hle : plane x y ≤ plane u v := by
    unfold plane at *
    rw [Matrix.range_cons_cons_empty, Submodule.span_le]
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_span_eq_card hj).trans (finrank_span_eq_card hi).symm)

variable [DiscreteTopology L]

private theorem finite_ball (L : Lattice) [DiscreteTopology L] (b : ℝ) :
    {x : Space | x ∈ L ∧ ‖x‖ ≤ b}.Finite := by
  have hf : Set.Finite (Metric.closedBall (0 : Space) b ∩ (L : Set Space)) := by
    change ((_ : Set Space) ∩ L.toAddSubgroup).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  exact hf.subset (fun _ h => ⟨mem_closedBall_zero_iff.mpr h.2, h.1⟩)

theorem finite_frames (L : Lattice) [DiscreteTopology L] (a b : ℝ) :
    (frames L a b).Finite := by
  apply ((finite_ball L a).prod (finite_ball L b)).subset
  intro p hp
  exact ⟨⟨hp.1.left.1, hp.2.1⟩, hp.1.right.1, hp.2.2⟩

private theorem minimize (hT : T ≤ L) (P : Space → Prop) (hx : x ∈ T)
    (hP : P x) (hxA : ‖x‖ ≤ a) :
    ∃ z ∈ T, P z ∧ ‖z‖ ≤ a ∧ ∀ y ∈ T, P y → ‖z‖ ≤ ‖y‖ := by
  let S := {z : Space | z ∈ T ∧ P z ∧ ‖z‖ ≤ a}
  have hf : S.Finite := (finite_ball L a).subset fun _ h => ⟨hT h.1, h.2.2⟩
  obtain ⟨z, hz, hmin⟩ := Set.exists_min_image S (fun z => ‖z‖) hf ⟨x, hx, hP, hxA⟩
  refine ⟨z, hz.1, hz.2.1, hz.2.2, ?_⟩
  intro y hy hPy
  rcases le_total ‖y‖ a with h | h
  · exact hmin y ⟨hy, hPy, h⟩
  exact hz.2.2.trans h

/-- A witness of incidence yields an ordered minimizing frame, even in a tie. -/
theorem exists_frame (hab : a ≤ b) (hW : W ∈ planes L a b) :
    ∃ p ∈ frames L a b, spanPair p = W := by
  obtain ⟨u, hu, v, hv, hi, hua, hvb, rfl⟩ := hW
  let S := sliceL L (plane u v)
  have hS : S ≤ L := inf_le_left
  obtain ⟨huS, hvS⟩ := plane_mem hu hv
  obtain ⟨x, hx, hx0, hxa, hfirst⟩ :=
    minimize hS (fun x => x ≠ 0) huS (hi.ne_zero 0) hua
  have hcomp : ∃ z ∈ S, LinearIndependent ℝ ![x, z] ∧ ‖z‖ ≤ b := by
    rcases companion hx0 hi with hi' | hi'
    · exact ⟨u, huS, hi', hua.trans hab⟩
    exact ⟨v, hvS, hi', hvb⟩
  obtain ⟨z, hz, hi', hzb⟩ := hcomp
  obtain ⟨y, hy, hxy, hyb, hsecond⟩ :=
    minimize hS (fun y => LinearIndependent ℝ ![x, y]) hz hi' hzb
  have he : spanPair (x, y) = plane u v := same_plane hi hxy hx.2 hy.2
  refine ⟨(x, y), ⟨?_, hxa, hyb⟩, he⟩
  rw [he]
  exact ⟨hx, hy, hxy, hfirst, hsecond⟩

theorem planes_image (L : Lattice) [DiscreteTopology L] (hab : a ≤ b) :
    spanPair '' frames L a b = planes L a b := by
  exact Set.Subset.antisymm (Set.image_subset_iff.mpr (frames_map L a b))
    (fun _ hw => exists_frame hab hw)

theorem finite_planes (L : Lattice) [DiscreteTopology L] (hab : a ≤ b) :
    (planes L a b).Finite := by
  rw [← planes_image L hab]
  exact (finite_frames L a b).image _

/-- These are geometric ties of actual minimizing pairs. -/
def Regular (L : Lattice) (a b : ℝ) : Prop :=
  ∀ p ∈ frames L a b, ‖p.1‖ < ‖p.2‖ ∧ 2 * |⟪p.1, p.2⟫| < ‖p.1‖ ^ 2

omit [DiscreteTopology L] in
theorem section_iff (h : ThreeSaturation.Frame (sliceL L (plane u v)) u v) (x : Space) :
    x ∈ sliceL L (plane u v) ↔ x ∈ ThreeReduced.integerPlane u v := by
  change x ∈ sliceL L (plane u v) ↔ ∃ m n : ℤ, x = m • u + n • v
  rw [← h.mem_plane_iff]
  constructor
  · intro hx
    have hspan : x ∈ plane u v := hx.2
    rw [plane, Matrix.range_cons_cons_empty] at hspan
    exact ⟨hx, hspan⟩
  exact fun h => h.1

omit [DiscreteTopology L] in
/-- For a single plane the fiber consists of all independent pairs satisfying
its two minimum bounds. The length gap suffices for this identification. -/
theorem fiber_eq (h : (u, v) ∈ frames L a b) (hlt : ‖u‖ < ‖v‖) :
    {p ∈ frames L a b | spanPair p = plane u v} = ThreeReduced.minimizingPairs u v := by
  have hF : ThreeSaturation.Frame (sliceL L (plane u v)) u v := h.1
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hp, he⟩
    have hg := hp.1
    rw [he] at hg
    obtain ⟨hx, hy⟩ := ThreeBoxSigns.lengths hF hg
    exact ⟨(section_iff hF _).mp hg.left, (section_iff hF _).mp hg.right, hg.indep,
      hx.le, hy.le⟩
  rintro ⟨hx, hy, hi, hxu, hyv⟩
  have hxL := (section_iff hF _).mpr hx
  have hyL := (section_iff hF _).mpr hy
  have he : spanPair (x, y) = plane u v := same_plane hF.indep hi hxL.2 hyL.2
  refine ⟨⟨?_, hxu.trans h.2.1, hyv.trans h.2.2⟩, he⟩
  rw [he]
  refine ⟨hxL, hyL, hi, fun z hz hz0 => hxu.trans (hF.first _ hz hz0), ?_⟩
  intro z hz hxz
  rcases companion (show u ≠ 0 from hF.indep.ne_zero 0) hxz with hu | hu
  · exact (hlt.not_ge ((hF.second _ hxL hu).trans hxu)).elim
  exact hyv.trans (hF.second _ hz hu)

/-- No assumption on fiber size is needed. -/
theorem fiber_ncard (hab : a ≤ b) (hr : Regular L a b) (hW : W ∈ planes L a b) :
    {p ∈ frames L a b | spanPair p = W}.ncard = 4 := by
  obtain ⟨⟨u, v⟩, hp, rfl⟩ := exists_frame hab hW
  obtain ⟨hlt, hred⟩ := hr _ hp
  change {p ∈ frames L a b | spanPair p = plane u v}.ncard = 4
  rw [fiber_eq hp hlt]
  exact ThreeReduced.minimizingPairs_ncard (norm_pos_iff.mpr (hp.1.indep.ne_zero 0))
    hlt hred

/-- Four signed frames per plane, summed over the actual finite sets. -/
theorem count_frames (hab : a ≤ b) (hr : Regular L a b) :
    (frames L a b).ncard = 4 * (planes L a b).ncard := by
  classical
  have hF := finite_frames L a b
  have hP := finite_planes L hab
  rw [Set.ncard_eq_toFinset_card _ hF, Set.ncard_eq_toFinset_card _ hP]
  apply ThreePlaneCount.four_frames _ _ spanPair
  · simpa only [Set.Finite.coe_toFinset] using frames_map L a b
  intro W hW
  have hW' : W ∈ planes L a b := hP.mem_toFinset.mp hW
  have he : (↑(hF.toFinset.filter fun p => spanPair p = W) : Set (Space × Space)) =
      {p ∈ frames L a b | spanPair p = W} := by
    ext p
    simp
  simpa only [← he, Set.ncard_coe_finset] using fiber_ncard hab hr hW'

omit [DiscreteTopology L] in
/-- The counted pairs are precisely the reduced primitive frames from the
frame-mean formula. Primitivity here is saturation of the whole pair. -/
theorem frame_iff (L : Lattice) (a b : ℝ) (u v : Space) :
    (u, v) ∈ frames L a b ↔
      u ∈ L ∧ v ∈ L ∧ LinearIndependent ℝ ![u, v] ∧
      (∀ w ∈ L, w ∈ plane u v → w ∈ ThreeReduced.integerPlane u v) ∧
      ‖u‖ ≤ ‖v‖ ∧ 2 * |⟪u, v⟫| ≤ ‖u‖ ^ 2 ∧ ‖u‖ ≤ a ∧ ‖v‖ ≤ b := by
  constructor
  · intro hp
    have h : ThreeSaturation.Frame (sliceL L (plane u v)) u v := hp.1
    exact ⟨h.left.1, h.right.1, h.indep,
      fun w hw hw' => (section_iff h w).mp ⟨hw, hw'⟩, h.ordered, h.reduced, hp.2⟩
  rintro ⟨hu, hv, hi, hs, ho, hr, hua, hvb⟩
  obtain ⟨hu', hv'⟩ := plane_mem hu hv
  have hu0 : u ≠ 0 := hi.ne_zero 0
  have hpos := norm_pos_iff.mpr hu0
  have hmin := ThreeReduced.successive_minima hpos ho hr
  refine ⟨⟨hu', hv', hi, ?_, ?_⟩, hua, hvb⟩
  · intro w hw hw0
    exact hmin.1.2 ⟨w, hs w hw.1 hw.2, hw0, le_rfl⟩
  intro w hw hiw
  obtain ⟨m, n, rfl⟩ := hs w hw.1 hw.2
  apply ThreeReduced.second_le hpos ho hr
  intro hn
  rw [hn, zero_smul, add_zero] at hiw
  exact (LinearIndependent.pair_iff' hu0).mp hiw (m : ℝ) (Int.cast_smul_eq_zsmul ℝ m u)

/-- Two planes are forced by an independent triple with one short first leg. -/
theorem two_planes {w : Space} (hab : a ≤ b) (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L)
    (hi : LinearIndependent ℝ (Fin.cons w ![u, v] : Fin 3 → Space))
    (hua : ‖u‖ ≤ a) (hvb : ‖v‖ ≤ b) (hwb : ‖w‖ ≤ b) :
    2 ≤ (planes L a b).ncard := by
  obtain ⟨hi', hnot⟩ := linearIndependent_finCons.mp hi
  have hiu : LinearIndependent ℝ ![u, w] := by
    apply (LinearIndependent.pair_iff' (show u ≠ 0 from hi'.ne_zero 0)).mpr
    intro c he
    apply hnot
    rw [← he, Matrix.range_cons_cons_empty]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hne : plane u v ≠ plane u w := by
    intro he
    apply hnot
    change w ∈ plane u v
    rw [he]
    exact (plane_mem hu hw).2.2
  exact (Set.one_lt_ncard (finite_planes L hab)).mpr ⟨plane u v, ⟨u, hu, v, hv, hi', hua, hvb, rfl⟩,
      plane u w, ⟨u, hu, w, hw, hiu, hua, hwb, rfl⟩, hne⟩

variable [IsZLattice ℝ L]

/-- At the determinant boundary any multiplicity forces a frame on the
first radius sphere. No exclusion of unrelated ties is needed. -/
theorem multiple_obstruction (hc : ZLattice.covolume L = 1) (hab : a ≤ b)
    (hcut : ∀ p ∈ frames L a b, ‖p.1‖ ≠ a)
    (hm : 2 ≤ (planes L a b).ncard) : 1 < a * b^2 := by
  by_contra! hle
  obtain ⟨W, hW, V, hV, hne⟩ := (Set.one_lt_ncard (finite_planes L hab)).mp hm
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := exists_frame hab hW
  exact hcut _ hp (first_eq_of_distinct hp.1.left.1 hp.1.right.1 hp.1.indep
    hp.2.1 hp.2.2 hab (hle.trans_eq hc.symm) hV hne)

/-- The positive-measure input concerns vector triples, without reference to
the auxiliary counts or the desired sharpness conclusion. -/
def triple (L : Lattice) (a b : ℝ) : Prop :=
  ∃ u ∈ L, ∃ v ∈ L, ∃ w ∈ L, LinearIndependent ℝ (Fin.cons w ![u, v] : Fin 3 → Space) ∧
    ‖u‖ ≤ a ∧ ‖v‖ ≤ b ∧ ‖w‖ ≤ b

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]

/-- The abstract probability argument specialized to actual lattice counts.
The remaining inputs are regularity and measurability, the frame integral
and positive mass of short independent triples above the boundary. -/
theorem joint_law {Z : ℝ} (hab : a ≤ b)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hr : ∀ᵐ ω ∂μ, Regular (Λ ω) a b)
    (hcut : ∀ᵐ ω ∂μ, ∀ p ∈ frames (Λ ω) a b, ‖p.1‖ ≠ a)
    (hN : Measurable (fun ω => (planes (Λ ω) a b).ncard))
    (hF : Integrable (fun ω => ((frames (Λ ω) a b).ncard : ℝ)) μ)
    (hmean : (∫ ω, ((frames (Λ ω) a b).ncard : ℝ) ∂μ) / 4 = ThreeFrameIntegral.joint a b Z)
    (hopen : 1 < a * b ^ 2 → 0 < μ.real {ω | triple (Λ ω) a b}) :
    μ.real {ω | jointEvent (Λ ω) a b} ≤ (3*a^4*b^2/2 - a^6) / Z ∧
    (μ.real {ω | jointEvent (Λ ω) a b} = (3*a^4*b^2/2 - a^6) / Z ↔ a * b^2 ≤ 1) ∧
    (μ.real {ω | jointEvent (Λ ω) a b} < (3*a^4*b^2/2 - a^6) / Z ↔ 1 < a * b^2) := by
  refine ThreePlaneCount.joint_law hN hF ?_ ?_ (hmean.trans (ThreeFrameIntegral.joint_eq _ _ _))
    ?_ ?_
  · filter_upwards [hr] with ω hω
    exact count_frames hab hω
  · exact Filter.Eventually.of_forall fun ω =>
      (joint_iff hab).trans (Set.ncard_pos (finite_planes (Λ ω) hab)).symm
  · filter_upwards [hcut] with ω hω
    exact multiple_obstruction (hc ω) hab hω
  · intro h
    refine ⟨_, hopen h, ?_⟩
    rintro ω ⟨u, hu, v, hv, w, hw, hi, hua, hvb, hwb⟩
    exact two_planes hab hu hv hw hi hua hvb hwb

end Probability

section Marks

open ThreeMarkPerturb

/-- The primitive-frame side uses a strict product cutoff. -/
def markedFrames (L : Lattice) (P : ℝ → ℝ → ℝ → Prop) : Set (Space × Space) :=
  {p | ThreeSaturation.Frame (sliceL L (spanPair p)) p.1 p.2 ∧
    ‖p.1‖ * ‖p.2‖^2 < 1 ∧ P ‖p.1‖ ‖p.2‖ (mark p.1 p.2)}

/-- On the ambient side the product cutoff is closed, as in the distribution law. -/
def markedEvent (P : ℝ → ℝ → ℝ → Prop) (u v : Space) : Prop :=
  ‖u‖ * ‖v‖^2 ≤ 1 ∧ P ‖u‖ ‖v‖ (mark u v)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem restrict_frame (h : ThreeSaturation.Frame L u v) :
    ThreeSaturation.Frame (sliceL L (plane u v)) u v := by
  obtain ⟨hu, hv⟩ := plane_mem h.left h.right
  exact ⟨hu, hv, h.indep, fun z hz => h.first z hz.1, fun z hz => h.second z hz.1⟩

/-- A minimizing frame inside a plane realizes the ambient minima
as soon as the product of its own lengths is small enough. -/
theorem ambient_frame (hc : ZLattice.covolume L = 1)
    (h : ThreeSaturation.Frame (sliceL L (plane u v)) u v)
    (hs : ‖u‖ * ‖v‖^2 < 1) : ThreeSaturation.Frame L u v := by
  have hsub (w : Space) (hw : w ∈ L) (hwv : ‖w‖ ≤ ‖v‖) :
      w ∈ sliceL L (plane u v) :=
    ⟨hw, short_mem h.left.1 h.right.1 hw h.indep le_rfl le_rfl hwv (hs.trans_eq hc.symm)⟩
  refine ⟨h.left.1, h.right.1, h.indep, ?_, ?_⟩
  · intro w hw hw0
    rcases le_total ‖w‖ ‖v‖ with hwv | hvw
    · exact h.first _ (hsub w hw hwv) hw0
    exact h.ordered.trans hvw
  intro w hw hi
  rcases le_total ‖w‖ ‖v‖ with hwv | hvw
  · exact h.second _ (hsub w hw hwv) hi
  exact hvw

/-- An arbitrary test on both lengths and the unsigned mark can be passed
between the frame sum and the ambient event. Only the selected ambient
frame needs to avoid the exceptional equalities. -/
theorem marked_iff (hc : ZLattice.covolume L = 1) (h : ThreeSaturation.Frame L u v)
    (hlt : ‖u‖ < ‖v‖) (hred : 2 * |⟪u, v⟫| < ‖u‖^2) (hb : ‖u‖ * ‖v‖^2 ≠ 1)
    (P : ℝ → ℝ → ℝ → Prop) (x y : Space) :
    (x, y) ∈ markedFrames L P ↔
      (x, y) ∈ ThreeReduced.minimizingPairs u v ∧ markedEvent P u v := by
  have hloc := restrict_frame h
  have hinteger (hs : ‖u‖ * ‖v‖^2 < 1) (w : Space) (hw : w ∈ L) (hwv : ‖w‖ ≤ ‖v‖) :
      w ∈ ThreeReduced.integerPlane u v :=
    (section_iff hloc w).mp ⟨hw, short_mem h.left h.right hw h.indep le_rfl le_rfl hwv
      (hs.trans_eq hc.symm)⟩
  change (ThreeSaturation.Frame (sliceL L (plane x y)) x y ∧
    ‖x‖ * ‖y‖^2 < 1 ∧ P ‖x‖ ‖y‖ (mark x y)) ↔ _
  constructor
  · rintro ⟨hxy, hs, hp⟩
    have hg := ambient_frame hc hxy hs
    obtain ⟨hx, hy⟩ := ThreeBoxSigns.lengths h hg
    rw [hx, hy] at hs
    have hm := (ThreeBoxSigns.marks h hg (hinteger hs) hlt hred).2.2
    rw [hx, hy, hm] at hp
    exact ⟨⟨hinteger hs _ hg.left (hx.le.trans hlt.le), hinteger hs _ hg.right hy.le,
      hg.indep, hx.le, hy.le⟩, hs.le, hp⟩
  rintro ⟨hp, hs, hP⟩
  have hu : (u, v) ∈ frames L ‖u‖ ‖v‖ := ⟨hloc, le_rfl, le_rfl⟩
  rw [← fiber_eq hu hlt] at hp
  have hxy : ThreeSaturation.Frame (sliceL L (plane x y)) x y := hp.1.1
  have he : plane x y = plane u v := hp.2
  refine ⟨hxy, ?_⟩
  rw [he] at hxy
  obtain ⟨hx, hy, hm⟩ := ThreeBoxSigns.marks hloc hxy
    (fun w hw _ => (section_iff hloc w).mp hw) hlt hred
  rw [hx, hy, hm]
  exact ⟨hs.lt_of_ne hb, hP⟩

/-- The count vanishes off the event and is four on the event. -/
theorem marked_count (hc : ZLattice.covolume L = 1) (h : ThreeSaturation.Frame L u v)
    (hlt : ‖u‖ < ‖v‖) (hred : 2 * |⟪u, v⟫| < ‖u‖^2) (hb : ‖u‖ * ‖v‖^2 ≠ 1)
    (P : ℝ → ℝ → ℝ → Prop) :
    (markedEvent P u v → (markedFrames L P).ncard = 4) ∧
    (¬markedEvent P u v → markedFrames L P = ∅) := by
  constructor
  · intro he
    have heq : markedFrames L P = ThreeReduced.minimizingPairs u v := by
      ext ⟨x, y⟩
      rw [marked_iff hc h hlt hred hb, and_iff_left he]
    rw [heq]
    exact ThreeReduced.minimizingPairs_ncard (norm_pos_iff.mpr (h.indep.ne_zero 0)) hlt hred
  intro he
  ext ⟨x, y⟩
  rw [marked_iff hc h hlt hred hb]
  exact iff_of_false (fun hm => he hm.2) (Set.notMem_empty _)

/-- The marked probability equals the primitive-frame expectation divided
by four. No independence of the lengths or marks is assumed. -/
theorem marked_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (f g : Ω → Space) (P : ℝ → ℝ → ℝ → Prop)
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : ∀ᵐ ω ∂μ, ThreeSaturation.Frame (Λ ω) (f ω) (g ω) ∧
      ‖f ω‖ < ‖g ω‖ ∧ 2 * |⟪f ω, g ω⟫| < ‖f ω‖^2 ∧ ‖f ω‖ * ‖g ω‖^2 ≠ 1)
    (hE : MeasurableSet {ω | markedEvent P (f ω) (g ω)}) :
    μ.real {ω | markedEvent P (f ω) (g ω)} =
      (∫ ω, ((markedFrames (Λ ω) P).ncard : ℝ) ∂μ) / 4 := by
  have heq : (fun ω => ((markedFrames (Λ ω) P).ncard : ℝ)) =ᵐ[μ]
      {ω | markedEvent P (f ω) (g ω)}.indicator (fun _ => (4 : ℝ)) := by
    filter_upwards [hF] with ω hω
    obtain ⟨hf, hlt, hred, hb⟩ := hω
    obtain ⟨hy, hn⟩ := marked_count (hc ω) hf hlt hred hb P
    by_cases hm : markedEvent P (f ω) (g ω)
    · simp [Set.indicator, hm, hy hm]
    simp [Set.indicator, hm, hn hm]
  rw [integral_congr_ae heq, integral_indicator hE, setIntegral_const, smul_eq_mul]
  ring

section Boxes

/-- Tests in the two length coordinates before applying their powers. -/
def productTest (c x y : ℝ) : ℝ → ℝ → ℝ → Prop :=
  fun s t z => s / t ≤ x ∧ s * t^2 ≤ y ∧ z ≤ c

def lengthTest (T x c : ℝ) : ℝ → ℝ → ℝ → Prop :=
  fun s t z => s / t ≤ x ∧ t ≤ T ∧ z ≤ c

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Λ : Ω → Lattice) [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (f g : Ω → Space) {Z : ℝ}
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : ∀ᵐ ω ∂μ, ThreeSaturation.Frame (Λ ω) (f ω) (g ω) ∧
      ‖f ω‖ < ‖g ω‖ ∧ 2 * |⟪f ω, g ω⟫| < ‖f ω‖^2 ∧ ‖f ω‖ * ‖g ω‖^2 ≠ 1)

omit [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem unit_bounds (h : ThreeSaturation.Frame L u v) :
    ‖u‖ / ‖v‖ ≤ 1 ∧ mark u v ≤ 1 :=
  ⟨(div_le_one (norm_pos_iff.mpr (h.indep.ne_zero 1))).mpr h.ordered,
   (div_le_one (pow_pos (norm_pos_iff.mpr (h.indep.ne_zero 0)) 2)).mpr h.reduced⟩

include hc hF

/-- Product conditioning. The hypothesis on the mean is on the primitive
frame sum, before evaluation of the radial integral and before conditioning. -/
theorem product_law (hZ : 0 < Z)
    (hE : ∀ c x y, MeasurableSet {ω | markedEvent (productTest c x y) (f ω) (g ω)})
    (hmean : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      (∫ ω, ((markedFrames (Λ ω) (productTest c x y)).ncard : ℝ) ∂μ) / 4 =
        ThreeUniformBox.event c x y Z)
    {c X Y : ℝ} (hC : c ∈ Set.Icc (0 : ℝ) 1) (hX : X ∈ Set.Icc (0 : ℝ) 1)
    (hY : Y ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | ‖f ω‖ * ‖g ω‖^2 ≤ 1} = 1 / Z ∧
    μ.real {ω | markedEvent (productTest c (Real.sqrt X) (Real.sqrt Y)) (f ω) (g ω)} /
      μ.real {ω | ‖f ω‖ * ‖g ω‖^2 ≤ 1} = c * X * Y := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : Real.sqrt t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, by simpa using Real.sqrt_le_sqrt h.2⟩
  have hfull : {ω | ‖f ω‖ * ‖g ω‖^2 ≤ 1} =ᵐ[μ]
      {ω | markedEvent (productTest 1 1 1) (f ω) (g ω)} := by
    filter_upwards [hF] with ω hω
    obtain ⟨hs', hu⟩ := unit_bounds hω.1
    exact propext ⟨fun h => ⟨h, hs', h, hu⟩, fun h => h.1⟩
  rw [measureReal_congr hfull, marked_mass Λ f g _ hc hF (hE 1 1 1), hmean 1 h1 1 h1 1 h1,
    marked_mass Λ f g _ hc hF (hE c _ _), hmean c hC _ (hs hX) _ (hs hY)]
  exact ⟨by simp [ThreeUniformBox.event_eq h1 h1 h1], ThreeUniformBox.uniform hC hX hY hZ⟩

/-- Conditioning on the second length. At the raw cutoffs S, T and c the
conditional box law is T⁶ S⁴ c, so the powered variables are uniform. -/
theorem length_law (hZ : 0 < Z) {B : ℝ} (hB : 0 < B) (hB1 : B ≤ 1)
    (hE : ∀ t x c, MeasurableSet {ω | markedEvent (lengthTest t x c) (f ω) (g ω)})
    (hmean : ∀ t ∈ Set.Icc (0 : ℝ) B, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ c ∈ Set.Icc (0 : ℝ) 1,
      (∫ ω, ((markedFrames (Λ ω) (lengthTest t x c)).ncard : ℝ) ∂μ) / 4 =
        ThreeFrameIntegral.box t x c Z)
    {c S T : ℝ} (hC : c ∈ Set.Icc (0 : ℝ) 1) (hS : S ∈ Set.Icc (0 : ℝ) 1)
    (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | ‖g ω‖ ≤ B} = B^6 / (2 * Z) ∧
    μ.real {ω | lengthTest (B*T) S c ‖f ω‖ ‖g ω‖ (mark (f ω) (g ω))} /
      μ.real {ω | ‖g ω‖ ≤ B} = T^6 * S^4 * c := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hBT : B*T ∈ Set.Icc (0 : ℝ) B :=
    ⟨mul_nonneg hB.le hT.1, mul_le_of_le_one_right hB.le hT.2⟩
  have hsmall (ω : Ω) (h : ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) (hcut : ‖g ω‖ ≤ B) :
      ‖f ω‖ * ‖g ω‖^2 ≤ 1 :=
    mul_le_one₀ (h.ordered.trans (hcut.trans hB1)) (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hcut.trans hB1))
  have hfull : {ω | ‖g ω‖ ≤ B} =ᵐ[μ] {ω | markedEvent (lengthTest B 1 1) (f ω) (g ω)} := by
    filter_upwards [hF] with ω hω
    obtain ⟨hr, hu⟩ := unit_bounds hω.1
    exact propext ⟨fun h => ⟨hsmall ω hω.1 h, hr, h, hu⟩, fun h => h.2.2.1⟩
  have hnum : {ω | lengthTest (B*T) S c ‖f ω‖ ‖g ω‖ (mark (f ω) (g ω))} =ᵐ[μ]
      {ω | markedEvent (lengthTest (B*T) S c) (f ω) (g ω)} := by
    filter_upwards [hF] with ω hω
    exact propext ⟨fun h => ⟨hsmall ω hω.1 (h.2.1.trans hBT.2), h⟩, fun h => h.2⟩
  rw [measureReal_congr hfull, measureReal_congr hnum,
    marked_mass Λ f g _ hc hF (hE B 1 1), hmean B ⟨hB.le, le_rfl⟩ 1 h1 1 h1,
    ThreeFrameIntegral.total, marked_mass Λ f g _ hc hF (hE _ S c), hmean _ hBT _ hS _ hC]
  exact ⟨ThreeFrameIntegral.diagonal B Z, ThreeFrameIntegral.conditional hB hZ T S c⟩

end Boxes

end Marks

end

end GrossCrossings.Directional.ThreeIncidence
