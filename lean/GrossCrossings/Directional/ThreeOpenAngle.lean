import GrossCrossings.Directional.ThreeChartAngle
import Mathlib.Topology.Maps.OpenQuotient

/-! # Descent of the angle through an open quotient of frame parameters

Continuous labels are required only on the parameter space R. Their
values exhaust the primitive pairs of the lattice at the image point.
The auxiliary choice of a preimage need not be measurable. The only
measure and mean formula in the argument live on the quotient Ω.
-/

namespace GrossCrossings.Directional.ThreeOpenAngle

noncomputable section

open MeasureTheory Set ThreeIncidence ThreeFrameRealization ThreeMarkPerturb
open ThreeLocalAngle (region)
open scoped ENNReal RealInnerProductSpace

variable {R Ω ι : Type*} [TopologicalSpace R] [TopologicalSpace Ω]
    (Λ : Ω → Lattice) (π : R → Ω) (v w : ι → R → Space)

/-- Any preimage can be used. Independence of this choice is proved by
`fiber_eq` and `U_comp`. -/
def U (hπ : IsOpenQuotientMap π) (ω : Ω) : ℝ :=
  ThreeLocalAngle.U v w (hπ.surjective ω).choose

theorem U_mem (hπ : IsOpenQuotientMap π) (ω : Ω) : U π v w hπ ω ∈ Ico (0 : ℝ) 1 :=
  ThreeLocalAngle.U_mem v w _

/-- Image of the union of all strict regions in the covering space. -/
def active := π '' (⋃ i, region v w i)

variable [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (H : ThreeChartAngle.Labelling (Λ ∘ π) v w)
    (hπ : IsOpenQuotientMap π)

local instance discretePullback (r : R) : DiscreteTopology ((Λ ∘ π) r) :=
  inferInstanceAs (DiscreteTopology (Λ (π r)))

local instance latticePullback (r : R) : IsZLattice ℝ ((Λ ∘ π) r) :=
  inferInstanceAs (IsZLattice ℝ (Λ (π r)))

include H

omit [TopologicalSpace Ω] [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)] in
private theorem relabel {x y : R} (e : π x = π y) {i : ι} (hx : x ∈ region v w i) :
    ∃ j, y ∈ region v w j ∧ mark (v i x) (w i x) = mark (v j y) (w j y) := by
  have hr : (v i x, w i x) ∈ Set.range (fun j => (v j y, w j y)) := by
    rw [H.all y, Function.comp_apply, ← e, ← Function.comp_apply (f := Λ) (g := π), ← H.all x]
    exact Set.mem_range_self i
  obtain ⟨j, hj⟩ := hr
  obtain ⟨hv, hw⟩ := Prod.mk.inj hj
  refine ⟨j, ?_, ?_⟩
  · rw [region, Set.mem_ofPred_eq, hv, hw]
    exact hx
  rw [hv, hw]

include hc

omit [TopologicalSpace Ω] in
/-- The primitive sets over the same base point are identical, and the
angle is unchanged under every relabelling, even outside the strict set. -/
theorem fiber_eq {x y : R} (e : π x = π y) :
    ThreeLocalAngle.U v w x = ThreeLocalAngle.U v w y := by
  have hag := ThreeChartAngle.agree (Λ ∘ π) v w (fun r => hc (π r)) H
  by_cases hx : x ∈ ⋃ i, region v w i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj, he⟩ := relabel Λ π v w H e hi
    rw [ThreeLocalAngle.U_eq v w hag hi, ThreeLocalAngle.U_eq v w hag hj, he]
  have hy : y ∉ ⋃ j, region v w j := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨i, hi, _⟩ := relabel Λ π v w H e.symm hj
    exact hx (mem_iUnion.mpr ⟨i, hi⟩)
  rw [ThreeLocalAngle.U_zero v w hx, ThreeLocalAngle.U_zero v w hy]

include hπ

theorem U_comp : U π v w hπ ∘ π = ThreeLocalAngle.U v w := by
  funext x
  exact fiber_eq Λ π v w hc H (hπ.surjective (π x)).choose_spec

omit hc [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)] in
theorem isOpen_active : IsOpen (active π v w) :=
  hπ.isOpenMap _ (isOpen_iUnion (ThreeLocalAngle.isOpen_region v w H.left H.right))

theorem continuousAt_U {ω : Ω} (hω : ω ∈ active π v w) :
    ContinuousAt (U π v w hπ) ω := by
  obtain ⟨x, hx, rfl⟩ := hω
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  rw [← hπ.continuousAt_comp_iff, U_comp Λ π v w hc H hπ]
  exact ThreeLocalAngle.continuousAt_U v w H.left H.right
    (ThreeChartAngle.agree (Λ ∘ π) v w (fun r => hc (π r)) H) hi

omit hc H [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)] in
theorem U_zero {ω : Ω} (hω : ω ∉ active π v w) : U π v w hπ ω = 0 := by
  apply ThreeLocalAngle.U_zero
  exact fun hx => hω ⟨_, hx, (hπ.surjective ω).choose_spec⟩

/-- Pointwise compatibility at every strict minimizing pair. -/
theorem at_frame {ω : Ω} {x y : Space} (hf : ThreeSaturation.Frame (Λ ω) x y)
    (hlt : ‖x‖ < ‖y‖) (hs : ‖x‖ * ‖y‖ ^ 2 < 1) (hr : 2 * |⟪x, y⟫| < ‖x‖ ^ 2) :
    U π v w hπ ω = mark x y ∧ ContinuousAt (U π v w hπ) ω := by
  obtain ⟨r, rfl⟩ := hπ.surjective ω
  have he := ThreeChartAngle.at_frame (Λ ∘ π) v w (fun r => hc (π r)) H
    (ω := r) hf hlt hs hr
  rw [← U_comp Λ π v w hc H hπ] at he
  exact ⟨he.1, hπ.continuousAt_comp_iff.mp he.2⟩

variable [MeasurableSpace Ω]

theorem measurable_U [OpensMeasurableSpace Ω] : Measurable (U π v w hπ) := by
  classical
  let S := active π v w
  have hs : IsOpen S := isOpen_active Λ π v w H hπ
  have hcont : ContinuousOn (U π v w hπ) S :=
    fun _ h => (continuousAt_U Λ π v w hc H hπ h).continuousWithinAt
  have he : S.piecewise (U π v w hπ) (fun _ => 0) = U π v w hπ := by
    funext ω
    by_cases h : ω ∈ S
    · exact piecewise_eq_of_mem _ _ _ h
    rw [piecewise_eq_of_notMem _ _ _ h, U_zero π v w hπ h]
  exact he ▸ hcont.measurable_piecewise continuousOn_const hs.measurableSet

/-- Only the downstairs ensemble requires a primitive mean formula.
The limiting product cut may be closed. -/
theorem ae_U {μ : Measure Ω} {κ : ℝ≥0∞} {f g : Ω → Space}
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) :
    ∀ᵐ ω ∂μ, ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 →
      U π v w hπ ω = mark (f ω) (g ω) ∧ ContinuousAt (U π v w hπ) ω := by
  have hF := ThreeMarkedMeasure.good_of_frame Λ hm hf
  filter_upwards [hF] with ω hω
  obtain ⟨h, hlt, hr, hn⟩ := hω
  exact fun hp => at_frame Λ π v w hc H hπ h hlt (lt_of_le_of_ne hp hn) hr

end

end GrossCrossings.Directional.ThreeOpenAngle
