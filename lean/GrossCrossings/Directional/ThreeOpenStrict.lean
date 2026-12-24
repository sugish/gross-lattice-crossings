import GrossCrossings.Directional.ThreeOpenAngle

/-! # The open strict region on the quotient

Every point of the image has a genuine ambient shortest pair, without
any exceptional-set qualification. Only the reverse inclusion from the
closed conditioning event uses the limiting primitive mean formula.
-/

namespace GrossCrossings.Directional.ThreeOpenStrict

open MeasureTheory Set ThreeIncidence ThreeFrameRealization ThreeMarkPerturb ThreeOpenAngle
open scoped ENNReal RealInnerProductSpace

variable {R Ω ι : Type*} [TopologicalSpace R] [TopologicalSpace Ω]
    (Λ : Ω → Lattice) (π : R → Ω) (v w : ι → R → Space)
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (H : ThreeChartAngle.Labelling (Λ ∘ π) v w)
    (hπ : IsOpenQuotientMap π)

include H hπ

omit [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)] in
theorem mem_of_frame {ω : Ω} {x y : Space} (hf : ThreeSaturation.Frame (Λ ω) x y)
    (hlt : ‖x‖ < ‖y‖) (hs : ‖x‖ * ‖y‖ ^ 2 < 1) (hr : 2 * |⟪x, y⟫| < ‖x‖ ^ 2) :
    ω ∈ active π v w := by
  obtain ⟨r, rfl⟩ := hπ.surjective ω
  have hp : (x,y) ∈ primitive ((Λ ∘ π) r) := mem_primitive hf
  rw [← H.all r] at hp
  obtain ⟨i, hi⟩ := hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
  exact ⟨r, mem_iUnion.mpr ⟨i, norm_pos_iff.mpr (hf.indep.ne_zero 0), hlt, hs, hr⟩, rfl⟩

include hc

/-- Pointwise statement, valid in particular at every arithmetic sample
in the open set. -/
theorem frame_of_mem {ω : Ω} (hω : ω ∈ active π v w) :
    ∃ x y, ThreeSaturation.Frame (Λ ω) x y ∧ ‖x‖ < ‖y‖ ∧ ‖x‖ * ‖y‖ ^ 2 < 1 ∧
      2 * |⟪x, y⟫| < ‖x‖ ^ 2 ∧ U π v w hπ ω = mark x y := by
  obtain ⟨r, hr, rfl⟩ := hω
  obtain ⟨i, _, hlt, hs, ha⟩ := mem_iUnion.mp hr
  have hp : (v i r, w i r) ∈ primitive ((Λ ∘ π) r) := by
    rw [← H.all r]
    exact mem_range_self i
  have he : (v i r, w i r) ∈ frames (Λ (π r)) ‖v i r‖ ‖w i r‖ := by
    rw [ThreePrimitiveLaw.frames_eq]
    exact ⟨hp, hlt.le, ha.le, le_rfl, le_rfl⟩
  have hf := ambient_frame (hc (π r)) he.1 hs
  exact ⟨_, _, hf, hlt, hs, ha, (at_frame Λ π v w hc H hπ hf hlt hs ha).1⟩

/-- The open region misses at most a null part of the limiting event.
There is no assumption on ties under the approximating laws. -/
theorem exists_open [MeasurableSpace Ω] {μ : Measure Ω} {κ : ℝ≥0∞} {f g : Ω → Space}
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) :
    ∃ G : Set Ω, IsOpen G ∧
      (∀ᵐ ω ∂μ, ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 → ω ∈ G) ∧
      ∀ ω ∈ G, ∃ x y, ThreeSaturation.Frame (Λ ω) x y ∧ ‖x‖ < ‖y‖ ∧
        ‖x‖ * ‖y‖ ^ 2 < 1 ∧ 2 * |⟪x, y⟫| < ‖x‖ ^ 2 ∧ U π v w hπ ω = mark x y := by
  refine ⟨active π v w, isOpen_active Λ π v w H hπ, ?_,
    fun _ hω => frame_of_mem Λ π v w hc H hπ hω⟩
  have hF := ThreeMarkedMeasure.good_of_frame Λ hm hf
  filter_upwards [hF] with ω hω
  obtain ⟨h, hlt, hr, hn⟩ := hω
  exact fun hp => mem_of_frame Λ π v w H hπ h hlt (lt_of_le_of_ne hp hn) hr

end GrossCrossings.Directional.ThreeOpenStrict
