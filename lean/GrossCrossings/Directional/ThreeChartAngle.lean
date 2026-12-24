import GrossCrossings.Directional.ThreeAngleUnique
import GrossCrossings.Directional.ThreeLocalAngle
import GrossCrossings.Directional.ThreeMarkedMeasure

/-! # The local angle on a continuously labelled chart

All primitive pairs are continuously labelled. Repeated labels are
allowed. Agreement on overlaps follows from the lattice geometry.
For restrictions to a chart it suffices to know almost sure regularity
there. On the full ensemble this follows from the primitive-pair mean.
-/

namespace GrossCrossings.Directional.ThreeChartAngle

open MeasureTheory ThreeIncidence ThreeFrameRealization ThreeMarkPerturb
open ThreeLocalAngle
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {Ω ι : Type*} [TopologicalSpace Ω] (Λ : Ω → Lattice) (v w : ι → Ω → Space)

/-- Continuous local frame labels with no assumption of injectivity. -/
structure Labelling (Λ : Ω → Lattice) (v w : ι → Ω → Space) : Prop where
  left : ∀ i, Continuous (v i)
  right : ∀ i, Continuous (w i)
  all : ∀ ω, Set.range (fun i => (v i ω, w i ω)) = primitive (Λ ω)

variable [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1) (H : Labelling Λ v w)

include hc H

theorem agree : Agree v w := by
  intro i j ω hi hj
  have hp (k : ι) : (v k ω, w k ω) ∈ primitive (Λ ω) := by
    rw [← H.all ω]
    exact Set.mem_range_self k
  exact ThreeAngleUnique.mark_eq (hc ω) (hp i) hi.2.1 hi.2.2.1 hi.2.2.2
    (hp j) hj.2.1 hj.2.2.1 hj.2.2.2

/-- At a strict minimizing frame the local coordinate is continuous,
regardless of how the minimizing frame was chosen. -/
theorem at_frame {ω : Ω} {x y : Space} (hf : ThreeSaturation.Frame (Λ ω) x y)
    (hlt : ‖x‖ < ‖y‖) (hp : ‖x‖ * ‖y‖ ^ 2 < 1) (hr : 2 * |⟪x, y⟫| < ‖x‖ ^ 2) :
    U v w ω = mark x y ∧ ContinuousAt (U v w) ω := by
  have hm := mem_primitive hf
  rw [← H.all ω] at hm
  obtain ⟨i, hi⟩ := hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
  have hω : ω ∈ region v w i :=
    ⟨norm_pos_iff.mpr (hf.indep.ne_zero 0), hlt, hp, hr⟩
  have ha := agree Λ v w hc H
  exact ⟨U_eq v w ha hω, continuousAt_U v w H.left H.right ha hω⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} {κ : ℝ≥0∞} {f g : Ω → Space}

theorem measurable_U [OpensMeasurableSpace Ω] : Measurable (U v w) :=
  ThreeLocalAngle.measurable_U v w H.left H.right (agree Λ v w hc H)

/-- Chart form. Restrict the full-measure set of regular samples,
without imposing an invariant mean formula on a proper chart. -/
theorem ae_U_of_good (hF : ThreeMarkedMeasure.Good Λ μ f g) :
    ∀ᵐ ω ∂μ, ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 →
      U v w ω = mark (f ω) (g ω) ∧ ContinuousAt (U v w) ω := by
  filter_upwards [hF] with ω hω
  obtain ⟨h, hlt, hr, hn⟩ := hω
  exact fun hp => at_frame Λ v w hc H h hlt (lt_of_le_of_ne hp hn) hr

/-- The closed cutoff is admissible because the primitive mean excludes
its boundary almost surely. No measurability of f or g is needed. -/
theorem ae_U (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) κ)
    (hf : ∀ ω, ThreeSaturation.Frame (Λ ω) (f ω) (g ω)) :
    ∀ᵐ ω ∂μ, ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1 →
      U v w ω = mark (f ω) (g ω) ∧ ContinuousAt (U v w) ω :=
  ae_U_of_good Λ v w hc H (ThreeMarkedMeasure.good_of_frame Λ hm hf)

end

end GrossCrossings.Directional.ThreeChartAngle
