import GrossCrossings.Directional.ThreeNull
import GrossCrossings.Directional.ThreeSaturation
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Successive minima from ordered primitive-frame counts

The first minimum is the least first length of a primitive frame. The
second is the least maximum of the two lengths, even at a tie. Their
sublevel events are thus positive-count events. This removes a separate
measurability assumption on the minima in the marginal nullity argument.
The frame mean formula itself remains an input.
-/

namespace GrossCrossings.Directional.ThreeFrameRealization

open MeasureTheory Set ThreeNull ThreeSaturation
open scoped ENNReal

noncomputable section

/-- Ordered primitive pairs, defined by the full lattice section of their plane. -/
def primitive (L : Submodule ℤ E) : Set (E × E) :=
  {p | p.1 ∈ L ∧ p.2 ∈ L ∧ LinearIndependent ℝ ![p.1,p.2] ∧
    plane L p.1 p.2 = Submodule.span ℤ ({p.1,p.2} : Set E)}

variable {L : Submodule ℤ E} {u v x y : E}

theorem mem_primitive (h : Frame L u v) : (u,v) ∈ primitive L :=
  ⟨h.left, h.right, h.indep, h.saturated⟩

/-- At least one member of every independent pair lies off the first line. -/
theorem one_off_line (hu : u ≠ 0) (hi : LinearIndependent ℝ ![x,y]) :
    LinearIndependent ℝ ![u,x] ∨ LinearIndependent ℝ ![u,y] := by
  by_cases hux : LinearIndependent ℝ ![u,x]
  · exact Or.inl hux
  have hx0 : x ≠ 0 := hi.ne_zero 0
  rw [LinearIndependent.pair_iff' hu] at hux
  push Not at hux
  obtain ⟨a, ha⟩ := hux
  have ha0 : a ≠ 0 := by
    intro hz
    apply hx0
    rw [← ha, hz, zero_smul]
  right
  rw [LinearIndependent.pair_iff' hu]
  intro b hb
  apply (LinearIndependent.pair_iff' hx0).mp hi (b / a)
  rw [← ha, smul_smul, div_mul_cancel₀ _ ha0, hb]

theorem second_le_max (h : Frame L u v) (hx : x ∈ L) (hy : y ∈ L)
    (hi : LinearIndependent ℝ ![x,y]) : ‖v‖ ≤ max ‖x‖ ‖y‖ := by
  have hu : u ≠ 0 := h.indep.ne_zero 0
  rcases one_off_line hu hi with hux | huy
  · exact le_max_of_le_left (h.second x hx hux)
  · exact le_max_of_le_right (h.second y hy huy)

private theorem least_norm [DiscreteTopology L] (P : E → Prop)
    (h : ∃ x ∈ L, P x) :
    ∃ u ∈ L, P u ∧ ∀ z ∈ L, P z → ‖u‖ ≤ ‖z‖ := by
  obtain ⟨x,hx,hp⟩ := h
  let S := {z : E | z ∈ L ∧ P z ∧ ‖z‖ ≤ ‖x‖}
  have hfin : (Metric.closedBall (0:E) ‖x‖ ∩ (L : Set E)).Finite := by
    change (_ ∩ (L.toAddSubgroup : Set E)).Finite
    have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  have hs : S.Finite := hfin.subset fun z hz =>
    ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.2.2), hz.1⟩
  obtain ⟨u,hu,hmin⟩ := Set.exists_min_image S (fun z => ‖z‖) hs ⟨x,hx,hp,le_rfl⟩
  refine ⟨u,hu.1,hu.2.1,fun z hz hzp => ?_⟩
  rcases le_total ‖z‖ ‖x‖ with hzx | hxz
  · exact hmin z ⟨hz,hzp,hzx⟩
  · exact hu.2.2.trans hxz

/-- A discrete lattice containing any independent pair has a shortest one. -/
theorem exists_frame [DiscreteTopology L] (hx : x ∈ L) (hy : y ∈ L)
    (hi : LinearIndependent ℝ ![x,y]) : ∃ u v, Frame L u v := by
  obtain ⟨u,hu,hu0,h₁⟩ := least_norm (L := L) (· ≠ 0) ⟨x,hx,hi.ne_zero 0⟩
  have h : ∃ z ∈ L, LinearIndependent ℝ ![u,z] := by
    rcases one_off_line hu0 hi with hux | huy
    · exact ⟨x,hx,hux⟩
    · exact ⟨y,hy,huy⟩
  obtain ⟨v,hv,huv,h₂⟩ := least_norm (fun z => LinearIndependent ℝ ![u,z]) h
  exact ⟨u,v,hu,hv,huv,h₁,h₂⟩

theorem first_least (h : Frame L u v) :
    IsLeast ((fun p : E × E => ‖p.1‖) '' primitive L) ‖u‖ := by
  refine ⟨⟨(u,v), mem_primitive h, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact h.first p.1 hp.1 (hp.2.2.1.ne_zero 0)

theorem second_least (h : Frame L u v) :
    IsLeast ((fun p : E × E => max ‖p.1‖ ‖p.2‖) '' primitive L) ‖v‖ := by
  refine ⟨⟨(u,v), mem_primitive h, max_eq_right h.ordered⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact second_le_max h hp.1 hp.2.1 hp.2.2.1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : ℝ≥0∞}
  {frames : Ω → Set (E × E)} {Λ : Ω → Submodule ℤ E} {F : Ω → ℝ × ℝ}

/-- Measurability of a least frame statistic needs only the counting
part of the mean formula, without a measurable choice of minimizers. -/
theorem measurable_least (hm : FrameMean μ frames c) {Q : E × E → ℝ}
    (hQ : Measurable Q) {G : Ω → ℝ}
    (h : ∀ ω, IsLeast (Q '' frames ω) (G ω)) : Measurable G := by
  apply measurable_of_Iic
  intro a
  let S := Q ⁻¹' Iic a
  let H := fun ω => Measure.count (frames ω ∩ S)
  have hH : Measurable H := (hm S (hQ measurableSet_Iic)).1
  have he : G ⁻¹' Iic a = H ⁻¹' ({0}ᶜ) := by
    ext ω
    change G ω ≤ a ↔ Measure.count (frames ω ∩ S) ≠ 0
    rw [Ne, Measure.count_eq_zero_iff, ← Ne, ← Set.nonempty_iff_ne_empty]
    constructor
    · intro hg
      obtain ⟨p,hp,hp'⟩ := (h ω).1
      exact ⟨p,hp,show Q p ≤ a from hp'.le.trans hg⟩
    · rintro ⟨p,hp,hpa⟩
      exact ((h ω).2 ⟨p,hp,rfl⟩).trans hpa
  rw [he]
  exact hH (measurableSet_singleton 0).compl

/-- This hypothesis is pointwise, and does not select a measurable frame. -/
def Minima (Λ : Ω → Submodule ℤ E) (F : Ω → ℝ × ℝ) : Prop :=
  ∀ ω, ∃ u v, Frame (Λ ω) u v ∧ F ω = (‖u‖,‖v‖)

theorem Minima.realized (h : Minima Λ F) : Realized μ (primitive ∘ Λ) F := by
  exact Filter.Eventually.of_forall fun ω => by
    obtain ⟨u,v,hf,he⟩ := h ω
    exact ⟨(u,v), mem_primitive hf, he⟩

theorem Minima.measurable (h : Minima Λ F) (hm : FrameMean μ (primitive ∘ Λ) c) :
    Measurable F := by
  have h₁ : Measurable (fun ω => (F ω).1) := by
    apply measurable_least hm measurable_fst.norm
    intro ω
    obtain ⟨u,v,hf,he⟩ := h ω
    rw [he]
    exact first_least hf
  have h₂ : Measurable (fun ω => (F ω).2) := by
    apply measurable_least hm (measurable_fst.norm.max measurable_snd.norm)
    intro ω
    obtain ⟨u,v,hf,he⟩ := h ω
    rw [he]
    exact second_least hf
  exact h₁.prodMk h₂

theorem Minima.atomless (h : Minima Λ F) (hm : FrameMean μ (primitive ∘ Λ) c) :
    NullSingletonClass (μ.map F).fst ∧ NullSingletonClass (μ.map F).snd :=
  hm.atomless_marginals h.realized (h.measurable hm)

/-- Minima defined over all lattice vectors and all independent pairs. -/
def minima (L : Submodule ℤ E) : ℝ × ℝ :=
  (sInf {r | ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ = r},
   sInf {r | ∃ x ∈ L, ∃ y ∈ L, LinearIndependent ℝ ![x,y] ∧ max ‖x‖ ‖y‖ = r})

theorem minima_eq (h : Frame L u v) : minima L = (‖u‖,‖v‖) := by
  unfold minima
  congr 1
  · apply IsLeast.csInf_eq
    refine ⟨⟨u,h.left,h.indep.ne_zero 0,rfl⟩,?_⟩
    rintro _ ⟨x,hx,hx0,rfl⟩
    exact h.first x hx hx0
  · apply IsLeast.csInf_eq
    refine ⟨⟨u,h.left,v,h.right,h.indep,max_eq_right h.ordered⟩,?_⟩
    rintro _ ⟨x,hx,y,hy,hi,rfl⟩
    exact second_le_max h hx hy hi

omit [MeasurableSpace Ω] in
theorem minima_of_discrete [∀ ω, DiscreteTopology (Λ ω)]
    (h : ∀ ω, ∃ x ∈ Λ ω, ∃ y ∈ Λ ω, LinearIndependent ℝ ![x,y]) :
    Minima Λ (minima ∘ Λ) := by
  intro ω
  obtain ⟨x,hx,y,hy,hi⟩ := h ω
  obtain ⟨u,v,hf⟩ := exists_frame hx hy hi
  exact ⟨u,v,hf,minima_eq hf⟩

end
end GrossCrossings.Directional.ThreeFrameRealization
