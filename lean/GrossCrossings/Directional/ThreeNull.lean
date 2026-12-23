import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
# Null sets for ordered pairs of vectors in three dimensions

The six-dimensional volume calculation uses spherical sections. The
transfer to samples assumes the primitive-frame mean identity on Borel
sets. To get atomless marginals it suffices that the reported lengths
come from some frame almost surely. No measurable frame selection is
needed. See sections 2 and 5 of `three-minima.md`.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreeNull

open MeasureTheory Set Metric
open scoped InnerProductSpace ENNReal

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Four exceptions with spherical sections when the second vector is fixed. -/
def vertical (a : ℝ) : Set (E × E) :=
  {p | ‖p.1‖ = ‖p.2‖} ∪
  {p | 2 * |⟪p.1, p.2⟫_ℝ| = ‖p.1‖ ^ 2} ∪
  {p | ‖p.1‖ = a} ∪
  {p | ‖p.1‖ * ‖p.2‖ ^ 2 = 1}

/-- The two prescribed radii are fixed before taking the null set. -/
def exceptional (a b : ℝ) : Set (E × E) :=
  vertical a ∪ {p | ‖p.2‖ = b}

theorem vertical_closed (a : ℝ) : IsClosed (vertical a) := by
  unfold vertical
  repeat' first | apply IsClosed.union | apply isClosed_eq | fun_prop

theorem exceptional_measurable (a b : ℝ) : MeasurableSet (exceptional a b) := by
  exact ((vertical_closed a).union (isClosed_eq continuous_snd.norm continuous_const)).measurableSet

/-- Completing a square avoids a general theorem about polynomial zero sets. -/
theorem shear_spheres (v z : E) (h : 2 * |⟪v, z⟫_ℝ| = ‖v‖ ^ 2) :
    v ∈ sphere z ‖z‖ ∪ sphere (-z) ‖z‖ := by
  rcases le_total 0 ⟪v, z⟫_ℝ with hpos | hneg
  · left
    rw [mem_sphere, dist_eq_norm]
    rw [abs_of_nonneg hpos] at h
    nlinarith [norm_sub_sq_real v z, norm_nonneg (v-z), norm_nonneg z]
  · right
    rw [mem_sphere, dist_eq_norm, sub_neg_eq_add]
    rw [abs_of_nonpos hneg] at h
    nlinarith [norm_add_sq_real v z, norm_nonneg (v+z), norm_nonneg z]

theorem vertical_section_null (a : ℝ) (z : E) :
    volume ((fun v : E => (v, z)) ⁻¹' vertical a) = 0 := by
  have sphere_zero (x : E) (r : ℝ) : volume (sphere x r) = 0 :=
    Measure.addHaar_sphere volume x r
  apply measure_mono_null _
    (measure_union_null (measure_union_null (measure_union_null
      (sphere_zero 0 ‖z‖) (measure_union_null (sphere_zero z ‖z‖) (sphere_zero (-z) ‖z‖)))
      (sphere_zero 0 a)) (sphere_zero 0 (1 / ‖z‖ ^ 2)))
  intro v hv
  simp only [mem_preimage, vertical, mem_union, mem_ofPred_eq] at hv
  rcases hv with ((heq | hshear) | ha) | hprod
  · exact Or.inl (Or.inl (Or.inl (by simpa [mem_sphere] using heq)))
  · exact Or.inl (Or.inl (Or.inr (shear_spheres v z hshear)))
  · exact Or.inl (Or.inr (by simpa [mem_sphere] using ha))
  · have hn : ‖z‖ ^ 2 ≠ 0 := by
      intro hx
      rw [hx, mul_zero] at hprod
      exact zero_ne_one hprod
    right
    rw [mem_sphere, dist_zero_right, eq_div_iff hn]
    exact hprod

theorem vertical_null (a : ℝ) : volume (vertical a) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (vertical_closed a).measurableSet]
  simp only [vertical_section_null, lintegral_zero]

/-- Six-dimensional Lebesgue measure, with no reduction or independence restriction. -/
theorem exceptional_null (a b : ℝ) : volume (exceptional a b) = 0 := by
  apply measure_union_null (vertical_null a)
  rw [Measure.volume_eq_prod, Measure.prod_apply
    (isClosed_eq continuous_snd.norm continuous_const).measurableSet]
  have hs (v : E) : volume (Prod.mk v ⁻¹' {p : E × E | ‖p.2‖ = b}) = 0 := by
    apply measure_mono_null _ (Measure.addHaar_sphere volume (0 : E) b)
    intro z hz
    rw [mem_sphere, dist_zero_right]
    exact hz
  simp only [hs, lintegral_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {frames : Ω → Set (E × E)} {c : ℝ≥0∞}

/-- The external ordered primitive-frame mean formula on indicator functions.
In the Haar application the intensity is 1 / (ζ(3) ζ(2)). -/
def FrameMean (μ : Measure Ω) (frames : Ω → Set (E × E)) (c : ℝ≥0∞) : Prop :=
  ∀ s : Set (E × E), MeasurableSet s →
    Measurable (fun ω => Measure.count (frames ω ∩ s)) ∧
      (∫⁻ ω, Measure.count (frames ω ∩ s) ∂μ) = c * volume s

theorem FrameMean.ae_avoid (hm : FrameMean μ frames c)
    {s : Set (E × E)} (hs : MeasurableSet s) (hz : volume s = 0) :
    ∀ᵐ ω ∂μ, ∀ p ∈ frames ω, p ∉ s := by
  obtain ⟨hcount, hmean⟩ := hm s hs
  rw [hz, mul_zero] at hmean
  filter_upwards [(lintegral_eq_zero_iff hcount).mp hmean] with ω hω
  have he : frames ω ∩ s = ∅ := Measure.count_eq_zero_iff.mp hω
  intro p hp hps
  have hx : p ∈ frames ω ∩ s := ⟨hp, hps⟩
  rw [he] at hx
  exact hx

theorem FrameMean.ae_regular (hm : FrameMean μ frames c) (a b : ℝ) :
    ∀ᵐ ω ∂μ, ∀ p ∈ frames ω,
      ‖p.1‖ ≠ ‖p.2‖ ∧ 2 * |⟪p.1, p.2⟫_ℝ| ≠ ‖p.1‖ ^ 2 ∧
      ‖p.1‖ ≠ a ∧ ‖p.2‖ ≠ b ∧ ‖p.1‖ * ‖p.2‖ ^ 2 ≠ 1 := by
  filter_upwards [hm.ae_avoid (exceptional_measurable a b) (exceptional_null a b)]
    with ω hω
  intro p hp
  have h := hω p hp
  simp only [exceptional, vertical, mem_union, mem_ofPred_eq, not_or] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.2, h.1.2⟩

/-- A reported pair of lengths obtained from a frame, allowing ties. -/
def Realized (μ : Measure Ω) (frames : Ω → Set (E × E)) (F : Ω → ℝ × ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∃ p ∈ frames ω, F ω = (‖p.1‖, ‖p.2‖)

variable {F : Ω → ℝ × ℝ}

theorem FrameMean.ae_lengths (hm : FrameMean μ frames c)
    (hr : Realized μ frames F) (a b : ℝ) :
    ∀ᵐ ω ∂μ, (F ω).1 ≠ (F ω).2 ∧ (F ω).1 ≠ a ∧ (F ω).2 ≠ b ∧
      (F ω).1 * (F ω).2 ^ 2 ≠ 1 := by
  filter_upwards [hm.ae_regular a b, hr] with ω hw hf
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨h₁, _, h₂, h₃, h₄⟩ := hw p hp
  rw [he]
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- These are the two marginal hypotheses used by the rectangular transfer. -/
theorem FrameMean.atomless_marginals (hm : FrameMean μ frames c)
    (hr : Realized μ frames F) (hF : Measurable F) :
    NullSingletonClass (μ.map F).fst ∧ NullSingletonClass (μ.map F).snd := by
  constructor
  · refine ⟨fun a => ?_⟩
    rw [Measure.fst_apply (measurableSet_singleton a),
      Measure.map_apply hF (measurable_fst (measurableSet_singleton a))]
    have hn : ∀ᵐ ω ∂μ, (F ω).1 ≠ a := (hm.ae_lengths hr a 0).mono fun _ h => h.2.1
    simpa only [ae_iff, Ne, not_not, preimage, mem_ofPred_eq, mem_singleton_iff] using hn
  · refine ⟨fun b => ?_⟩
    rw [Measure.snd_apply (measurableSet_singleton b),
      Measure.map_apply hF (measurable_snd (measurableSet_singleton b))]
    have hn : ∀ᵐ ω ∂μ, (F ω).2 ≠ b := (hm.ae_lengths hr 0 b).mono fun _ h => h.2.2.1
    simpa only [ae_iff, Ne, not_not, preimage, mem_ofPred_eq, mem_singleton_iff] using hn

end GrossCrossings.Directional.ThreeNull
