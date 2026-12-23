import GrossCrossings.Directional.ThreeMarkedMeasure
import GrossCrossings.Directional.ThreePoweredBox

/-!
# Uniform conditional boxes for the two marked frame laws

The two frame laws supply a real mass ratio for each unpowered test.
A conditioning event agrees almost everywhere with the corresponding
measurable full test. This suffices even if the ambient measure is
incomplete and the minimizing frame was selected nonmeasurably.
-/

namespace GrossCrossings.Directional.ThreePoweredLaw

open MeasureTheory ProbabilityTheory Set ThreeIncidence ThreeMarkPerturb ThreePoweredBox

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem conditional_ae {D E : Set Ω} (he : D =ᵐ[μ] E)
    (hE : MeasurableSet E) (A : Set Ω) :
    (μ[|D]).real A = μ.real (D ∩ A) / μ.real D := by
  have h : μ[|D] = μ[|E] := by
    unfold ProbabilityTheory.cond
    rw [measure_congr he, Measure.restrict_congr_set he]
  rw [h, conditional_real μ hE, measureReal_congr he,
    measureReal_congr (he.inter (Filter.EventuallyEq.refl _ A))]

private theorem support {Λ : Ω → Lattice} {f g : Ω → Space}
    (hF : ThreeMarkedMeasure.Good Λ μ f g) :
    ∀ᵐ ω ∂μ, 0 < ‖f ω‖ ∧ 0 < ‖g ω‖ ∧ ‖f ω‖ / ‖g ω‖ ≤ 1 ∧
      mark (f ω) (g ω) ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [hF] with ω h
  have hs : 0 < ‖f ω‖ := norm_pos_iff.mpr (h.1.indep.ne_zero 0)
  have ht : 0 < ‖g ω‖ := norm_pos_iff.mpr (h.1.indep.ne_zero 1)
  exact ⟨hs, ht, (div_le_one ht).mpr h.1.ordered, by unfold mark; positivity,
    (div_le_one (pow_pos hs 2)).mpr h.1.reduced⟩

variable [IsFiniteMeasure μ] (Λ : Ω → Lattice)
    [∀ ω, DiscreteTopology (Λ ω)] [∀ ω, IsZLattice ℝ (Λ ω)]
    (f g : Ω → Space) {Z : ℝ}
    (hc : ∀ ω, ZLattice.covolume (Λ ω) = 1)
    (hF : ThreeMarkedMeasure.Good Λ μ f g)

include hc hF

/-- Under the product cutoff, the squared ratio, squared product and
unsigned mark have the closed-box law of three independent uniforms. -/
theorem product (hZ : 0 < Z)
    (hE : ∀ c x y, MeasurableSet {ω | markedEvent (productTest c x y) (f ω) (g ω)})
    (hmean : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (∫ ω, ((markedFrames (Λ ω) (productTest c x y)).ncard : ℝ) ∂μ) / 4 =
        ThreeUniformBox.event c x y Z)
    {c X Y : ℝ} (hC : c ∈ Icc (0 : ℝ) 1) (hX : X ∈ Icc (0 : ℝ) 1)
    (hY : Y ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1} = 1 / Z ∧
    (μ[|{ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 2) (fun ω => (‖f ω‖ * ‖g ω‖ ^ 2) ^ 2)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c := by
  have hs := support hF
  have he : {ω | ‖f ω‖ * ‖g ω‖ ^ 2 ≤ 1} =ᵐ[μ]
      {ω | markedEvent (productTest 1 1 1) (f ω) (g ω)} := by
    filter_upwards [hs] with ω h
    exact propext ⟨fun hω => ⟨hω, h.2.2.1, hω, h.2.2.2.2⟩, fun hω => hω.1⟩
  refine ⟨(product_law Λ f g hc hF hZ hE hmean hC hX hY).1,
    product_box (s := fun ω => ‖f ω‖) (t := fun ω => ‖g ω‖)
      (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2.1) (hs.mono fun _ h => h.2.2.2)
      ?_ hX hY hC⟩
  intro x hx y hy z hz
  have sq_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : u^2 ∈ Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ hu.1 hu.2⟩
  have hr := (product_law Λ f g hc hF hZ hE hmean hz (sq_mem hx) (sq_mem hy)).2
  rw [Real.sqrt_sq hx.1, Real.sqrt_sq hy.1] at hr
  rw [conditional_ae he (hE 1 1 1)]
  exact hr

/-- Under the second-length cutoff, the fourth power of the ratio,
sixth power of the rescaled length and unsigned mark have the same law. -/
theorem second (hZ : 0 < Z) {B : ℝ} (hB : 0 < B) (hB1 : B ≤ 1)
    (hE : ∀ t x c, MeasurableSet {ω | markedEvent (lengthTest t x c) (f ω) (g ω)})
    (hmean : ∀ t ∈ Icc (0 : ℝ) B, ∀ x ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      (∫ ω, ((markedFrames (Λ ω) (lengthTest t x c)).ncard : ℝ) ∂μ) / 4 =
        ThreeFrameIntegral.box t x c Z)
    {c X Y : ℝ} (hC : c ∈ Icc (0 : ℝ) 1) (hX : X ∈ Icc (0 : ℝ) 1)
    (hY : Y ∈ Icc (0 : ℝ) 1) :
    μ.real {ω | ‖g ω‖ ≤ B} = B^6 / (2 * Z) ∧
    (μ[|{ω | ‖g ω‖ ≤ B}]).real
      (closedBox (fun ω => (‖f ω‖ / ‖g ω‖) ^ 4) (fun ω => (‖g ω‖ / B) ^ 6)
        (fun ω => mark (f ω) (g ω)) X Y c) = X * Y * c := by
  have hs := support hF
  have he : {ω | ‖g ω‖ ≤ B} =ᵐ[μ]
      {ω | markedEvent (lengthTest B 1 1) (f ω) (g ω)} := by
    filter_upwards [hs, hF] with ω h hfr
    apply propext
    refine ⟨fun hω => ⟨?_, h.2.2.1, hω, h.2.2.2.2⟩, fun hω => hω.2.2.1⟩
    have hle : ‖g ω‖ ≤ 1 := le_trans hω hB1
    exact mul_le_one₀ (hfr.1.ordered.trans hle) (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)
  refine ⟨(length_law Λ f g hc hF hZ hB hB1 hE hmean hC hX hY).1,
    second_box (s := fun ω => ‖f ω‖) (t := fun ω => ‖g ω‖) hB
      (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2.1) (hs.mono fun _ h => h.2.2.2)
      ?_ hX hY hC⟩
  intro x hx y hy z hz
  have hr := (length_law Λ f g hc hF hZ hB hB1 hE hmean hz hx hy).2
  rw [conditional_ae he (hE B 1 1), inter_eq_self_of_subset_right
    (fun _ h => h.2.1.trans (mul_le_of_le_one_right hB.le hy.2))]
  exact hr.trans (by ring)

end

end GrossCrossings.Directional.ThreePoweredLaw
