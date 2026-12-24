import GrossCrossings.Directional.WindowTransferRadii
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! # Absence of atoms for all three absolute cosines -/

noncomputable section

namespace GrossCrossings.Directional.WindowFixed

open MeasureTheory Filter Topology ThreeFrameRealization
open scoped RealInnerProductSpace ENNReal

private def cone (b : ℝ) : Set (Space × Space) :=
  {p | ⟪p.1,p.2⟫ ^ 2 = b ^ 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2)}

private theorem closed_cone (b : ℝ) : IsClosed (cone b) := by
  apply isClosed_eq <;> fun_prop

private theorem in_slice {x y : Space} {b t : ℝ} (h : (x,y+t • x) ∈ cone b) :
    (1-b^2) * (⟪x,y⟫ + t * ‖x‖ ^ 2) ^ 2 =
      b^2 * (‖x‖^2 * ‖y‖^2 - ⟪x,y⟫^2) := by
  change ⟪x,y+t • x⟫ ^ 2 = b ^ 2 * (‖x‖ ^ 2 * ‖y+t • x‖ ^ 2) at h
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_add_sq_real, real_inner_smul_right, real_inner_comm x y,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  linear_combination h

private theorem almost_slice {x : Space} (hx : x ≠ 0) (y : Space) {b : ℝ} (hb : b^2 ≠ 1) :
    ∀ᵐ t : ℝ, (x,y+t • x) ∉ cone b := by
  by_cases h : ∃ u : ℝ, (x,y+u • x) ∈ cone b
  · obtain ⟨u,hu⟩ := h
    have hz : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    let v := (-2 * ⟪x,y⟫ - u * ‖x‖^2) / ‖x‖^2
    have off (s : ℝ) : ∀ᵐ t : ℝ, t ≠ s := by simp [ae_iff]
    filter_upwards [off u,off v] with t ht hv htu
    have he := mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hb))
      ((in_slice htu).trans (in_slice hu).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h₁|h₂
    · exact ht (mul_right_cancel₀ hz (add_left_cancel h₁))
    apply hv
    exact (eq_div_iff hz).mpr (by linarith only [h₂])
  exact Eventually.of_forall fun t ht => h ⟨t,ht⟩

private theorem null_cone {b : ℝ} (hb : b^2 ≠ 1) : volume (cone b) = 0 := by
  rw [Measure.volume_eq_prod,Measure.prod_apply (closed_cone b).measurableSet]
  trans ∫⁻ _ : Space, (0 : ℝ≥0∞)
  swap
  · exact lintegral_zero
  apply lintegral_congr_ae
  have hn : ∀ᵐ x : Space, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  let S := (Prod.mk x ⁻¹' cone b)ᶜ
  have hs : MeasurableSet S :=
    ((closed_cone b).measurableSet.preimage (measurable_const.prodMk measurable_id)).compl
  have hh : ∀ᵐ y : Space, y ∈ S :=
    ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ Space x) volume volume hs
      (fun y => almost_slice hx y hb)
  simpa only [ae_iff, S, Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hh

variable {R X Ω : Type*} [TopologicalSpace R] [TopologicalSpace X]
    {π : R → X} {e : R → (Space ≃L[ℝ] Space)}
    {L : Submodule ℤ Space} {Λ : R → Submodule ℤ Space}
    {F : X → Observation} [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω]
    {m : Measure Ω} {μ : ProbabilityMeasure X}
    {r : Ω → R} {c : ℝ≥0∞} [∀ s, DiscreteTopology (Λ s)]

theorem primitive_angles {A : Ω → Submodule ℤ Space}
    (hm : ThreeNull.FrameMean m (primitive ∘ A) c) (b : ℝ) :
    ∀ᵐ ω ∂m, ∀ p ∈ primitive (A ω), |cosine p.1 p.2| ≠ b := by
  by_cases hb : b ^ 2 = 1
  · filter_upwards with ω p hp he
    have hi := hp.2.2.1
    have hb' : b = 1 := by
      have hn : 0 ≤ b := he ▸ abs_nonneg _
      nlinarith
    obtain ⟨hx,t,_,ht⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff p.1 p.2).mp
      (he.trans hb')
    exact (LinearIndependent.pair_iff' hx).mp hi t ht.symm
  filter_upwards [hm.ae_avoid (closed_cone b).measurableSet (null_cone hb)] with ω hw p hp he
  have hx : p.1 ≠ 0 := hp.2.2.1.ne_zero 0
  have hy : p.2 ≠ 0 := hp.2.2.1.ne_zero 1
  apply hw p hp
  change ⟪p.1,p.2⟫ ^ 2 = b ^ 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2)
  rw [← he, sq_abs, cosine, div_pow, ← mul_pow, div_mul_cancel₀ _
    (pow_ne_zero 2 (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)))]

/-- Any fixed threshold on any of the three absolute cosines has
zero limiting mass. This includes 0 and 1. -/
theorem Chart.cosines (H : Chart π e L Λ F)
    (hp : MeasurePreserving (π ∘ r) m (μ : Measure X))
    (hm : ThreeNull.FrameMean m (primitive ∘ (Λ ∘ r)) c)
    (b : ℝ) : ∀ᵐ x ∂(μ : Measure X), (F x).2.1.1 ≠ b ∧
      (F x).2.1.2.1 ≠ b ∧ (F x).2.1.2.2 ≠ b := by
  apply H.transfer_ae hp hm (P := fun z => z.2.1.1 ≠ b ∧ z.2.1.2.1 ≠ b ∧ z.2.1.2.2 ≠ b)
  · exact ((isClosed_eq continuous_snd.fst.fst continuous_const).measurableSet.compl).inter
      (((isClosed_eq continuous_snd.fst.snd.fst continuous_const).measurableSet.compl).inter
        ((isClosed_eq continuous_snd.fst.snd.snd continuous_const).measurableSet.compl))
  filter_upwards [primitive_angles hm b] with ω hω
  obtain ⟨t,ht,hF⟩ := H.realizes (r ω)
  rw [Function.comp_apply,hF]
  exact ⟨hω _ (mem_primitive ht.pair), hω _ (top_pairs ht).1, hω _ (top_pairs ht).2⟩

end GrossCrossings.Directional.WindowFixed
