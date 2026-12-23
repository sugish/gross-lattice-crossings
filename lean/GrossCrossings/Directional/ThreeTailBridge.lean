import GrossCrossings.Directional.ThreeCuspTail
import GrossCrossings.Directional.ThreeHeightMoment

/-!
# From the plane mean to cutoff moments and atom-free length marginals

The moment estimate takes the geometric input of `tail_from_planes`, without
a separate assumption on the tail. The boundary calculation uses only plane
domination and ordered positive lengths. In particular, it uses neither
uniqueness on the cusp nor a bound for the third minimum.
-/

namespace GrossCrossings.Directional.ThreeTailBridge

open Real MeasureTheory Set ThreeCuspProduct ThreeCuspTail
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s t w h : Ω → ℝ} {Z A H : ℝ} {ν : Measure Point}
  {ι : Type*} [Countable ι] {P : ι → Ω → Point}

/-- Lemma 4.1 with the constant obtained from the rectangular plane mean.
Only the upper half of the product-cusp estimate is used here. -/
theorem moment_from_planes [IsProbabilityMeasure μ] (hZ : 0 < Z)
    (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω ∧ t ω ≤ w ω)
    (hprod : ∀ᵐ ω ∂μ, s ω * t ω * w ω ≤ 6/π)
    (hP : ∀ i, Measurable (P i))
    (hrep : ∀ᵐ ω ∂μ, ∃ i, P i ω = coords s t ω)
    (hmin : ∀ᵐ ω ∂μ, ∀ i, productSq (s ω) (t ω) ≤ (P i ω).2)
    (huni : ∀ᵐ ω ∂μ, {i | (P i ω).2 < 1}.Subsingleton)
    (hmean : ∀ v y : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ y →
      (∫⁻ ω, hits P (rect (v^2) (y^2)) ω ∂μ) = ENNReal.ofReal (ThreeUniformBox.mass v y Z))
    (hh : Measurable h) (hA : 0 ≤ A) (hp : ∀ ω, 0 ≤ h ω)
    (hb : ∀ ω, h ω ≤ A * cuspHeight (s ω) (t ω))
    {d : ℕ} (hd : 1 ≤ d) (hH : 2 ≤ H) :
    √(∫ ω in {ω | cuspHeight (s ω) (t ω) ≤ 2 * H}, h ω ^ (2 * d) ∂μ) ≤
      (4 * A * √(1 + (2 + log minkowskiCap) / Z) / log 2 * (2 * A) ^ (d - 1)) *
        H ^ (d - 1) * log (2 * H) := by
  have hD : Measurable (fun ω => cuspHeight (s ω) (t ω)) :=
    ((hs.pow_const 2).mul ht).inv
  have hC : 0 ≤ (2 + log minkowskiCap) / Z :=
    div_nonneg (add_nonneg (by norm_num) (log_nonneg one_le_cap)) hZ.le
  apply ThreeHeightMoment.moment_le hD hh hA hp hb hC _ hd hH
  apply ThreeHeightMoment.tail_of_product one_le_cap hZ
  intro T hT
  exact (tail_from_planes hZ hs ht hord hprod hP hrep hmin huni hmean hT).2

/-- Cover the support by countably many bounded strips. Matrix-coordinate
boundaries can thus be checked against ordinary Lebesgue measure. -/
theorem coords_ac (hν : PlaneBoxes ν Z) (hZ : 0 < Z)
    (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω)
    (hdom : μ.map (coords s t) ≤ ν) :
    μ.map (coords s t) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB h0
  have hz (n : ℕ) : (μ.map (coords s t)) (B ∩ rect 1 n) = 0 := by
    have he := congrArg (fun m : Measure Point => m B) (hν.restrict_eq hZ n)
    rw [Measure.smul_apply, Measure.restrict_apply hB, Measure.restrict_apply hB,
      measure_mono_null inter_subset_left h0, smul_zero] at he
    exact eq_bot_iff.mpr ((hdom _).trans_eq he)
  have hnull : μ (⋃ n : ℕ, (coords s t) ⁻¹' (B ∩ rect 1 n)) = 0 := by
    apply measure_iUnion_null
    intro n
    rw [← Measure.map_apply (coords_measurable hs ht) (hB.inter (rect_measurable 1 n))]
    exact hz n
  rw [Measure.map_apply (coords_measurable hs ht) hB]
  refine eq_bot_iff.mpr ((measure_mono_ae ?_).trans_eq hnull)
  filter_upwards [hord] with ω ho hm
  have hs' := ho.1
  have ht' := hs'.trans_le ho.2
  obtain ⟨n, hn⟩ := exists_nat_gt (productSq (s ω) (t ω))
  have hy : 0 < productSq (s ω) (t ω) := by unfold productSq; positivity
  exact mem_iUnion.mpr ⟨n, hm, ⟨pow_pos (div_pos hs' ht') 2,
    pow_le_one₀ (div_pos hs' ht').le ((div_le_one ht').mpr ho.2)⟩, ⟨hy, hn.le⟩⟩

private theorem graph_zero {f : ℝ → ℝ} (hf : Measurable f) :
    volume {p : Point | p.2 = f p.1} = 0 := by
  have hB : MeasurableSet {p : Point | p.2 = f p.1} :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  rw [Measure.volume_eq_prod, Measure.prod_apply hB]
  apply le_antisymm _ bot_le
  calc
    _ ≤ ∫⁻ x : ℝ, volume ({f x} : Set ℝ) := by
      refine lintegral_mono fun x => measure_mono ?_
      intro y hxy
      exact hxy
    _ = 0 := by simp

/-- For positive ordered lengths, fixing the first length at `a` gives
the graph `Y = a⁶ / X²`, while fixing the second at `b` gives `Y = b⁶ X`. -/
theorem length_levels_zero (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω)
    (hac : μ.map (coords s t) ≪ volume) (a b : ℝ) :
    μ {ω | s ω = a} = 0 ∧ μ {ω | t ω = b} = 0 := by
  have hgraph (f : ℝ → ℝ) (hf : Measurable f) :
      μ {ω | productSq (s ω) (t ω) = f (ratioSq (s ω) (t ω))} = 0 := by
    have hz := hac (graph_zero hf)
    have hB : MeasurableSet {p : Point | p.2 = f p.1} :=
      measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
    rw [Measure.map_apply (coords_measurable hs ht) hB] at hz
    exact hz
  constructor
  · refine eq_bot_iff.mpr ((measure_mono_ae ?_).trans_eq
      (hgraph (fun x => a ^ 6 / x ^ 2) (by fun_prop)))
    filter_upwards [hord] with ω ho hm
    have hs' := ho.1
    have ht' := hs'.trans_le ho.2
    change s ω = a at hm
    change (s ω * (t ω)^2)^2 = a^6 / ((s ω / t ω)^2)^2
    rw [← hm]
    field_simp
  · refine eq_bot_iff.mpr ((measure_mono_ae ?_).trans_eq
      (hgraph (fun x => b ^ 6 * x) (by fun_prop)))
    filter_upwards [hord] with ω ho hm
    have ht' := ho.1.trans_le ho.2
    change t ω = b at hm
    change (s ω * (t ω)^2)^2 = b^6 * (s ω / t ω)^2
    rw [← hm]
    field_simp

/-- Each prescribed pair of length thresholds is avoided almost surely,
using just the rectangular average and realization by a counted plane. -/
theorem ae_avoid_from_planes (hZ : 0 < Z) (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω)
    (hP : ∀ i, Measurable (P i))
    (hrep : ∀ᵐ ω ∂μ, ∃ i, P i ω = coords s t ω)
    (hmean : ∀ v y : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ y →
      (∫⁻ ω, hits P (rect (v^2) (y^2)) ω ∂μ) = ENNReal.ofReal (ThreeUniformBox.mass v y Z))
    (a b : ℝ) : ∀ᵐ ω ∂μ, s ω ≠ a ∧ t ω ≠ b := by
  have hν : PlaneBoxes (intensity μ P) Z := by
    intro v y hv hv' hy
    rw [intensity_apply hP (rect_measurable _ _), hmean v y hv hv' hy]
  have hac := coords_ac hν hZ hs ht hord (realized_le_intensity hP hs ht hrep)
  obtain ⟨ha, hb⟩ := length_levels_zero hs ht hord hac a b
  exact (ae_iff.mpr (by simpa using ha) : ∀ᵐ ω ∂μ, s ω ≠ a).and
    (ae_iff.mpr (by simpa using hb))

end

end GrossCrossings.Directional.ThreeTailBridge
