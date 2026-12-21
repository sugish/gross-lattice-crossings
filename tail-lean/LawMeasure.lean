import LawWeak

/-!
# A closed-side probability from empirical prime frequencies

The limiting measure may have an atom at the threshold. We identify its
closed probability by testing empirical CDFs just to the right.
-/

noncomputable section
namespace LowerLaw
open Filter Topology MeasureTheory Set ProbabilityTheory
open scoped Classical ENNReal

/-- Give each prime up to `X` equal weight and send it to `z p`.
For `X < 2` the convention is a point mass at zero. -/
def primeLaw (z : ℕ → ℝ) (X : ℕ) : ProbabilityMeasure ℝ :=
  if hX : 2 ≤ X then
    ⟨(Measure.uniformOfFinset X.primesLE).map z, by
      have hπ : Nat.primeCounting X ≠ 0 := by
        rw [Ne, Nat.primeCounting_eq_zero_iff]
        omega
      constructor
      rw [Measure.map_apply (measurable_of_countable z) MeasurableSet.univ,
        preimage_univ, Measure.uniformOfFinset_apply]
      simp only [mem_univ, Finset.filter_true, Nat.primesLE_card_eq_primeCounting]
      exact ENNReal.div_self (by exact_mod_cast hπ) (by finiteness)⟩
  else ⟨Measure.dirac 0, inferInstance⟩

theorem primeLaw_cdf (z : ℕ → ℝ) {X : ℕ} (hX : 2 ≤ X) (t : ℝ) :
    cdf (primeLaw z X : Measure ℝ) t = primeDensity (fun p => z p ≤ t) X := by
  rw [cdf_eq_real, primeLaw]
  erw [dite_eq_left hX]
  change ((Measure.uniformOfFinset X.primesLE).map z).real (Iic t) = _
  rw [measureReal_def, Measure.map_apply (measurable_of_countable z) measurableSet_Iic,
    Measure.uniformOfFinset_apply, Nat.primesLE_card_eq_primeCounting, ENNReal.toReal_div,
    Nat.primesLE_eq_filter_range, Finset.filter_filter]
  simp [primeDensity]

/-- Portmanteau supplies both bounds, with right continuity used only
for the limiting CDF. The approximating CDFs need not converge at `t`. -/
theorem cdf_of_right_limits {ν : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} {t L : ℝ} (hw : Tendsto ν atTop (𝓝 μ))
    (hr : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Tendsto (fun X => cdf (ν X : Measure ℝ) (t+ε)) atTop (𝓝 L)) :
    cdf (μ : Measure ℝ) t = L := by
  obtain ⟨ε,hε,hpos⟩ := (hr.and self_mem_nhdsWithin).exists
  have hL : 0 ≤ L := ge_of_tendsto' hε (fun X => cdf_nonneg _ _)
  have hlim : ∀ᶠ r in 𝓝[>] (0:ℝ),
      Tendsto (fun X => (ν X : Measure ℝ) (Iic (t+r))) atTop (𝓝 (ENNReal.ofReal L)) := by
    filter_upwards [hr] with r h
    simpa only [ofReal_cdf] using ENNReal.tendsto_ofReal h
  have h : (μ : Measure ℝ) (Iic t) = ENNReal.ofReal L := by
    apply le_antisymm
    · have hs : Iic t ⊆ Iio (t+ε) := Iic_subset_Iio.mpr
        (lt_add_of_pos_right _ (show (0:ℝ) < ε from hpos))
      have h' := ENNReal.tendsto_ofReal hε
      simp only [ofReal_cdf] at h'
      calc
        (μ : Measure ℝ) (Iic t) ≤ (μ : Measure ℝ) (Iio (t+ε)) := measure_mono hs
        _ ≤ liminf (fun X => (ν X : Measure ℝ) (Iio (t+ε))) atTop :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw isOpen_Iio
        _ ≤ liminf (fun X => (ν X : Measure ℝ) (Iic (t+ε))) atTop :=
          liminf_le_liminf (.of_forall fun _ => measure_mono Iio_subset_Iic_self)
        _ = _ := h'.liminf_eq
    · have ht : Tendsto (fun r : ℝ => t + r) (𝓝[>] 0) (𝓝[≥] t) := by
        apply tendsto_nhdsWithin_iff.mpr
        constructor
        · simpa only [add_zero] using
            ((tendsto_const_nhds (x := t)).add
              (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
        · filter_upwards [self_mem_nhdsWithin] with r hr'
          exact le_add_of_nonneg_right (show 0 < r from hr').le
      have hc := ENNReal.tendsto_ofReal
        (((cdf (μ : Measure ℝ)).right_continuous t).tendsto.comp ht)
      simp only [Function.comp_apply, ofReal_cdf] at hc
      apply ge_of_tendsto hc
      filter_upwards [hlim] with r h'
      exact h'.limsup_eq.symm.le.trans
        (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw isClosed_Iic)
  rw [cdf_eq_real, measureReal_def, h, ENNReal.toReal_ofReal hL]

/-- Identify the closed CDF of any weak limit of these empirical prime laws
from a separating event with a prime density. -/
theorem closed_probability {z : ℕ → ℝ} {A : ℕ → Prop} {t L : ℝ}
    {μ : ProbabilityMeasure ℝ} (hw : Tendsto (primeLaw z) atTop (𝓝 μ))
    (hA : Tendsto (primeDensity A) atTop (𝓝 L))
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → A p → z p ≤ t+ε)
    (hhi : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime → ¬A p → t+δ < z p) :
    (μ : Measure ℝ).real (Iic t) = L := by
  rw [← cdf_eq_real]
  apply cdf_of_right_limits hw
  filter_upwards [closed_limit hA hlo hhi] with ε he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  exact (primeLaw_cdf z hX (t+ε)).symm

end LowerLaw
end

#print axioms LowerLaw.primeLaw_cdf
#print axioms LowerLaw.cdf_of_right_limits
#print axioms LowerLaw.closed_probability
