import GrossCrossings.Directional.WindowAngleLimit
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The normalized angular law as a probability measure

The input to this result is the explicit fixed-domain density. The passage
from Haar measure on lattices to this chart is separate.
-/

namespace GrossCrossings.Directional.WindowAngle

open MeasureTheory Set Filter Topology

noncomputable section

variable {n : ℕ} {h : ℝ}

def partition (n : ℕ) (h : ℝ) := ∫ u in domain n, weight h u.2

private theorem weights_ae (n : ℕ) (hh : 0 ≤ h) :
    ∀ᵐ u ∂volume.restrict (domain n),
      1 ≤ weight h u.2 ∧ weight h u.2 ≤ Real.exp (n * h) := by
  filter_upwards [ae_restrict_mem (μ := volume) (domain_closed n).measurableSet] with u hu
  exact weight_bounds hh (le_trans (le_add_of_nonneg_left
    (Finset.sum_nonneg (fun i _ => hu.1 i))) hu.2)

private theorem partition_spec (n : ℕ) (hh : 0 ≤ h) :
    Integrable (fun u => weight h u.2) (volume.restrict (domain n)) ∧
      0 < partition n h := by
  have : IsFiniteMeasure (volume.restrict (domain n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (domain_compact n).measure_lt_top⟩
  have hi : Integrable (fun u => weight h u.2) (volume.restrict (domain n)) := by
    refine (integrable_const (Real.exp (n * h))).mono' (weight_measurable h).aestronglyMeasurable ?_
    filter_upwards [weights_ae n hh] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hu.1)]
    exact hu.2
  refine ⟨hi, ?_⟩
  have hl := integral_mono_ae (integrable_const (1 : ℝ)) hi
    ((weights_ae n hh).mono (fun _ hx => hx.1))
  refine lt_of_lt_of_le ?_ hl
  simpa [Measure.real] using ENNReal.toReal_pos (domain_pos n).ne'
    (domain_compact n).measure_lt_top.ne

def weightedDomain (n : ℕ) (h : ℝ) : Measure (Input n) :=
  (volume.restrict (domain n)).withDensity
    (fun u => ENNReal.ofReal (weight h u.2 / partition n h))

theorem weightedDomain_prob (n : ℕ) (hh : 0 ≤ h) :
    IsProbabilityMeasure (weightedDomain n h) := by
  obtain ⟨hi, hp⟩ := partition_spec n hh
  have hn : 0 ≤ᵐ[volume.restrict (domain n)] (fun u => weight h u.2 / partition n h) :=
    (weights_ae n hh).mono fun _ hu => div_nonneg (zero_le_one.trans hu.1) hp.le
  constructor
  rw [weightedDomain, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) hn, integral_div]
  exact (congrArg ENNReal.ofReal (div_self hp.ne')).trans ENNReal.ofReal_one

/-- The chart probability law, extended constantly to negative parameters. -/
def law (n : ℕ) (h : ℝ) : ProbabilityMeasure (Output n) :=
  let ν : ProbabilityMeasure (Input n) :=
    ⟨weightedDomain n (max h 0), weightedDomain_prob n (le_max_right h 0)⟩
  ν.map (observation_measurable (max h 0)).aemeasurable

theorem law_integral (hh : 0 ≤ h) (f : Output n → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂(law n h : Measure (Output n))) =
      (∫ u in domain n, weight h u.2 * f (observation h u)) / partition n h := by
  change (∫ x, f x ∂(weightedDomain n (max h 0)).map (observation (max h 0))) = _
  rw [max_eq_left hh, integral_map (observation_measurable h).aemeasurable
    hf.measurable.aestronglyMeasurable, weightedDomain,
    integral_withDensity_eq_integral_toReal_smul
      ((weight_measurable h).div_const (partition n h)).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)), ← integral_div]
  apply integral_congr_ae
  filter_upwards [weights_ae n hh] with u hu
  rw [ENNReal.toReal_ofReal (div_nonneg (zero_le_one.trans hu.1)
    (partition_spec n hh).2.le), smul_eq_mul]
  ring

theorem law_zero_integral (f : Output n → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂(law n 0 : Measure (Output n))) =
      (∫ u in domain n, f ((u.1, 1 - energy u), u.2)) / volume.real (domain n) := by
  rw [law_integral le_rfl f hf]
  simp [partition, weight, factor, psi, observation_zero]

/-- Weak convergence in the topology of probability measures. -/
theorem weak_chart (n : ℕ) :
    Tendsto (law n) (𝓝[>] 0) (𝓝 (law n 0)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [law_zero_integral f f.continuous]
  refine (joint n f f.continuous (K := ‖f‖) (fun x => ?_)).congr' ?_
  · simpa using f.norm_coe_le_norm x
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (law_integral (le_of_lt hh) f f.continuous).symm

end

end GrossCrossings.Directional.WindowAngle
