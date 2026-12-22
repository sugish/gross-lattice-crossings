import GrossCrossings.Directional.SignFiberClipped
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Passing from vertical arc discrepancy to the section integral

Equation (4) in §4 of `poisson-fiber-law.md` uses the centered real representative
of the vertical coordinate. Only closed central arcs of radii up to h = us
are tested. The horizontal error is paid only on that passing event.
-/

namespace GrossCrossings.Directional.SignFiberArc

open MeasureTheory Real Set SignFiberClipped
open scoped Interval

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {h z ε η : ℝ} {r : ℕ}

/-- The r-th power of the visible horizontal fraction, extended by zero
outside [-1,1] when the exponent is positive. -/
def profile (z : ℝ) (r : ℕ) (y : ℝ) : ℝ :=
  min 1 (width y / z) ^ r

theorem profile_continuous (z : ℝ) (r : ℕ) : Continuous (profile z r) := by
  unfold profile width
  fun_prop

theorem profile_mem (hz : 0 < z) (r : ℕ) (y : ℝ) : profile z r y ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ min 1 (width y / z) :=
    le_min zero_le_one (by unfold width; positivity)
  exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 (min_le_left _ _)⟩

theorem profile_antitone (hz : 0 < z) (r : ℕ) {a b : ℝ} (hab : |a| ≤ |b|) :
    profile z r b ≤ profile z r a := by
  have hsq : a ^ 2 ≤ b ^ 2 := sq_le_sq.mpr hab
  have hw : width b ≤ width a :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left hsq 1)) (by norm_num)
  apply pow_le_pow_left₀ (le_min zero_le_one (by unfold width; positivity))
  exact min_le_min le_rfl (div_le_div_of_nonneg_right hw hz.le)

theorem profile_off (hh : 0 < h) (hr : 0 < r) {v : ℝ} (hv : h < |v|) :
    profile z r (v / h) = 0 := by
  have hv' : 1 ≤ |v / h| := by rw [abs_div, abs_of_pos hh]; exact (one_le_div hh).mpr hv.le
  have hs : (1 : ℝ) ^ 2 ≤ (v / h) ^ 2 := sq_le_sq.mpr (by rwa [abs_one])
  have hsq : 1 - (v / h) ^ 2 ≤ 0 := sub_nonpos.mpr (by simpa using hs)
  simp [profile, width, Real.sqrt_eq_zero_of_nonpos hsq, zero_pow hr.ne']

/-- Superlevel sets of the actual section profile are closed centered arcs
in the chosen coordinate, including the possible radius-zero arc. -/
theorem superlevel (hh : 0 < h) (hz : 0 < z) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    {v : ℝ | t ≤ profile z r (v / h)} = ∅ ∨
    ∃ a ∈ Icc 0 h, {v : ℝ | t ≤ profile z r (v / h)} = Icc (-a) a := by
  let S := {v : ℝ | t ≤ profile z r (v / h)}
  have hdown {v u : ℝ} (hu : |u| ≤ |v|) (hv : v ∈ S) : u ∈ S := by
    exact le_trans hv (profile_antitone hz r (by
      rw [abs_div, abs_div]
      exact div_le_div_of_nonneg_right hu (abs_nonneg _)))
  have hsub : S ⊆ Icc (-h) h := by
    intro v hv
    apply abs_le.mp
    by_contra! hlt
    exact ht.not_ge (le_trans hv (profile_off hh hr hlt).le)
  have hclosed : IsClosed S :=
    isClosed_le continuous_const ((profile_continuous z r).comp (continuous_id.div_const h))
  rcases S.eq_empty_or_nonempty with hempty | hne
  · exact Or.inl hempty
  obtain ⟨a, ha⟩ := (isCompact_Icc.of_isClosed_subset hclosed hsub).exists_isGreatest hne
  have ha0 : 0 ≤ a := ha.2 (hdown (by rw [abs_zero]; exact abs_nonneg _) ha.1)
  refine Or.inr ⟨a, ⟨ha0, (hsub ha.1).2⟩, ?_⟩
  ext v
  constructor
  · intro hv
    exact abs_le.mp (ha.2 (hdown (by rw [abs_abs]) hv))
  · intro hv
    exact hdown (by rw [abs_of_nonneg ha0]; exact abs_le.mpr hv) ha.1

private theorem tail_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) :
    IntegrableOn (fun t : ℝ ↦ μ.real {ω | t ≤ f ω}) (Ioc (0 : ℝ) 1) := by
  have hm : Antitone (fun t : ℝ ↦ μ.real {ω | t ≤ f ω}) :=
    fun _ _ h ↦ measureReal_mono (fun _ h' ↦ le_trans h h')
  refine (integrable_const (μ.real univ)).mono' hm.measurable.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)

/-- Layer cake for two unrelated finite measures. No continuity of their
distribution functions or absence of atoms is assumed. -/
theorem layer_compare {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsFiniteMeasure ν] {f : Ω → ℝ} {g : Ω' → ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hf' : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg' : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1,
       |μ.real {x | t ≤ f x} - ν.real {x | t ≤ g x}| ≤ ε) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂ν| ≤ ε := by
  rw [hf.integral_eq_integral_Ioc_meas_le
        (Filter.Eventually.of_forall (fun x ↦ (hf' x).1))
        (Filter.Eventually.of_forall (fun x ↦ (hf' x).2)),
      hg.integral_eq_integral_Ioc_meas_le
        (Filter.Eventually.of_forall (fun x ↦ (hg' x).1))
        (Filter.Eventually.of_forall (fun x ↦ (hg' x).2)),
      ← integral_sub (tail_integrable μ f) (tail_integrable ν g), ← Real.norm_eq_abs]
  have hfin : volume (Ioc (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  apply le_trans (norm_setIntegral_le_of_norm_le_const (C := ε) hfin ?_)
  · norm_num [Real.volume_real_Ioc]
  · intro t ht
    rw [Real.norm_eq_abs]
    exact hd t ht

/-- The discrepancy input uses the centered representative of the arc. -/
def ArcBound (μ : Measure Ω) (v : Ω → ℝ) (h ε : ℝ) : Prop :=
  ∀ a ∈ Icc 0 h, |μ.real {x | |v x| ≤ a} - 2 * a| ≤ ε

theorem profile_integrable {v : Ω → ℝ} (hv : Measurable v) (hz : 0 < z) (h : ℝ) (r : ℕ) :
    Integrable (fun x ↦ profile z r (v x / h)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((profile_continuous z r).measurable.comp (hv.div_const h)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    have hm := profile_mem hz r (v x / h)
    rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact hm.2

theorem vertical_compare {v : Ω → ℝ} (hv : Measurable v) (hh : 0 < h)
    (hz : 0 < z) (hr : 0 < r) (hd : ArcBound μ v h ε) :
    |(∫ x, profile z r (v x / h) ∂μ) - h * ∫ y in (-1 : ℝ)..1, profile z r y| ≤ ε := by
  have href : (∫ a in Icc (-h) h, profile z r (a / h)) =
      h * ∫ y in (-1 : ℝ)..1, profile z r y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -h ≤ h),
      intervalIntegral.integral_comp_div (profile z r) hh.ne', neg_div, div_self hh.ne',
      smul_eq_mul]
  rw [← href]
  have hg : IntegrableOn (fun a ↦ profile z r (a / h)) (Icc (-h) h) :=
    ((profile_continuous z r).comp (continuous_id.div_const h)).continuousOn.integrableOn_Icc
  apply layer_compare (profile_integrable hv hz h r) hg
    (fun _ ↦ profile_mem hz r _) (fun _ ↦ profile_mem hz r _)
  intro t ht
  change |μ.real (v ⁻¹' {a | t ≤ profile z r (a / h)}) -
    (volume.restrict (Icc (-h) h)).real {a | t ≤ profile z r (a / h)}| ≤ ε
  rcases superlevel hh hz hr ht.1 with hempty | ⟨a, ha, he⟩
  · have hε := (abs_nonneg _).trans (hd h ⟨hh.le, le_rfl⟩)
    simpa [hempty] using hε
  · have hb : Icc (-a) a ⊆ Icc (-h) h := Icc_subset_Icc (neg_le_neg ha.2) ha.2
    have hp : v ⁻¹' Icc (-a) a = {x | |v x| ≤ a} := by
      ext x
      exact abs_le.symm
    rw [he, hp, measureReal_restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hb,
      Real.volume_real_Icc, max_eq_left (by linarith [ha.1] : 0 ≤ a - -a),
      show a - -a = 2 * a by ring]
    exact hd a ha

/-- The pointwise horizontal error only enters on the vertical pass set. -/
theorem horizontal_cost {v F : Ω → ℝ} (hv : Measurable v) (hF : Integrable F μ)
    (hh : 0 < h) (hz : 0 < z) (hr : 0 < r)
    (hin : ∀ x, |v x| ≤ h → |F x - profile z r (v x / h)| ≤ η)
    (hout : ∀ x, h < |v x| → F x = 0) :
    |(∫ x, F x ∂μ) - ∫ x, profile z r (v x / h) ∂μ| ≤ η * μ.real {x | |v x| ≤ h} := by
  let A := {x | |v x| ≤ h}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp hv) measurable_const
  have hi : A.indicator (fun x ↦ F x - profile z r (v x / h)) =
      (fun x ↦ F x - profile z r (v x / h)) := by
    ext x
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx _
    · have hlt : h < |v x| := not_le.mp hx
      rw [indicator_of_notMem hx, hout x hlt, profile_off hh hr hlt, sub_zero]
  rw [← integral_sub hF (profile_integrable hv hz h r), ← hi, integral_indicator hA,
    ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top μ A)
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hin x hx)

/-- The estimate in §4, with h = us and explicit error terms. -/
theorem fiber_compare {v F : Ω → ℝ} (hv : Measurable v) (hF : Integrable F μ)
    (hh : 0 < h) (hz : 0 < z) (hr : 0 < r) (hη : 0 ≤ η) (hd : ArcBound μ v h ε)
    (hin : ∀ x, |v x| ≤ h → |F x - profile z r (v x / h)| ≤ η)
    (hout : ∀ x, h < |v x| → F x = 0) :
    |(∫ x, F x ∂μ) - h * ∫ y in (-1 : ℝ)..1, profile z r y| ≤ η * (2 * h + ε) + ε := by
  have hp := (le_abs_self _).trans (hd h ⟨hh.le, le_rfl⟩)
  have hm : μ.real {x | |v x| ≤ h} ≤ 2 * h + ε := by linarith
  have hc := (horizontal_cost hv hF hh hz hr hin hout).trans (mul_le_mul_of_nonneg_left hm hη)
  exact (abs_sub_le _ _ _).trans (add_le_add hc (vertical_compare hv hh hz hr hd))

end

end GrossCrossings.Directional.SignFiberArc
