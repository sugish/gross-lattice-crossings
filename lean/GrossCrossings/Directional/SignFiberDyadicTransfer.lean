import GrossCrossings.Directional.SignFiberMovingLaw
import GrossCrossings.Directional.SignFiberStationary

/-!
# Relative transfer for a rare tail of the signed disk count

We use indicators of the actual label count, optionally restricted by
normalized shortest length. Smooth-test errors are paid on an indicator
of size one. The lower cutoff costs only the Haar mass of the omitted
part of the event. Normalizing the retained arithmetic population costs
a *relative* error of order the missing population mass.

All analytic discrepancies below are inputs for smoothed functions, and
all displaced main terms concern the Haar model. Fixed-level convergence
gives an iterated limit. A simultaneous limit needs quantitative control
on the scale of the rare main term.
-/

namespace GrossCrossings.Directional.SignFiberDyadicTransfer

open MeasureTheory Set Filter Topology SignFiberExperiment SignFiberTransfer
open scoped Classical

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {μ ν : Measure Ω} {κ : Ω → Measure Ω}
    {E L U : Sample Ω m} {R C D : Set Ω} {S : Set ℝ}

/-- Set `S = univ` for the full tail, `S = Iic a` for a joint lower cut. -/
def hits (E : Sample Ω m) (n : ℕ) (S : Set ℝ) : Set Ω :=
  {x | n ≤ Y E x ∧ Z E x ∈ S}

theorem hits_measurable (E : Sample Ω m) (n : ℕ) (hS : MeasurableSet S) :
    MeasurableSet (hits E n S) :=
  (Y_measurable E measurableSet_Ici).inter (hz E hS)

def flag (E : Sample Ω m) (n : ℕ) (S : Set ℝ) : Ω → ℝ :=
  (hits E n S).indicator (fun _ => 1)

theorem flag_nonneg (E : Sample Ω m) (n : ℕ) (S : Set ℝ) (x : Ω) :
    0 ≤ flag E n S x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

theorem flag_bound (C : Set Ω) (E : Sample Ω m) (n : ℕ) (S : Set ℝ) (x : Ω) :
    |C.indicator (flag E n S) x| ≤ 1 := by
  simp only [flag, indicator_apply]
  split_ifs <;> simp

theorem flag_integrable [IsFiniteMeasure μ] (E : Sample Ω m) (n : ℕ)
    (hS : MeasurableSet S) : Integrable (flag E n S) μ :=
  (integrable_const _).indicator (hits_measurable E n hS)

theorem integral_flag (μ : Measure Ω) (E : Sample Ω m) (n : ℕ) (hS : MeasurableSet S) :
    (∫ x, flag E n S x ∂μ) = μ.real (hits E n S) := by
  rw [flag, integral_indicator (hits_measurable E n hS), setIntegral_const, smul_eq_mul, mul_one]

/-- Multiplicities of coincident signed sums are counted by labels. -/
theorem flag_mono {x y : Ω} (hS : IsLowerSet S)
    (hZ : Z U y ≤ Z E x)
    (hp : ∀ σ ∈ labels m, pass E σ x → pass U σ y) (n : ℕ) :
    flag E n S x ≤ flag U n S y := by
  have hcount : Y E x ≤ Y U y := by
    apply Finset.card_le_card
    intro σ hσ
    obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hσ
    exact Finset.mem_filter.mpr ⟨hs, hp σ hs ht⟩
  by_cases hx : x ∈ hits E n S
  · have hy : y ∈ hits U n S := ⟨le_trans hx.1 hcount, hS hZ hx.2⟩
    simp only [flag, indicator_of_mem hx, indicator_of_mem hy, le_refl]
  · rw [flag, indicator_of_notMem hx]
    exact flag_nonneg _ _ _ _

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [∀ x, IsProbabilityMeasure (κ x)]

variable {e : ℝ}

omit [IsProbabilityMeasure ν] in
/-- The contracted statistic, after cutting the Haar cusp and smoothing,
is dominated by the retained arithmetic statistic. -/
theorem lower (h : Support μ κ E L U R C D)
    (hS : MeasurableSet S) (hs : IsLowerSet S)
    (ht : Test μ ν κ (C.indicator (flag L n S)) e) :
    (∫ y in C, flag L n S y ∂ν) - e ≤ ∫ x in R, flag E n S x ∂μ := by
  have hb := (abs_le.mp ht.discrepancy).1
  rw [ht.invariant, integral_indicator h.measurableC] at hb
  rw [← integral_indicator h.measurableR]
  refine le_trans (by linarith only [hb] :
      _ ≤ ∫ x, smooth κ (C.indicator (flag L n S)) x ∂μ) ?_
  refine integral_mono_ae ht.integrable
    ((flag_integrable E n hS).indicator h.measurableR) ?_
  filter_upwards [h.shifts] with x hx
  apply le_trans _ (le_of_eq (show (∫ _ : Ω, R.indicator (flag E n S) x ∂κ x) =
    R.indicator (flag E n S) x by simp))
  refine integral_mono_ae ((flag_integrable L n hS).indicator h.measurableC)
    (integrable_const _) ?_
  filter_upwards [hx] with y hy
  by_cases hc : y ∈ C
  · obtain ⟨hr, hz', hp⟩ := hy.1 hc
    simp only [indicator_of_mem hc, indicator_of_mem hr]
    exact flag_mono hs hz' hp n
  · simp only [indicator_of_notMem hc]
    by_cases hr : x ∈ R
    · rw [indicator_of_mem hr]
      exact flag_nonneg _ _ _ _
    · rw [indicator_of_notMem hr]

/-- No arithmetic tail term occurs on the upper side. -/
theorem upper (h : Support μ κ E L U R C D)
    (hS : MeasurableSet S) (hs : IsLowerSet S)
    (ht : Test μ ν κ (D.indicator (flag U n S)) e) :
    (∫ x in R, flag E n S x ∂μ) ≤ (∫ y, flag U n S y ∂ν) + e := by
  have hb := (abs_le.mp ht.discrepancy).2
  rw [ht.invariant, integral_indicator h.measurableD] at hb
  have hn : (∫ y in D, flag U n S y ∂ν) ≤ ∫ y, flag U n S y ∂ν :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (flag_nonneg U n S)) (flag_integrable U n hS)
  rw [← integral_indicator h.measurableR]
  refine le_trans ?_ (by linarith only [hb, hn] :
      (∫ x, smooth κ (D.indicator (flag U n S)) x ∂μ) ≤ _)
  refine integral_mono_ae ((flag_integrable E n hS).indicator h.measurableR)
    ht.integrable ?_
  filter_upwards [h.shifts] with x hx
  apply le_trans (le_of_eq (show R.indicator (flag E n S) x =
    (∫ _ : Ω, R.indicator (flag E n S) x ∂κ x) by simp))
  refine integral_mono_ae (integrable_const _)
    ((flag_integrable U n hS).indicator h.measurableD) ?_
  filter_upwards [hx] with y hy
  by_cases hr : x ∈ R
  · obtain ⟨hd, hz', hp⟩ := hy.2 hr
    simp only [indicator_of_mem hr, indicator_of_mem hd]
    exact flag_mono hs hz' hp n
  · simp only [indicator_of_notMem hr]
    by_cases hd : y ∈ D
    · rw [indicator_of_mem hd]
      exact flag_nonneg _ _ _ _
    · rw [indicator_of_notMem hd]

variable {δ e₀ B b : ℝ}

/-- The portion of the lower hit event actually discarded. -/
def lost (ν : Measure Ω) (C : Set Ω) (L : Sample Ω m) (n : ℕ) (S : Set ℝ) : ℝ :=
  ν.real (hits L n S ∩ Cᶜ)

theorem lost_le : lost ν C L n S ≤ ν.real Cᶜ :=
  measureReal_mono inter_subset_right

theorem integral_lost (ν : Measure Ω) (C : Set Ω) (L : Sample Ω m) (n : ℕ)
    (hS : MeasurableSet S) :
    (∫ x in Cᶜ, flag L n S x ∂ν) = lost ν C L n S := by
  rw [integral_flag _ _ _ hS, lost, measureReal_def, measureReal_def,
    Measure.restrict_apply (hits_measurable L n hS)]

/-- No uniformity over levels is needed for this finite estimate.
The denominator error multiplies the normalized main term, not its inverse. -/
theorem relative (h : Support μ κ E L U R C D)
    (hS : MeasurableSet S) (hs : IsLowerSet S)
    (hl : Test μ ν κ (C.indicator (flag L n S)) e)
    (hu : Test μ ν κ (D.indicator (flag U n S)) e)
    (ht : Test μ ν κ (C.indicator (fun _ => (1 : ℝ))) e₀)
    (hm : ν.real Cᶜ + e₀ ≤ δ) (hδ : δ < 1) (hB : 0 < B) (b : ℝ) :
    |(retained μ R).real (hits E n S) / B - b| ≤
      (|ν.real (hits L n S) / B - b| + |ν.real (hits U n S) / B - b| +
        (lost ν C L n S + e) / B + δ * |b|) / (1 - δ) := by
  rw [← integral_flag _ _ _ hS, retained_integral, div_right_comm]
  refine SignFiberTransfer.normalize (mass_lower h ht hm) measureReal_le_one hδ ?_
  have hsplit := integral_add_compl h.measurableC (flag_integrable (μ := ν) L n hS)
  rw [integral_flag ν L n hS, integral_lost _ _ _ _ hS] at hsplit
  have hlo := lower h hS hs hl
  have hup := upper h hS hs hu
  rw [integral_flag ν U n hS] at hup
  have hpos : 0 ≤ lost ν C L n S := measureReal_nonneg
  have lo := div_le_div_of_nonneg_right hlo hB.le
  have up := div_le_div_of_nonneg_right hup hB.le
  have split := congrArg (fun x : ℝ => x / B) hsplit
  simp only [sub_div, add_div] at split lo up ⊢
  apply abs_le.mpr
  constructor
  · linarith only [lo, split, neg_le_abs (ν.real (hits L n S) / B - b),
      abs_nonneg (ν.real (hits U n S) / B - b)]
  · linarith only [up, div_nonneg hpos hB.le, le_abs_self (ν.real (hits U n S) / B - b),
      abs_nonneg (ν.real (hits L n S) / B - b)]

open SignFiberSmooth SignFiberStationary Real

variable {G : Type*} [MeasurableSpace G] {θ : Measure G} [IsProbabilityMeasure θ]

/-- Stationarity and a size-one bounded measurable test suffice. -/
theorem flag_test (A : Family ν θ) (hC : MeasurableSet C) (hS : MeasurableSet S)
    (hc : Close A μ (C.indicator (flag L n S)) e) :
    Test μ ν (kernel A) (C.indicator (flag L n S)) e :=
  test A ((measurable_const.indicator (hits_measurable L n hS)).indicator hC)
    (flag_bound C L n S) hc

/-- A single-level certificate on the real samples. The discrepancy
hypotheses involve the smoothed cutoff and two smoothed hit indicators. -/
structure Certificate (μ ν : Measure Ω) (A : Family ν θ) (E F : Sample Ω m)
    (R : Set Ω) (S : Set ℝ) (n : ℕ) (τ c d e e₀ δ : ℝ) : Prop where
  measurableR : MeasurableSet R
  keep : ∀ x, c ≤ exp τ * E.s x → x ∈ R
  cover : ∀ᵐ x ∂μ, x ∈ R → exp τ * d ≤ E.s x
  distortion : ∀ᵐ x ∂μ, ∀ᵐ y ∂kernel A x, ∃ f, Distortion E (atPoint F y) x τ f
  lowerClose : Close A μ ((cut F c).indicator (flag (scaled E F (-τ)) n S)) e
  upperClose : Close A μ ((cut F d).indicator (flag (scaled E F τ) n S)) e
  massClose : Close A μ ((cut F c).indicator (fun _ => (1 : ℝ))) e₀
  missing : ν.real (cut F c)ᶜ + e₀ ≤ δ
  small : δ < 1

variable {A : Family ν θ} {F : Sample Ω m} {τ c d : ℝ}

theorem Certificate.relative_bound
    (h : Certificate μ ν A E F R S n τ c d e e₀ δ)
    (hS : MeasurableSet S) (hs : IsLowerSet S) (hB : 0 < B) (b : ℝ) :
    |(retained μ R).real (hits E n S) / B - b| ≤
      (|ν.real (hits (scaled E F (-τ)) n S) / B - b| +
        |ν.real (hits (scaled E F τ) n S) / B - b| +
        (lost ν (cut F c) (scaled E F (-τ)) n S + e) / B +
        δ * |b|) / (1 - δ) := by
  let := kernel_probability A
  have hsup := support_of_distortion h.measurableR h.keep h.cover h.distortion
  exact relative hsup hS hs (flag_test A hsup.measurableC hS h.lowerClose)
    (flag_test A hsup.measurableD hS h.upperClose)
    (cutoff_test A hsup.measurableC h.massClose) h.missing h.small hB b

section Limits

/-- At a fixed torsion level, absolute convergence suffices before dividing
by the positive main term. This conclusion makes no diagonal assertion. -/
theorem iterated {P : ℕ → ℕ → ℝ} {B H : ℕ → ℝ} {b : ℝ}
    (hp : ∀ᶠ i in atTop, Tendsto (P i) atTop (𝓝 (H i)))
    (hH : Tendsto (fun i => H i / B i) atTop (𝓝 b)) :
    Tendsto (fun i => limUnder atTop (fun p => P i p / B i)) atTop (𝓝 b) := by
  refine hH.congr' ?_
  filter_upwards [hp] with i hi
  exact (hi.div_const (B i)).limUnder_eq.symm

/-- With squared radius parameter x and radius change exp(t), the main
multiplier becomes (x exp(2t))². For x=1 it stays in the admissible
x-window [1/2,2] for all sufficiently small t. -/
theorem moved_window {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    ∀ᶠ i in atTop, exp (2 * t i) ∈ Icc (1/2 : ℝ) 2 := by
  have hh : Tendsto (fun i => exp (2 * t i)) atTop (𝓝 1) := by
    simpa using (ht.const_mul 2).rexp
  exact hh.eventually (Icc_mem_nhds (by norm_num) (by norm_num))

theorem moved_limit {P B t : ℕ → ℝ} {b : ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (hP : Tendsto (fun i => P i / B i - exp (2 * t i) ^ 2 * b) atTop (𝓝 0)) :
    Tendsto (fun i => P i / B i) atTop (𝓝 b) := by
  have hh := (((ht.const_mul 2).rexp.pow 2).mul_const b)
  simpa only [mul_zero, exp_zero, one_pow, one_mul, zero_add, sub_add_cancel] using hP.add hh

theorem relative_limit {P L U B v δ : ℕ → ℝ} {b : ℝ}
    (hL : Tendsto (fun i => L i / B i) atTop (𝓝 b))
    (hU : Tendsto (fun i => U i / B i) atTop (𝓝 b))
    (hv : Tendsto (fun i => v i / B i) atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, |P i / B i - b| ≤
      (|L i / B i - b| + |U i / B i - b| + v i / B i + δ i * |b|) / (1 - δ i)) :
    Tendsto (fun i => P i / B i) atTop (𝓝 b) := by
  have hnum := ((((hL.sub_const b).abs).add (hU.sub_const b).abs).add hv).add (hδ.mul_const |b|)
  have hbound := hnum.div (hδ.const_sub 1) (by norm_num)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h ?_
  simpa [Pi.div_def] using hbound

end Limits

section Levels

variable {X G' : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (G' i)]
    {P H : ∀ i, Measure (X i)} {W : ∀ i, Measure (G' i)}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (H i)]
    [∀ i, IsProbabilityMeasure (W i)]
    {A' : ∀ i, Family (H i) (W i)} {k N : ℕ → ℕ}
    {J F' : ∀ i, Sample (X i) (k i)} {R' : ∀ i, Set (X i)} {S' : ℕ → Set ℝ}
    {t c' d' e' e₀' δ' B' : ℕ → ℝ}

/-- Haar probabilities at displaced radius exp(t) times the arithmetic radius. -/
def reference (H : ∀ i, Measure (X i)) (J F' : ∀ i, Sample (X i) (k i))
    (N : ℕ → ℕ) (S' : ℕ → Set ℝ) (i : ℕ) (v : ℝ) : ℝ :=
  (H i).real (hits (scaled (J i) (F' i) v) (N i) (S' i))

/-- Joint limit. For a total tail take S' = univ, b = 1 and
B' the dyadic prediction. For a shortest-length CDF, b may be zero.
The two Haar hypotheses arise at x = exp(±2t) in a uniform x² law. -/
theorem simultaneous
    (h : ∀ᶠ i in atTop, Certificate (P i) (H i) (A' i) (J i) (F' i) (R' i) (S' i)
      (N i) (t i) (c' i) (d' i) (e' i) (e₀' i) (δ' i))
    (hS : ∀ i, MeasurableSet (S' i)) (hs : ∀ i, IsLowerSet (S' i))
    (hB : ∀ᶠ i in atTop, 0 < B' i) (ht : Tendsto t atTop (𝓝 0))
    (hm : Tendsto δ' atTop (𝓝 0))
    (hl : Tendsto (fun i => reference H J F' N S' i (-t i) / B' i -
        exp (2 * -t i) ^ 2 * b) atTop (𝓝 0))
    (hu : Tendsto (fun i => reference H J F' N S' i (t i) / B' i -
        exp (2 * t i) ^ 2 * b) atTop (𝓝 0))
    (he : Tendsto (fun i =>
      (lost (H i) (cut (F' i) (c' i)) (scaled (J i) (F' i) (-t i)) (N i) (S' i) +
        e' i) / B' i) atTop (𝓝 0)) :
    Tendsto (fun i => (retained (P i) (R' i)).real (hits (J i) (N i) (S' i)) / B' i)
      atTop (𝓝 b) := by
  have ht' : Tendsto (fun i => -t i) atTop (𝓝 0) := by simpa using ht.neg
  refine relative_limit (moved_limit ht' hl) (moved_limit ht hu) he hm ?_
  filter_upwards [h, hB] with i hi hBi
  exact hi.relative_bound (hS i) (hs i) hBi b

/-- Converting a change in radius to a change in the area parameter,
with no square-root rewriting in the transfer argument. -/
theorem area_scaled (E F : Sample Ω m) (v M : ℝ)
    (h : π * M * E.u ^ 2 = 1) :
    π * M * (scaled E F v).u ^ 2 = exp (2 * v) := by
  change π * M * (exp v * E.u) ^ 2 = _
  rw [mul_pow, mul_left_comm, h, mul_one, two_mul, exp_add, sq]

/-- Uniformity of the Haar theorem over the compact interval suffices for
either sign of the displacement, without any rate for the displacement. -/
theorem apply_window {Q : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hw : ∀ᶠ i in atTop, ∀ x ∈ Icc (1/2 : ℝ) 2,
      |Q i (log x / 2) / B' i - x ^ 2 * b| ≤ ε i) :
    Tendsto (fun i => Q i (t i) / B' i - exp (2 * t i) ^ 2 * b) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hε
  filter_upwards [moved_window ht, hw] with i hi h
  simpa [log_exp] using h _ hi

/-- It is sufficient to control the entire discarded Haar mass on the
rare-event scale. A sharper estimate may instead use only `lost`. -/
theorem cost_of_cut
    (hB : ∀ᶠ i in atTop, 0 < B' i)
    (hc : Tendsto (fun i => (H i).real (cut (F' i) (c' i))ᶜ / B' i) atTop (𝓝 0))
    (he : Tendsto (fun i => e' i / B' i) atTop (𝓝 0)) :
    Tendsto (fun i =>
      (lost (H i) (cut (F' i) (c' i)) (scaled (J i) (F' i) (-t i)) (N i) (S' i) +
        e' i) / B' i) atTop (𝓝 0) := by
  have hl : Tendsto (fun i =>
      lost (H i) (cut (F' i) (c' i)) (scaled (J i) (F' i) (-t i)) (N i) (S' i) /
        B' i) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hc
    · filter_upwards [hB] with i hi
      exact div_nonneg measureReal_nonneg hi.le
    · filter_upwards [hB] with i hi
      exact div_le_div_of_nonneg_right lost_le hi.le
  simpa only [add_div, zero_add] using hl.add he

/-- Direct interface for the uniform x² Haar law. Neither absolute weak
convergence alone nor a fixed cutoff depending only on label count is
a substitute for the two small relative costs. -/
theorem simultaneous_uniform {ε : ℕ → ℝ}
    (h : ∀ᶠ i in atTop, Certificate (P i) (H i) (A' i) (J i) (F' i) (R' i) (S' i)
      (N i) (t i) (c' i) (d' i) (e' i) (e₀' i) (δ' i))
    (hS : ∀ i, MeasurableSet (S' i)) (hs : ∀ i, IsLowerSet (S' i))
    (hB : ∀ᶠ i in atTop, 0 < B' i) (ht : Tendsto t atTop (𝓝 0))
    (hm : Tendsto δ' atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hw : ∀ᶠ i in atTop, ∀ x ∈ Icc (1/2 : ℝ) 2,
      |reference H J F' N S' i (log x / 2) / B' i - x ^ 2 * b| ≤ ε i)
    (hc : Tendsto (fun i => (H i).real (cut (F' i) (c' i))ᶜ / B' i) atTop (𝓝 0))
    (he : Tendsto (fun i => e' i / B' i) atTop (𝓝 0)) :
    Tendsto (fun i => (retained (P i) (R' i)).real (hits (J i) (N i) (S' i)) / B' i)
      atTop (𝓝 b) := by
  have ht' : Tendsto (fun i => -t i) atTop (𝓝 0) := by simpa using ht.neg
  exact simultaneous h hS hs hB ht hm (apply_window hε ht' hw)
    (apply_window hε ht hw) (cost_of_cut hB hc he)

end Levels

end
end GrossCrossings.Directional.SignFiberDyadicTransfer
