import GrossCrossings.Directional.SignFiberTransfer
import GrossCrossings.Directional.SignFiberSmooth
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stationary smoothing for the signed factorial experiment

A single jointly measurable family of translations preserving the reference
measure suffices for every Haar identity used in the transfer. The smoothing
law need not be uniform. The smooth-test discrepancy remains a separate
arithmetic input.
-/

namespace GrossCrossings.Directional.SignFiberStationary

open MeasureTheory Set SignFiberExperiment SignFiberGridMoment SignFiberTransfer
open scoped Classical

noncomputable section

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {μ ν : Measure Ω} {θ : Measure G} {m r : ℕ} {C D R : Set Ω}
    {E L U : Sample Ω m} {S : Set ℝ} {b d e : ℝ}

/-- Random translation of the common marked-frame space. -/
structure Family (ν : Measure Ω) (θ : Measure G) where
  shift : G → Ω → Ω
  joint : Measurable (Function.uncurry shift)
  preserves : ∀ᵐ g ∂θ, MeasurePreserving (shift g) ν ν

variable (A : Family ν θ)

def kernel (x : Ω) : Measure Ω := θ.map (fun g => A.shift g x)

theorem measurable_shift (x : Ω) : Measurable (fun g => A.shift g x) :=
  A.joint.comp measurable_prodMk_right

theorem smooth_eq {f : Ω → ℝ} (hf : Measurable f) :
    smooth (kernel A) f = (fun x => ∫ g, f (A.shift g x) ∂θ) := by
  funext x
  exact integral_map (measurable_shift A x).aemeasurable hf.aestronglyMeasurable

variable [IsProbabilityMeasure θ]

theorem kernel_probability : ∀ x, IsProbabilityMeasure (kernel A x) :=
  fun x => Measure.isProbabilityMeasure_map (measurable_shift A x).aemeasurable

private theorem product_integrable [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    Integrable (Function.uncurry (fun g x => f (A.shift g x))) (θ.prod μ) := by
  refine Integrable.of_bound (hf.comp A.joint).aestronglyMeasurable M ?_
  exact ae_of_all _ (fun p => by rw [Real.norm_eq_abs]; exact hb _)

theorem smooth_integrable [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    Integrable (smooth (kernel A) f) μ := by
  rw [smooth_eq A hf]
  exact (product_integrable (μ := μ) A hf hb).integral_prod_right

/-- Fubini and invariance for individual group elements imply stationarity
for all bounded measurable functions, including the discontinuous cuts. -/
theorem invariant [IsFiniteMeasure ν] {f : Ω → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) :
    (∫ x, smooth (kernel A) f x ∂ν) = ∫ x, f x ∂ν := by
  rw [smooth_eq A hf, ← integral_integral_swap (product_integrable (μ := ν) A hf hb)]
  calc
    _ = ∫ _ : G, (∫ x, f x ∂ν) ∂θ := by
      refine integral_congr_ae ?_
      filter_upwards [A.preserves] with g hg
      have hmap := integral_map (μ := ν) hg.measurable.aemeasurable hf.aestronglyMeasurable
      rw [hg.map_eq] at hmap
      exact hmap.symm
    _ = _ := by simp

/-- This is the only comparison between the arithmetic and reference
measures. It uses the same smoothed test on both. -/
def Close (μ : Measure Ω) (f : Ω → ℝ) (e : ℝ) : Prop :=
  |(∫ x, smooth (kernel A) f x ∂μ) - ∫ x, smooth (kernel A) f x ∂ν| ≤ e

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem test {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M)
    (hc : Close A μ f e) : Test μ ν (kernel A) f e :=
  ⟨smooth_integrable A hf hb, smooth_integrable A hf hb, invariant A hf hb, hc⟩

theorem cutoff_test (hC : MeasurableSet C)
    (hc : Close A μ (C.indicator (fun _ => (1 : ℝ))) e) :
    Test μ ν (kernel A) (C.indicator (fun _ => (1 : ℝ))) e := by
  refine test A (measurable_const.indicator hC) (M := 1) ?_ hc
  intro x
  by_cases hx : x ∈ C <;> simp [hx]

theorem value_test (hC : MeasurableSet C) (hS : MeasurableSet S)
    (hc : Close A μ (C.indicator (value E r S)) e) :
    Test μ ν (kernel A) (C.indicator (value E r S)) e := by
  have hv : Measurable (value E r S) :=
    (weight_measurable (Y_measurable E) r).indicator (hz E hS)
  refine test A (hv.indicator hC) (M := ((2 : ℝ) ^ m) ^ r) ?_ hc
  intro x
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx, abs_of_nonneg (value_nonneg _ _ _ _)]
    refine le_trans (value_le_weight _ _ _ _) ?_
    unfold weight
    exact_mod_cast ((Y E x).descFactorial_le_pow r).trans (Nat.pow_le_pow_left (Y_le E x) r)
  · rw [indicator_of_notMem hx, abs_zero]
    positivity

theorem bracket (hC : MeasurableSet C) (hD : MeasurableSet D) (hS : MeasurableSet S)
    (hl : Close A μ (C.indicator (value L r S)) e)
    (hu : Close A μ (D.indicator (value U r S)) e)
    (hlo : b - d ≤ ∫ y, value L r S y ∂ν)
    (hup : (∫ y, value U r S y ∂ν) ≤ b + d) :
    Bracket μ ν (kernel A) L U C D r S b d e :=
  ⟨value_test A hC hS hl, value_test A hD hS hu, hlo, hup⟩

open Real SignFiberSmooth

/-- Freeze the second marked sample at the translated point. This lets
the pointwise distortion theorem compare two possibly different frames. -/
def atPoint (F : Sample Ω m) (y : Ω) : Sample Ω m where
  s := fun _ => F.s y
  β := fun _ => F.β y
  t₁ := fun _ => F.t₁ y
  t₂ := fun _ => F.t₂ y
  a := fun i _ => F.a i y
  b := fun i _ => F.b i y
  u := F.u
  hu := F.hu
  hs := fun _ => F.hs y
  hβ := fun _ => F.hβ y
  hdom := fun _ => F.hdom y
  ms := measurable_const
  mβ := measurable_const
  mt₁ := measurable_const
  mt₂ := measurable_const
  ma := fun _ => measurable_const
  mb := fun _ => measurable_const

/-- Cutting at shortest length c is cutting at height c⁻² for c positive. -/
def cut (F : Sample Ω m) (c : ℝ) : Set Ω := {y | c ≤ F.s y}

variable {τ c : ℝ} {F : Sample Ω m} {κ : Ω → Measure Ω}

omit [IsProbabilityMeasure μ] in
/-- A metric distortion controls both the disk and the shortest-length
cutoff. The lower cutoff must imply retention after distortion. The upper
cutoff only needs to cover the retained samples after distortion. -/
theorem support_of_distortion
    (hR : MeasurableSet R) (hkeep : ∀ x, c ≤ exp τ * E.s x → x ∈ R)
    (hcover : ∀ᵐ x ∂μ, x ∈ R → exp τ * b ≤ E.s x)
    (hd : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, ∃ f, Distortion E (atPoint F y) x τ f) :
    Support μ κ E (scaled E F (-τ)) (scaled E F τ) R (cut F c) (cut F b) := by
  refine ⟨hR, measurableSet_le measurable_const F.ms, measurableSet_le measurable_const F.ms, ?_⟩
  filter_upwards [hd, hcover] with x hx hcov
  filter_upwards [hx] with y hy
  obtain ⟨f, hf⟩ := hy
  have hi := inverse_distortion hf
  have hl : Distortion (scaled E (atPoint F y) (-τ)) E x τ f.symm :=
    ⟨hi.vectors, hi.labels, hi.lower, hi.upper⟩
  have hu : Distortion E (scaled E (atPoint F y) τ) x τ f :=
    ⟨hf.vectors, hf.labels, hf.lower, hf.upper⟩
  have hr : exp τ * (scaled E (atPoint F y) (-τ)).u ≤ E.u := by
    change exp τ * (exp (-τ) * E.u) ≤ E.u
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  constructor
  · intro hc
    exact ⟨hkeep x (le_trans hc (shortest_le hf)), Z_le_of_distortion hl hr,
      fun _ hσ hp => pass_le hl hr hσ hp⟩
  · intro hxR
    have hyb := le_trans (hcov hxR) (shortest_le hi)
    exact ⟨le_of_mul_le_mul_left hyb (exp_pos τ), Z_le_of_distortion hu le_rfl,
      fun _ hσ hp => pass_le hu le_rfl hσ hp⟩

private theorem finite_lower (E : Sample Ω m) (K : Finset Ω) :
    ∃ w : ℝ, 0 < w ∧ ∀ x ∈ K, w ≤ E.s x := by
  induction K using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert x K _ ih =>
    obtain ⟨w, hw, hk⟩ := ih
    refine ⟨min (E.s x) w, lt_min (E.hs x) hw, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (hk y hy)

omit [IsProbabilityMeasure μ] in
/-- For a finite retained arithmetic population there is a finite upper
height cutoff. Its size need not be uniform in the level. -/
theorem support_of_finite (K : Finset Ω)
    (hK : ∀ᵐ x ∂μ, x ∈ R → x ∈ K)
    (hR : MeasurableSet R) (hkeep : ∀ x, c ≤ exp τ * E.s x → x ∈ R)
    (hd : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, ∃ f, Distortion E (atPoint F y) x τ f) :
    ∃ b : ℝ, 0 < b ∧
      Support μ κ E (scaled E F (-τ)) (scaled E F τ) R (cut F c) (cut F b) := by
  obtain ⟨w, hw, hk⟩ := finite_lower E K
  refine ⟨w / exp τ, div_pos hw (exp_pos _), support_of_distortion hR hkeep ?_ hd⟩
  filter_upwards [hK] with x hx
  intro h
  rw [mul_div_cancel₀ _ (exp_ne_zero _)]
  exact hk x (hx h)

/-- Finite-population transfer. The four factorial tests and the mass test
are compared only after translation averaging. The upper bounds must hold
uniformly in the auxiliary positive cutoff, which can depend on the level.
The two one-sided Haar bounds are at the *moved* radii. -/
theorem finite_moments {δ tail e₀ a B H : ℝ}
    (K : Finset Ω) (hK : ∀ᵐ x ∂μ, x ∈ R → x ∈ K)
    (hR : MeasurableSet R) (hkeep : ∀ x, c ≤ exp τ * E.s x → x ∈ R)
    (hd : ∀ᵐ x ∂μ, ∀ᵐ y ∂kernel A x, ∃ f, Distortion E (atPoint F y) x τ f)
    (hcut : Close A μ ((cut F c).indicator (fun _ => (1 : ℝ))) e₀)
    (hδ : ν.real (cut F c)ᶜ + e₀ ≤ δ) (hsmall : δ < 1)
    (htail : (∫ y in (cut F c)ᶜ, weight (Y (scaled E F (-τ))) r y ∂ν) ≤ tail)
    (hl : ∀ S ∈ ({Iic a, univ} : Set (Set ℝ)),
      Close A μ ((cut F c).indicator (value (scaled E F (-τ)) r S)) e)
    (hu : ∀ b : ℝ, 0 < b → ∀ S ∈ ({Iic a, univ} : Set (Set ℝ)),
      Close A μ ((cut F b).indicator (value (scaled E F τ) r S)) e)
    (hbl : B - d ≤ truncated ν (Y (scaled E F (-τ))) (Z (scaled E F (-τ))) r a)
    (hbu : truncated ν (Y (scaled E F τ)) (Z (scaled E F τ)) r a ≤ B + d)
    (hfl : H - d ≤ total ν (Y (scaled E F (-τ))) r)
    (hfu : total ν (Y (scaled E F τ)) r ≤ H + d) :
    IsProbabilityMeasure (retained μ R) ∧
    |truncated (retained μ R) (Y E) (Z E) r a - B| ≤
      (d + e + tail + δ * |B|) / (1 - δ) ∧
    |total (retained μ R) (Y E) r - H| ≤
      (d + e + tail + δ * |H|) / (1 - δ) := by
  let : ∀ x, IsProbabilityMeasure (kernel A x) := kernel_probability A
  obtain ⟨b, hb, h⟩ := support_of_finite K hK hR hkeep hd
  have hc := h.measurableC
  have hd' := h.measurableD
  refine moments h (cutoff_test A hc hcut) hδ hsmall htail ?_ ?_
  · refine bracket A hc hd' measurableSet_Iic (hl _ (by simp)) (hu b hb _ (by simp)) ?_ ?_
    · rwa [integral_value_Iic]
    · rwa [integral_value_Iic]
  · refine bracket A hc hd' MeasurableSet.univ (hl _ (by simp)) (hu b hb _ (by simp)) ?_ ?_
    · rw [value_univ]
      exact hfl
    · rw [value_univ]
      exact hfu

end
end GrossCrossings.Directional.SignFiberStationary
