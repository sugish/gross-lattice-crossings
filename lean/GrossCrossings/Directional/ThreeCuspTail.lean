import GrossCrossings.Directional.ThreeCuspProduct
import GrossCrossings.Directional.ThreeUniformBox
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Height tail from rectangular plane intensities

The plane measure need only be specified on anchored rectangles in the
squared ratio and product coordinates. We identify its restriction to
every finite strip, then use domination and equality of **total** mass on
the unit square to recover equality there on every Borel subset. The
hyperbolic cuts are consequences, not hypotheses.

In the application the external inputs are the mean count for rectangles,
the comparison to a minimizing plane, the single-plane mass and the
successive-minima product bound.
-/

namespace GrossCrossings.Directional.ThreeCuspTail

open Real MeasureTheory Set ThreeCuspProduct
open scoped ENNReal

noncomputable section

abbrev Point := ℝ × ℝ

def rect (x y : ℝ) : Set Point := Ioc 0 x ×ˢ Ioc 0 y

theorem rect_measurable (x y : ℝ) : MeasurableSet (rect x y) :=
  measurableSet_Ioc.prod measurableSet_Ioc

/-- Only the unmarked integral over positive ordered lengths is needed. -/
def PlaneBoxes (ν : Measure Point) (Z : ℝ) : Prop :=
  ∀ v w : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ w →
    ν (rect (v^2) (w^2)) = ENNReal.ofReal (ThreeUniformBox.mass v w Z)

private theorem cdf_ext (ν ξ : Measure Point) [IsFiniteMeasure ν]
    (h : ∀ a b : ℝ, ν (Iic a ×ˢ Iic b) = ξ (Iic a ×ˢ Iic b)) : ν = ξ := by
  have hx (a : ℝ) (T : Set ℝ) (hT : MeasurableSet T) :
      ν (Iic a ×ˢ T) = ξ (Iic a ×ˢ T) := by
    have eq (ρ : Measure Point) (S : Set ℝ) (hS : MeasurableSet S) :
        (ρ.restrict (Prod.fst ⁻¹' Iic a)).map Prod.snd S = ρ (Iic a ×ˢ S) := by
      rw [Measure.map_apply measurable_snd hS,
        Measure.restrict_apply (measurable_snd hS), inter_comm]
      rfl
    have he : (ν.restrict (Prod.fst ⁻¹' Iic a)).map Prod.snd =
        (ξ.restrict (Prod.fst ⁻¹' Iic a)).map Prod.snd := by
      apply Measure.ext_of_Iic
      intro b
      rw [eq _ _ measurableSet_Iic, eq _ _ measurableSet_Iic, h a b]
    rw [← eq ν _ hT, ← eq ξ _ hT, he]
  apply Measure.ext_prod
  intro S T hS hT
  have eq (ρ : Measure Point) (A : Set ℝ) (hA : MeasurableSet A) :
      (ρ.restrict (Prod.snd ⁻¹' T)).map Prod.fst A = ρ (A ×ˢ T) := by
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
    rfl
  have he : (ν.restrict (Prod.snd ⁻¹' T)).map Prod.fst =
      (ξ.restrict (Prod.snd ⁻¹' T)).map Prod.fst := by
    apply Measure.ext_of_Iic
    intro a
    rw [eq _ _ measurableSet_Iic, eq _ _ measurableSet_Iic, hx _ T hT]
  rw [← eq ν _ hS, ← eq ξ _ hS, he]

variable {ν : Measure Point} {Z C H : ℝ}

theorem PlaneBoxes.rect_eq (hν : PlaneBoxes ν Z) (hZ : 0 < Z)
    {x : ℝ} (hx1 : x ≤ 1) (y : ℝ) :
    ν (rect x y) = ENNReal.ofReal (1/Z) * volume (rect x y) := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have h := hν (√x) (√y) (sqrt_nonneg _) (by simpa using sqrt_le_sqrt hx1) (sqrt_nonneg _)
      rw [ThreeUniformBox.mass_eq (sqrt_nonneg _) (sqrt_nonneg _),
        sq_sqrt hx, sq_sqrt hy] at h
      rw [h, rect, Measure.volume_eq_prod, Measure.prod_prod,
        Real.volume_Ioc, Real.volume_Ioc, sub_zero, sub_zero, ← ENNReal.ofReal_mul hx,
        ← ENNReal.ofReal_mul (show 0 ≤ 1/Z by positivity)]
      congr 1
      ring
    · simp [rect, Ioc_eq_empty (not_lt.mpr (le_of_not_ge hy))]
  · simp [rect, Ioc_eq_empty (not_lt.mpr (le_of_not_ge hx))]

/-- The rectangular integrals determine every Borel cut in the strip. -/
theorem PlaneBoxes.restrict_eq (hν : PlaneBoxes ν Z) (hZ : 0 < Z) (C : ℝ) :
    ν.restrict (rect 1 C) = ENNReal.ofReal (1/Z) • volume.restrict (rect 1 C) := by
  have : IsFiniteMeasure (ν.restrict (rect 1 C)) := by
    constructor
    rw [Measure.restrict_apply_univ, hν.rect_eq hZ le_rfl, rect,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    finiteness
  apply cdf_ext
  intro a b
  have hcut : (Iic a ×ˢ Iic b) ∩ rect 1 C = rect (min a 1) (min b C) := by
    ext p
    simp only [rect, mem_inter_iff, mem_prod, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_Iic.prod measurableSet_Iic),
    Measure.restrict_apply (measurableSet_Iic.prod measurableSet_Iic), hcut,
    hν.rect_eq hZ (min_le_right a 1)]
  rfl

theorem strict_measurable (u C : ℝ) : MeasurableSet (strictRegion u C) :=
  (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Ioc).inter
    (measurableSet_lt (measurable_fst.mul measurable_snd) measurable_const))

theorem strict_subset (u C : ℝ) : strictRegion u C ⊆ rect 1 C :=
  fun _ h => ⟨h.1, h.2.1⟩

theorem PlaneBoxes.strict_measure (hν : PlaneBoxes ν Z) (hZ : 0 < Z)
    {u : ℝ} (hu : 0 < u) (hC : 0 < C) :
    ν (strictRegion u C) = ENNReal.ofReal (area u C / Z) := by
  have h := congrArg (fun m : Measure Point => m (strictRegion u C)) (hν.restrict_eq hZ C)
  rw [Measure.smul_apply, Measure.restrict_apply (strict_measurable u C),
    Measure.restrict_apply (strict_measurable u C), inter_eq_left.mpr (strict_subset u C),
    strict_volume_eq hu] at h
  have hfin : volume (region u C) ≠ ∞ := by
    rw [volume_eq_integral hu hC]
    exact ENNReal.ofReal_ne_top
  rw [show area u C / Z = (1/Z)*area u C by ring,
    ENNReal.ofReal_mul (show 0 ≤ 1/Z by positivity), area, ENNReal.ofReal_toReal hfin]
  exact h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s t : Ω → ℝ}

def coords (s t : Ω → ℝ) (ω : Ω) : Point :=
  (ratioSq (s ω) (t ω), productSq (s ω) (t ω))

theorem coords_measurable (hs : Measurable s) (ht : Measurable t) :
    Measurable (coords s t) :=
  ((hs.div ht).pow_const 2).prodMk ((hs.mul (ht.pow_const 2)).pow_const 2)

/-- Domination by the plane count can be checked on test integrals. -/
theorem domination (hs : Measurable s) (ht : Measurable t)
    (h : ∀ f : Point → ℝ≥0∞, Measurable f →
      (∫⁻ ω, f (coords s t ω) ∂μ) ≤ ∫⁻ p, f p ∂ν) :
    μ.map (coords s t) ≤ ν := by
  rw [Measure.le_iff]
  intro S hS
  have hf : Measurable (S.indicator (1 : Point → ℝ≥0∞)) := measurable_const.indicator hS
  have hc := h _ hf
  rw [← lintegral_map hf (coords_measurable hs ht)] at hc
  exact (lintegral_indicator_one hS).symm.trans_le (hc.trans_eq (lintegral_indicator_one hS))

/-- Only one scalar equality is needed in addition to domination. -/
theorem unit_restriction [IsFiniteMeasure μ] (hν : PlaneBoxes ν Z)
    (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω)
    (hdom : μ.map (coords s t) ≤ ν)
    (hone : μ {ω | s ω * (t ω)^2 ≤ 1} = ENNReal.ofReal (ThreeUniformBox.mass 1 1 Z)) :
    (μ.map (coords s t)).restrict (rect 1 1) = ν.restrict (rect 1 1) := by
  apply Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono_measure hdom _)
  have hν₁ := hν 1 1 zero_le_one le_rfl zero_le_one
  rw [one_pow] at hν₁
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hν₁, ← hone,
    Measure.map_apply (coords_measurable hs ht) (rect_measurable _ _)]
  apply measure_congr
  filter_upwards [hord] with ω hω
  have hs' := hω.1
  have ht' := hs'.trans_le hω.2
  have hx : ratioSq (s ω) (t ω) ∈ Ioc (0:ℝ) 1 :=
    ⟨pow_pos (div_pos hs' ht') 2, pow_le_one₀ (div_pos hs' ht').le
      ((div_le_one ht').mpr hω.2)⟩
  have hy : 0 < s ω * (t ω)^2 := by positivity
  apply propext
  change (ratioSq (s ω) (t ω) ∈ Ioc (0:ℝ) 1 ∧ (s ω * (t ω)^2)^2 ∈ Ioc (0:ℝ) 1) ↔
    s ω * (t ω)^2 ≤ 1
  rw [and_iff_right hx, mem_Ioc, and_iff_right (pow_pos hy 2)]
  simpa only [one_pow] using (sq_le_sq₀ hy.le zero_le_one)

/-- Cut the measure by the actual strict height inequality. -/
theorem sandwich [IsFiniteMeasure μ] (hν : PlaneBoxes ν Z) (hZ : 0 < Z)
    (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω)
    (hcap : ∀ᵐ ω ∂μ, productSq (s ω) (t ω) ≤ C)
    (hdom : μ.map (coords s t) ≤ ν)
    (hone : μ {ω | s ω * (t ω)^2 ≤ 1} = ENNReal.ofReal (ThreeUniformBox.mass 1 1 Z))
    (hC : 1 ≤ C) (hH : 1 ≤ H) :
    area ((H⁻¹)^2) 1 / Z ≤ μ.real {ω | H < cuspHeight (s ω) (t ω)} ∧
      μ.real {ω | H < cuspHeight (s ω) (t ω)} ≤ area ((H⁻¹)^2) C / Z := by
  have hH' := zero_lt_one.trans_le hH
  have hC' := zero_lt_one.trans_le hC
  let u := (H⁻¹)^2
  have hu : 0 < u := by unfold u; positivity
  have hunit := unit_restriction hν hs ht hord hdom hone
  have hcut := congrArg (fun m : Measure Point => m (strictRegion u 1)) hunit
  rw [Measure.restrict_apply (strict_measurable u 1), Measure.restrict_apply (strict_measurable u 1),
    inter_eq_left.mpr (strict_subset u 1), Measure.map_apply (coords_measurable hs ht)
      (strict_measurable u 1), hν.strict_measure hZ hu zero_lt_one] at hcut
  have hup := hdom (strictRegion u C)
  rw [Measure.map_apply (coords_measurable hs ht) (strict_measurable u C),
    hν.strict_measure hZ hu hC'] at hup
  have hl : ENNReal.ofReal (area u 1 / Z) ≤ μ {ω | H < cuspHeight (s ω) (t ω)} := by
    rw [← hcut]
    apply measure_mono_ae
    filter_upwards [hord] with ω hω hm
    exact ((mem_strictRegion_iff (C := 1) hω.1 hω.2 hH').mp hm).2
  have hh : μ {ω | H < cuspHeight (s ω) (t ω)} ≤ ENNReal.ofReal (area u C / Z) := by
    refine le_trans (measure_mono_ae ?_) hup
    filter_upwards [hord, hcap] with ω hω hc hm
    exact (mem_strictRegion_iff hω.1 hω.2 hH').mpr ⟨hc, hm⟩
  have ha (c : ℝ) : 0 ≤ area u c / Z := div_nonneg ENNReal.toReal_nonneg hZ.le
  have h₁ := ENNReal.toReal_mono (measure_ne_top μ _) hl
  have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (ha 1)] at h₁
  rw [ENNReal.toReal_ofReal (ha C)] at h₂
  exact ⟨h₁, h₂⟩

def minkowskiCap : ℝ := (6/π)^2

theorem one_le_cap : 1 ≤ minkowskiCap := by
  have h : 1 ≤ 6/π := (one_le_div pi_pos).mpr (by linarith [pi_le_four])
  exact one_le_pow₀ h

/-- The only use of the third length is to eliminate it by Minkowski's
upper bound for the product of all three successive minima. -/
theorem cap_of_product {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hp : a*b*c ≤ 6/π) :
    productSq a b ≤ minkowskiCap := by
  have hb := ha.trans_le hab
  have h : a*b^2 ≤ 6/π := calc
    a*b^2 = a*b*b := by ring
    _ ≤ a*b*c := mul_le_mul_of_nonneg_left hbc (mul_nonneg ha.le hb.le)
    _ ≤ 6/π := hp
  exact pow_le_pow_left₀ (by positivity : 0 ≤ a*b^2) h 2

/-- Proposition 3.2. The hypothesis on the unit event is one mass, with
no distributional assumption inside it. The plane intensity is specified
only by the lengths integrated on anchored rectangles. -/
theorem tail [IsFiniteMeasure μ] (hν : PlaneBoxes ν Z) (hZ : 0 < Z)
    (hs : Measurable s) (ht : Measurable t) {w : Ω → ℝ}
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω ∧ t ω ≤ w ω)
    (hprod : ∀ᵐ ω ∂μ, s ω * t ω * w ω ≤ 6/π)
    (hdom : μ.map (coords s t) ≤ ν)
    (hone : μ {ω | s ω * (t ω)^2 ≤ 1} = ENNReal.ofReal (ThreeUniformBox.mass 1 1 Z))
    (hH : 1 ≤ H) :
    0 ≤ μ.real {ω | H < cuspHeight (s ω) (t ω)} - (1 + 2*log H)/(Z*H^2) ∧
    μ.real {ω | H < cuspHeight (s ω) (t ω)} - (1 + 2*log H)/(Z*H^2) ≤
      log minkowskiCap / (Z*H^2) := by
  have ho : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω :=
    hord.mono fun _ h => ⟨h.1, h.2.1⟩
  have hc : ∀ᵐ ω ∂μ, productSq (s ω) (t ω) ≤ minkowskiCap := by
    filter_upwards [hord, hprod] with ω h hp
    exact cap_of_product h.1 h.2.1 h.2.2 hp
  obtain ⟨hl, hu⟩ := sandwich hν hZ hs ht ho hc hdom hone one_le_cap hH
  have h := tail_bounds hH one_le_cap hl hu
  have hH' := zero_lt_one.trans_le hH
  have he (x : ℝ) : (H⁻¹)^2*x/Z = x/(Z*H^2) := by field_simp
  simpa only [he] using h

section Countable

variable {ι : Type*} [Countable ι] {P : ι → Ω → Point}

/-- The plane labels retain multiplicity even when two marks coincide. -/
def hits (P : ι → Ω → Point) (A : Set Point) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, A.indicator (1 : Point → ℝ≥0∞) (P i ω)

def intensity (μ : Measure Ω) (P : ι → Ω → Point) : Measure Point :=
  Measure.sum (fun i => μ.map (P i))

theorem intensity_apply (hP : ∀ i, Measurable (P i)) {A : Set Point} (hA : MeasurableSet A) :
    intensity μ P A = ∫⁻ ω, hits P A ω ∂μ := by
  have hf : Measurable (A.indicator (1 : Point → ℝ≥0∞)) := measurable_const.indicator hA
  unfold intensity hits
  rw [Measure.sum_apply _ hA, lintegral_tsum
    (f := fun i ω => A.indicator (1 : Point → ℝ≥0∞) (P i ω))
    (fun i => (hf.comp (hP i)).aemeasurable)]
  refine tsum_congr fun i => ?_
  rw [← lintegral_map hf (hP i), lintegral_indicator_one hA]

theorem realized_le_intensity (hP : ∀ i, Measurable (P i))
    (hs : Measurable s) (ht : Measurable t)
    (hrep : ∀ᵐ ω ∂μ, ∃ i, P i ω = coords s t ω) :
    μ.map (coords s t) ≤ intensity μ P := by
  rw [Measure.le_iff]
  intro A hA
  have hf : Measurable (A.indicator (1 : Point → ℝ≥0∞)) := measurable_const.indicator hA
  rw [intensity_apply hP hA, ← lintegral_indicator_one (μ := μ.map (coords s t)) hA,
    lintegral_map hf (coords_measurable hs ht)]
  apply lintegral_mono_ae
  filter_upwards [hrep] with ω h
  obtain ⟨i, hi⟩ := h
  rw [← hi]
  exact ENNReal.le_tsum i

/-- This boundary is null for *all* counted labels simultaneously. In
particular no uniqueness at the equality boundary is needed. -/
theorem no_edge (hP : ∀ i, Measurable (P i))
    (hν : PlaneBoxes (intensity μ P) Z) (hZ : 0 < Z) :
    ∀ᵐ ω ∂μ, ∀ i, P i ω ∈ rect 1 1 → (P i ω).2 < 1 := by
  let B : Set Point := Ioc 0 1 ×ˢ ({1} : Set ℝ)
  have hB : MeasurableSet B := measurableSet_Ioc.prod (measurableSet_singleton _)
  have hsub : B ⊆ rect 1 1 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change y = 1 at hy
    subst y
    exact ⟨hx, zero_lt_one, le_rfl⟩
  have hz : intensity μ P B = 0 := by
    have h := congrArg (fun m : Measure Point => m B) (hν.restrict_eq hZ 1)
    rw [Measure.smul_apply, Measure.restrict_apply hB, Measure.restrict_apply hB,
      inter_eq_left.mpr hsub] at h
    rw [h, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero, smul_zero]
  unfold intensity at hz
  rw [Measure.sum_apply _ hB] at hz
  apply ae_all_iff.mpr
  intro i
  have hz' : (μ.map (P i)) B = 0 :=
    eq_bot_iff.mpr ((ENNReal.le_tsum i).trans_eq hz)
  rw [Measure.map_apply (hP i) hB] at hz'
  rw [ae_iff]
  apply measure_mono_null _ hz'
  intro ω hω
  change ¬ (P i ω ∈ rect 1 1 → (P i ω).2 < 1) at hω
  obtain ⟨hm, hn⟩ := Classical.not_imp.mp hω
  exact ⟨hm.1, le_antisymm hm.2.2 (le_of_not_gt hn)⟩

/-- Derive the one scalar mass from realization, comparison of products and
uniqueness **only in the strict interior**. -/
theorem unit_mass (hP : ∀ i, Measurable (P i))
    (hν : PlaneBoxes (intensity μ P) Z) (hZ : 0 < Z)
    (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω)
    (hrep : ∀ᵐ ω ∂μ, ∃ i, P i ω = coords s t ω)
    (hmin : ∀ᵐ ω ∂μ, ∀ i, productSq (s ω) (t ω) ≤ (P i ω).2)
    (huni : ∀ᵐ ω ∂μ, {i | (P i ω).2 < 1}.Subsingleton) :
    μ {ω | s ω * (t ω)^2 ≤ 1} = ENNReal.ofReal (ThreeUniformBox.mass 1 1 Z) := by
  have h := hν 1 1 zero_le_one le_rfl zero_le_one
  rw [one_pow, intensity_apply hP (rect_measurable _ _)] at h
  have hA : MeasurableSet {ω | s ω * (t ω)^2 ≤ 1} :=
    measurableSet_le (hs.mul (ht.pow_const 2)) measurable_const
  rw [← h, ← lintegral_indicator_one hA]
  apply lintegral_congr_ae
  filter_upwards [hord, hrep, hmin, huni, no_edge hP hν hZ] with ω ho hr hm hu hn
  have hs' := ho.1
  have ht' := hs'.trans_le ho.2
  have hy : 0 < s ω * (t ω)^2 := by positivity
  have hy' : productSq (s ω) (t ω) ≤ 1 ↔ s ω * (t ω)^2 ≤ 1 := by
    simpa only [productSq, one_pow] using (sq_le_sq₀ hy.le zero_le_one)
  unfold hits
  by_cases hω : s ω * (t ω)^2 ≤ 1
  · obtain ⟨i, hi⟩ := hr
    have hi' : P i ω ∈ rect 1 1 := by
      rw [hi]
      exact ⟨⟨pow_pos (div_pos hs' ht') 2,
        pow_le_one₀ (div_pos hs' ht').le ((div_le_one ht').mpr ho.2)⟩,
        ⟨pow_pos hy 2, hy'.mpr hω⟩⟩
    rw [tsum_eq_single i, indicator_of_mem hi', indicator_of_mem
      (show ω ∈ {a | s a * (t a)^2 ≤ 1} from hω)]
    · rfl
    intro j hj
    apply indicator_of_notMem
    intro hj'
    exact hj (hu (hn j hj') (hn i hi'))
  · rw [indicator_of_notMem (show ω ∉ {a | s a * (t a)^2 ≤ 1} from hω)]
    symm
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    apply indicator_of_notMem
    exact fun hi => hω (hy'.mp ((hm i).trans hi.2.2))

/-- The tail bound using only the rectangular counting integral and
the almost-sure geometric facts, without any input about a height tail. -/
theorem tail_from_planes [IsFiniteMeasure μ] (hZ : 0 < Z)
    (hs : Measurable s) (ht : Measurable t) {w : Ω → ℝ}
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω ∧ t ω ≤ w ω)
    (hprod : ∀ᵐ ω ∂μ, s ω * t ω * w ω ≤ 6/π)
    (hP : ∀ i, Measurable (P i))
    (hrep : ∀ᵐ ω ∂μ, ∃ i, P i ω = coords s t ω)
    (hmin : ∀ᵐ ω ∂μ, ∀ i, productSq (s ω) (t ω) ≤ (P i ω).2)
    (huni : ∀ᵐ ω ∂μ, {i | (P i ω).2 < 1}.Subsingleton)
    (hmean : ∀ v y : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ y →
      (∫⁻ ω, hits P (rect (v^2) (y^2)) ω ∂μ) = ENNReal.ofReal (ThreeUniformBox.mass v y Z))
    (hH : 1 ≤ H) :
    0 ≤ μ.real {ω | H < cuspHeight (s ω) (t ω)} - (1 + 2*log H)/(Z*H^2) ∧
    μ.real {ω | H < cuspHeight (s ω) (t ω)} - (1 + 2*log H)/(Z*H^2) ≤
      log minkowskiCap / (Z*H^2) := by
  have hν : PlaneBoxes (intensity μ P) Z := by
    intro v y hv hv' hy
    rw [intensity_apply hP (rect_measurable _ _), hmean v y hv hv' hy]
  have ho := hord.mono (fun _ h => And.intro h.1 h.2.1)
  exact tail hν hZ hs ht hord hprod (realized_le_intensity hP hs ht hrep)
    (unit_mass hP hν hZ hs ht ho hrep hmin huni) hH

end Countable

end

end GrossCrossings.Directional.ThreeCuspTail
