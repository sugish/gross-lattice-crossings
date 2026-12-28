import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective transfer of a small last-minimum window in dimension three

Here h = log(b³), d is the Sobolev order, and δ is the width in the
rescaled length and angle coordinates. The comparison uses two smooth
bounds, each with derivatives supported in thin strips. The paper supplies
the chart, the strips, the Haar law and the smooth-test estimate.
-/

noncomputable section

namespace GrossCrossings.Directional.WindowTransfer

open Real Filter MeasureTheory
open scoped Topology

/-- Volume scale at the lower endpoint of the last minimum. -/
def mass (h : ℝ) := h ^ (7/2 : ℝ)

/-- The compact L² bound gains the square root of the volume of a strip. -/
def normScale (d h δ : ℝ) := (h * δ) ^ (-d) * (mass h * δ) ^ (1/2 : ℝ)

/-- The small parameter in the arithmetic range condition. -/
def ratio (d κ p h : ℝ) := p ^ (-κ) / h ^ (d + 7/4)

/-- Smoothing width relative to h. -/
def width (d κ p h : ℝ) := ratio d κ p h ^ (d + 1/2)⁻¹

variable {d κ p h δ C K B : ℝ}

theorem width_pos (d κ : ℝ) (hp : 0 < p) (hh : 0 < h) :
    0 < width d κ p h := by
  unfold width ratio
  positivity

/-- The smooth-test error has exactly the scale of the boundary loss. -/
theorem balance (hd : 0 ≤ d) (hp : 0 < p) (hh : 0 < h) :
    p ^ (-κ) * normScale d h (width d κ p h) = mass h * width d κ p h := by
  let w := width d κ p h
  have hw : 0 < w := width_pos _ _ hp hh
  have hbase : w ^ (d + 1/2) * h ^ (d + 7/4) = p ^ (-κ) := by
    dsimp [w, width, ratio]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one,
      div_mul_cancel₀ _ (by positivity)]
  change p ^ (-κ) * normScale d h w = mass h * w
  rw [← hbase, normScale, mass, Real.mul_rpow hh.le hw.le, Real.mul_rpow (by positivity) hw.le,
    ← Real.rpow_mul hh.le]
  calc
    _ = h ^ (d + 7/4) * h ^ (-d) * h ^ ((7/2 : ℝ) * (1/2)) *
          (w ^ (d + 1/2) * w ^ (-d) * w ^ (1/2 : ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hw, ← Real.rpow_add hw,
        show d + 7/4 + -d + 7/2 * (1/2) = (7/2 : ℝ) by ring,
        show d + 1/2 + -d + 1/2 = (1 : ℝ) by ring, Real.rpow_one]

theorem power_ratio (hp : 0 < p) (α : ℝ) :
    ratio d κ p (p ^ (-α)) = p ^ (-(κ - α * (d + 7/4))) := by
  rw [ratio, ← Real.rpow_mul hp.le, ← Real.rpow_sub hp]
  congr 1
  ring

variable {ι : Type*} {l : Filter ι} {P H : ι → ℝ}

theorem power_range (hp : Tendsto P l atTop) {α : ℝ}
    (ha : α * (d + 7/4) < κ) :
    Tendsto (fun i => ratio d κ (P i) (P i ^ (-α))) l (𝓝 0) := by
  refine ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp hp).inv_tendsto_atTop.congr' ?_
  filter_upwards [hp.eventually_gt_atTop 0] with i hi
  rw [power_ratio hi, Real.rpow_neg hi.le]
  rfl

theorem width_zero (hd : 0 ≤ d)
    (hr : Tendsto (fun i => ratio d κ (P i) (H i)) l (𝓝 0)) :
    Tendsto (fun i => width d κ (P i) (H i)) l (𝓝 0) := by
  have ht : 0 < (d + 1/2)⁻¹ := by positivity
  simpa only [width, Real.zero_rpow ht.ne'] using hr.rpow_const (.inr ht.le)

/-- The weighted derivative f vanishes off a boundary strip. -/
theorem strip_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {S : Set Y} {f : Y → ℝ} (hs : MeasurableSet S) (hf : Measurable f)
    (hz : ∀ y ∉ S, f y = 0) (hb : ∀ y ∈ S, |f y| ≤ B) :
    (∫ y, f y ^ 2 ∂μ) ≤ μ.real S * B ^ 2 := by
  let g := S.indicator (fun _ => B ^ 2)
  have gi : Integrable g μ := (integrable_const _).indicator hs
  have le (y : Y) : f y ^ 2 ≤ g y := by
    by_cases hy : y ∈ S
    · simpa only [sq_abs, g, Set.indicator_of_mem hy] using
        pow_le_pow_left₀ (abs_nonneg (f y)) (hb y hy) 2
    · simp [g, hy, hz y hy]
  have fi : Integrable (fun y => f y ^ 2) μ := by
    apply gi.mono' (hf.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le y
  refine (integral_mono fi gi le).trans_eq ?_
  unfold g
  rw [integral_indicator_const _ hs, smul_eq_mul]

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

/-- Finite weighted Sobolev sum. Index i labels a differential monomial,
including order zero. The height factor is included in f i. The inequality
on S and B allows a larger support with a smaller bound for order zero. -/
theorem strip_norm {I : Finset ι} {f : ι → Y → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hterm : ∀ i ∈ I, ∃ (S : Set Y) (b : ℝ), MeasurableSet S ∧ Measurable (f i) ∧
      (∀ y ∉ S, f i y = 0) ∧ (∀ y ∈ S, |f i y| ≤ b) ∧ μ.real S * b ^ 2 ≤ A ^ 2) :
    √(∑ i ∈ I, ∫ y, f i y ^ 2 ∂μ) ≤ √(I.card : ℝ) * A := by
  have hi (i : ι) (hi : i ∈ I) : (∫ y, f i y ^ 2 ∂μ) ≤ A ^ 2 := by
    obtain ⟨_, _, s, m, z, b, t⟩ := hterm i hi
    exact (strip_integral s m z b).trans t
  have hs := Finset.sum_le_sum hi
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  refine (Real.sqrt_le_sqrt hs).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hA]

omit [IsFiniteMeasure μ] in
/-- Separate compact smooth majorants and minorants. The norms below are
of the test lifts. Only these two instances of the arithmetic smooth-test
estimate are needed, without estimates at ties or for arbitrary sets. -/
theorem compare {ν : Measure Y} {F L U : Y → ℝ} {sL sU : ℝ}
    (hd : 0 ≤ d) (hp : 0 < p) (hh : 0 < h) (hC : 0 ≤ C)
    (hL : Integrable L ν) (hF : Integrable F ν) (hU : Integrable U ν)
    (hlo : L ≤ F) (hhi : F ≤ U)
    (hml : (∫ y, F y ∂μ) - (∫ y, L y ∂μ) ≤ B * (mass h * width d κ p h))
    (hmu : (∫ y, U y ∂μ) - (∫ y, F y ∂μ) ≤ B * (mass h * width d κ p h))
    (hl : |(∫ y, L y ∂ν) - (∫ y, L y ∂μ)| ≤ C * p ^ (-κ) * sL)
    (hu : |(∫ y, U y ∂ν) - (∫ y, U y ∂μ)| ≤ C * p ^ (-κ) * sU)
    (hsL : sL ≤ K * normScale d h (width d κ p h))
    (hsU : sU ≤ K * normScale d h (width d κ p h)) :
    |(∫ y, F y ∂ν) - (∫ y, F y ∂μ)| ≤ (B + C * K) * (mass h * width d κ p h) := by
  have err (s : ℝ) (hs : s ≤ K * normScale d h (width d κ p h)) :
      C * p ^ (-κ) * s ≤ C * K * (mass h * width d κ p h) := by
    apply (mul_le_mul_of_nonneg_left hs
      (mul_nonneg hC (Real.rpow_nonneg hp.le (-κ)))).trans_eq
    rw [← balance hd hp hh]
    ring
  rw [abs_le, add_mul]
  constructor
  · linarith only [hml, (abs_le.mp (hl.trans (err _ hsL))).1, integral_mono hL hF hlo]
  · linarith only [hmu, (abs_le.mp (hu.trans (err _ hsU))).2, integral_mono hF hU hhi]

/-- Allow a varying box. The numerator and denominator require no
independence, and the atom sizes of the sample are unrestricted. -/
theorem conditional_bound {a n m r t e : ℝ}
    (he : 0 ≤ e) (hc : 2 * e ≤ m) (hm : 0 < m)
    (hn : |n - m| ≤ e) (ha : |a - r| ≤ e)
    (hr : 0 ≤ r) (hrm : r ≤ m)
    (hl : |r / m - B| ≤ t) :
    0 < n ∧ |a / n - B| ≤ 4 * e / m + t := by
  have hn' : m/2 ≤ n := by linarith [(abs_le.mp hn).1]
  have np : 0 < n := by linarith
  have ht' : r / m ≤ 1 := (div_le_iff₀ hm).mpr (by simpa using hrm)
  have hmul : |(n - m) * (r / m)| ≤ e := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hr hm.le)]
    exact (mul_le_mul_of_nonneg_left ht' (abs_nonneg (n-m))).trans (by simpa using hn)
  have hdiff : |a / n - r / m| ≤ 4 * e / m := by
    rw [show a / n - r / m = ((a - r) - (n - m) * (r / m)) / n by field_simp; ring,
      abs_div, abs_of_pos np]
    refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ha hmul)) np.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hn').trans_eq ?_
    ring
  exact ⟨np, (abs_sub_le _ (r / m) _).trans (add_le_add hdiff hl)⟩

/-- A moving comparison and the Haar onset yield the same leading constant. -/
theorem normalized_limit {A M : ι → ℝ} {c : ℝ}
    (hd : 0 ≤ d) (hr : Tendsto (fun i => ratio d κ (P i) (H i)) l (𝓝 0))
    (hh : ∀ᶠ i in l, 0 < H i)
    (hm : Tendsto (fun i => M i / mass (H i)) l (𝓝 c))
    (ha : ∀ᶠ i in l, |A i - M i| ≤ C * (mass (H i) * width d κ (P i) (H i))) :
    Tendsto (fun i => A i / mass (H i)) l (𝓝 c) := by
  have he : Tendsto (fun i => (A i - M i) / mass (H i)) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (g := fun i => C * width d κ (P i) (H i)) ?_ ?_
    · filter_upwards [ha, hh] with i hi hi'
      have hpos : 0 < mass (H i) := Real.rpow_pos_of_pos hi' _
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      exact hi.trans_eq (by ring)
    · simpa only [mul_zero] using (width_zero hd hr).const_mul C
  simpa only [sub_div, sub_add_cancel, zero_add] using he.add hm

/-- A separate arithmetic estimate for the second minimum is needed to
see the same correction after subtracting two order-one terms. -/
theorem correction_limit {A M T J : ι → ℝ} {c : ℝ}
    (hid : ∀ᶠ i in l, J i - M i = 2 * T i)
    (ht : Tendsto (fun i => T i / mass (H i)) l (𝓝 c))
    (ha : Tendsto (fun i => (M i - A i) / mass (H i)) l (𝓝 0)) :
    Tendsto (fun i => (J i - A i) / mass (H i)) l (𝓝 (2 * c)) := by
  have h := (ht.const_mul 2).add ha
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hid] with i hi
  rw [← mul_div_assoc, ← hi, ← add_div]
  ring

/-- Simultaneous conclusion for every box, with a common exceptional set of
indices and a common error rate. The shape, labels and averaging convention
are encoded by R and A. This also permits varying boxes. -/
theorem moving_boxes {Q : Type*} {A R : ι → Q → ℝ} {target : Q → ℝ} {N M t : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hp : ∀ᶠ i in l, 0 < P i) (hh : ∀ᶠ i in l, 0 < H i)
    (hr : Tendsto (fun i => ratio d κ (P i) (H i)) l (𝓝 0))
    (hm : Tendsto (fun i => M i / mass (H i)) l (𝓝 c))
    (ht : Tendsto t l (𝓝 0))
    (hn : ∀ᶠ i in l, |N i - M i| ≤ C * (mass (H i) * width d κ (P i) (H i)))
    (ha : ∀ᶠ i in l, ∀ q,
      0 ≤ R i q ∧ R i q ≤ M i ∧ |R i q / M i - target q| ≤ t i ∧
      |A i q - R i q| ≤ C * (mass (H i) * width d κ (P i) (H i))) :
    Tendsto (fun i => N i / mass (H i)) l (𝓝 c) ∧
    (∀ᶠ i in l, 0 < N i ∧ ∀ q, |A i q / N i - target q| ≤
      8 * C / c * width d κ (P i) (H i) + t i) ∧
    ∀ q : ι → Q, Tendsto (fun i => A i (q i) / N i - target (q i)) l (𝓝 0) := by
  have hw := width_zero hd hr
  have hw' : Tendsto (fun i => 2 * C * width d κ (P i) (H i)) l (𝓝 0) := by
    simpa only [mul_zero] using hw.const_mul (2 * C)
  have hb : ∀ᶠ i in l, 0 < N i ∧ ∀ q, |A i q / N i - target q| ≤
      8 * C / c * width d κ (P i) (H i) + t i := by
    filter_upwards [hp, hh, hm.eventually_const_le (half_lt_self hc),
      hw'.eventually_le_const (half_pos hc), hn, ha] with i pi hi mi wi ni ai
    have hmi : 0 < mass (H i) := Real.rpow_pos_of_pos hi _
    have hM : c / 2 * mass (H i) ≤ M i := (le_div_iff₀ hmi).mp mi
    have hwpos := width_pos d κ pi hi
    let e := C * (mass (H i) * width d κ (P i) (H i))
    have he : 0 ≤ e := by unfold e; positivity
    have hsmall : 2 * e ≤ M i := by
      refine le_trans ?_ hM
      unfold e
      convert mul_le_mul_of_nonneg_right wi hmi.le using 1
      ring
    have hMpos : 0 < M i := lt_of_lt_of_le (by positivity) hM
    have hl : -e ≤ N i - M i := (abs_le.mp ni).1
    refine ⟨by linarith, fun q => ?_⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ai q
    refine (conditional_bound he hsmall hMpos ni h₄ h₁ h₂ h₃).2.trans
      (add_le_add ?_ le_rfl)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hM).trans_eq ?_
    unfold e
    field_simp
    ring
  refine ⟨normalized_limit hd hr hh hm hn, hb, fun q => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (g := fun i => 8 * C / c * width d κ (P i) (H i) + t i)
    (hb.mono fun i hi => hi.2 (q i)) ?_
  simpa only [mul_zero, zero_add] using (hw.const_mul (8 * C / c)).add ht

end GrossCrossings.Directional.WindowTransfer
