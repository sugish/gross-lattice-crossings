import GrossCrossings.Directional.WindowDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Uniform expansion of the determinant tilt

The pointwise estimate holds on the entire simplex. It supplies an
explicit quadratic remainder, uniform even when some coordinates vanish.
-/

namespace GrossCrossings.Directional.WindowDensity

open MeasureTheory Filter
open scoped Topology

noncomputable section

theorem tilt_exp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (x / 2) ≤ tilt x ∧ tilt x ≤ Real.exp (x / 2 + x ^ 2 / 4) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, tilt]
  rw [tilt, if_neg h.ne']
  constructor
  · have h₁ := Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by linarith)
    rw [Real.sinh_eq] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (x / 2)).le
    rw [mul_div_assoc', mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, show x / 2 + x / 2 = x by ring] at h₂
    rw [le_div_iff₀ h]
    linarith
  · apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ h]
    have ht := Real.exp_bound' hx hx' (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at ht
    linarith [show 0 ≤ x ^ 3 by positivity]

variable {n : ℕ}

def slope (w : Fin n → ℝ) : ℝ := ∑ i, w i * ((i.val : ℝ) / 2)

private theorem coord_le {w : Fin n → ℝ} (hw : simplex w) (i : Fin n) : w i ≤ 1 := by
  exact (Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2

theorem slope_bounds {w : Fin n → ℝ} (hw : simplex w) : 0 ≤ slope w ∧ slope w ≤ n / (2 : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) (by positivity)
  · calc
      _ ≤ ∑ i, w i * ((n : ℝ) / 2) := by
        apply Finset.sum_le_sum
        intro i _
        have h : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
        exact mul_le_mul_of_nonneg_left (by linarith) (hw.1 i)
      _ = _ := by rw [← Finset.sum_mul, hw.2, one_mul]

theorem kernel_exp {w : Fin n → ℝ} (hw : simplex w) {s : ℝ} (hs : 0 ≤ s) (hu : 2 * s ≤ 1) :
    Real.exp (s * slope w) ≤ kernel s w ∧
      kernel s w ≤ Real.exp ((s * (1 + s)) * slope w) := by
  have htilt (i : Fin n) : Real.exp (s * w i) ≤ tilt (2 * s * w i) ∧
      tilt (2 * s * w i) ≤ Real.exp (s * (1 + s) * w i) := by
    have hi := hw.1 i
    have hi' := coord_le hw i
    have hu' : 2 * s * w i ≤ 1 := by nlinarith
    obtain ⟨hl, ht⟩ := tilt_exp (by positivity : 0 ≤ 2 * s * w i) hu'
    rw [show 2 * s * w i / 2 = s * w i by ring] at hl
    refine ⟨hl, ht.trans (Real.exp_le_exp.mpr ?_)⟩
    nlinarith [mul_nonneg (sq_nonneg s) (mul_nonneg hi (sub_nonneg.mpr hi'))]
  have he (r : ℝ) : Real.exp (r * slope w) =
      ∏ i : Fin n, Real.exp (r * w i) ^ ((i.val : ℝ) / 2) := by
    rw [slope, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.exp_mul, mul_assoc]
  rw [he, he, kernel]
  constructor
  · apply Finset.prod_le_prod (fun i _ => by positivity)
    exact fun i _ => Real.rpow_le_rpow (Real.exp_pos _).le (htilt i).1 (by positivity)
  · have hpos (i : Fin n) := (Real.exp_pos _).le.trans (htilt i).1
    apply Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hpos i) _)
    exact fun i _ => Real.rpow_le_rpow (hpos i) (htilt i).2 (by positivity)

theorem kernel_taylor {w : Fin n → ℝ} (hw : simplex w) {s : ℝ}
    (hs : 0 ≤ s) (hu : 2 * s ≤ 1) (hn : n * s ≤ 1) :
    1 + s * slope w ≤ kernel s w ∧
      kernel s w ≤ 1 + s * slope w + ((n : ℝ) ^ 2 + n / 2) * s ^ 2 := by
  obtain ⟨ha, hb⟩ := slope_bounds hw
  obtain ⟨hlo, hhi⟩ := kernel_exp hw hs hu
  constructor
  · rw [add_comm]
    exact (Real.add_one_le_exp _).trans hlo
  · have ht : 0 ≤ s * (1 + s) * slope w := by positivity
    have htop : s * (1 + s) * slope w ≤ n * s := by
      refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ s * (1 + s))).trans ?_
      nlinarith [mul_nonneg (by positivity : 0 ≤ (n : ℝ) * s)
        (by linarith : 0 ≤ 1 - s)]
    have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
      (by rw [abs_of_nonneg ht]; exact htop.trans hn : |s * (1 + s) * slope w| ≤ 1))
    apply hhi.trans
    linarith [pow_le_pow_left₀ ht htop 2, mul_le_mul_of_nonneg_left hb (sq_nonneg s)]

variable (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]

private theorem integrable_coord (hw : ∀ᵐ w ∂μ, simplex w) (i : Fin n) :
    Integrable (fun w => w i) μ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable ?_
  filter_upwards [hw] with w h
  rw [Real.norm_eq_abs, abs_of_nonneg (h.1 i)]
  exact coord_le h i

theorem integrable_slope (hw : ∀ᵐ w ∂μ, simplex w) : Integrable slope μ := by
  exact integrable_finsetSum (f := fun (i : Fin n) (w : Fin n → ℝ) => w i * ((i.val : ℝ) / 2)) _
    fun i _ => (integrable_coord μ hw i).mul_const _

private theorem coeff_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 2) * i) = n * ((n : ℝ) - 1) * (2 * n + 5) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

def firstCorrection (n : ℕ) : ℝ := ((n : ℝ) - 1) * (2 * n + 5) / (6 * (n + 3))

theorem slope_integral (hn : 1 ≤ n) (hw : ∀ᵐ w ∂μ, simplex w)
    (hm : ∀ i : Fin n, ∫ w, w i ∂μ = ((i.val : ℝ) + 2) / 2 / (exponent n + 1)) :
    ∫ w, slope w ∂μ = firstCorrection n := by
  unfold slope
  rw [integral_finsetSum _
    (f := fun (i : Fin n) (w : Fin n → ℝ) => w i * ((i.val : ℝ) / 2))
      (fun i _ => (integrable_coord μ hw i).mul_const _)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ = (∑ i : Fin n, ((i.val : ℝ) + 2) * i.val) / (4 * (exponent n + 1)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_mul_const, hm]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = firstCorrection n := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 2) * i), coeff_sum,
        show 4 * (exponent n + 1) = n * ((n : ℝ) + 3) by unfold exponent; ring,
        firstCorrection]
      field_simp

theorem correction_taylor (hn : 1 ≤ n) (hw : ∀ᵐ w ∂μ, simplex w)
    (hm : ∀ i : Fin n, ∫ w, w i ∂μ = ((i.val : ℝ) + 2) / 2 / (exponent n + 1))
    {s : ℝ} (hs : 0 ≤ s) (hu : 2 * s ≤ 1) (hsn : n * s ≤ 1) :
    1 + s * firstCorrection n ≤ correction μ s ∧
      correction μ s ≤ 1 + s * firstCorrection n + ((n : ℝ) ^ 2 + n / 2) * s ^ 2 := by
  have hint : Integrable (kernel s) μ := by
    refine (integrable_const (Real.exp (((n : ℝ) - 1) * s))).mono'
      (measurable_kernel s).aestronglyMeasurable ?_
    filter_upwards [hw] with w h
    obtain ⟨hl, hv⟩ := kernel_bounds hs h
    simpa only [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hl)] using hv
  have hsl : Integrable (fun w => s * slope w) μ := (integrable_slope μ hw).const_mul s
  have ha : Integrable (fun w => 1 + s * slope w) μ := (integrable_const _).add hsl
  have hb := integrable_const (μ := μ) (((n : ℝ) ^ 2 + n / 2) * s ^ 2)
  have hl := integral_mono_ae ha hint (hw.mono fun _ h => (kernel_taylor h hs hu hsn).1)
  have hv := integral_mono_ae hint (ha.add hb) (hw.mono fun _ h => (kernel_taylor h hs hu hsn).2)
  simp only [Pi.add_apply, integral_add ha hb, integral_add (integrable_const (1 : ℝ)) hsl,
    integral_const, probReal_univ, one_smul, integral_const_mul, slope_integral μ hn hw hm] at hl hv
  exact ⟨hl, hv⟩

end
end GrossCrossings.Directional.WindowDensity
