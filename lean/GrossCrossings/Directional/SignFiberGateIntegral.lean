import GrossCrossings.Directional.SignFiberDyadicKernel
import GrossCrossings.Directional.SignFiberDyadicSeries
import GrossCrossings.Directional.SignFiberIntegrate

/-!
# From a vertical gate to a one-row probability in the cusp

Integrate the two pointwise comparisons with density 6s/π. The horizontal
error only occurs on a vertical pass, so its pure contribution has order u⁴.
The open left endpoint avoids imposing any test at the degenerate length zero.
-/

namespace GrossCrossings.Directional.SignFiberGateIntegral

open MeasureTheory Real SignFiberClipped SignFiberProfile SignFiberCDF
open scoped Interval
noncomputable section

variable {u Z h Δ ε τ η : ℝ} {P : ℝ → ℝ}

def row (u Z : ℝ) (P : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u * Z, 6 * s / π * P s

def main (u Z h : ℝ) : ℝ :=
  6 * u ^ 4 / h ^ 3 * F (h * Z)

def error (u Z Δ ε : ℝ) : ℝ :=
  3 / π * u ^ 2 * Z ^ 2 * Δ * (1 + ε) + 4 / π * u ^ 4 * Z ^ 3 * ε

/-- Equation (10). The real square root is zero for negative arguments. -/
theorem main_integral (hu : 0 < u) (hZ : 0 ≤ Z) (hh : 0 < h) :
    (∫ s in (0 : ℝ)..u * Z, 6 * s / π *
      (2 * u * s * √(1 - (h * s / u) ^ 2 / 4))) = main u Z h := by
  have e (s : ℝ) : 6 * s / π * (2 * u * s * √(1 - (h * s / u) ^ 2 / 4)) =
      (6 * u ^ 3 / h ^ 2) * density (h / u * s) := by
    rw [div_mul_eq_mul_div]
    unfold density
    field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left density (div_pos hh hu).ne',
    mul_zero, show h / u * (u * Z) = h * Z by field_simp, smul_eq_mul,
    ← F_eq_integral (mul_nonneg hh.le hZ), main]
  field_simp

theorem error_integral (u Z Δ ε : ℝ) :
    (∫ s in (0 : ℝ)..u * Z, 6 * s / π * (Δ + (2 * u * s + Δ) * ε)) = error u Z Δ ε := by
  have e (s : ℝ) : 6 * s / π * (Δ + (2 * u * s + Δ) * ε) =
      6 * s / π * 1 * (ε * (2 * (u * s) + Δ) + Δ) := by ring
  simp_rw [e]
  rw [SignFiberIntegrate.error_integral, SignFiberIntegrate.cost, error]
  ring

theorem row_integrable (hu : 0 < u) (hZ : 0 ≤ Z)
    (hP : Measurable P) (hb : ∀ s, 0 < s → s ≤ u * Z → P s ∈ Set.Icc (0:ℝ) 1) :
    IntervalIntegrable (fun s => 6 * s / π * P s) volume 0 (u * Z) := by
  have hi := (show Continuous (fun s : ℝ => 6 * s / π) by fun_prop).intervalIntegrable
    0 (u * Z) (μ := volume)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (mul_nonneg hu.le hZ)] at hi ⊢
  have hm : Measurable (fun s => 6 * s / π * P s) := by fun_prop
  refine Integrable.mono' hi hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨hn,h₁⟩ := hb s hs.1 hs.2
  have hp : 0 ≤ 6 * s / π := div_nonneg (mul_nonneg (by norm_num) hs.1.le) pi_pos.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp hn)]
  exact mul_le_of_le_one_right hp h₁

/-- Integrate the lower test capped at one and the upper test at τ−η.
The comparison for P is the only input from the discrete vertical calculation. -/
theorem sandwich (hu : 0 < u) (hZ : 0 ≤ Z) (hη : 0 ≤ η) (hτη : η < τ)
    (hP : Measurable P) (hb : ∀ s, 0 < s → s ≤ u * Z → P s ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ s, 0 < s → s ≤ u * Z →
      2*u*s*√(1 - (min 1 (τ+η)*s/u)^2/4) - (Δ + (2*u*s+Δ)*ε) ≤ P s ∧
      P s ≤ 2*u*s*√(1 - ((τ-η)*s/u)^2/4) + (Δ + (2*u*s+Δ)*ε)) :
    main u Z (min 1 (τ+η)) - error u Z Δ ε ≤ row u Z P ∧
      row u Z P ≤ main u Z (τ-η) + error u Z Δ ε := by
  have hp := row_integrable hu hZ hP hb
  have hlo : 0 < min 1 (τ+η) := lt_min zero_lt_one (by linarith)
  have hup := sub_pos.mpr hτη
  have hg (b : ℝ) := (show Continuous (fun s : ℝ =>
      6*s/π * (2*u*s*√(1 - (b*s/u)^2/4))) by fun_prop).intervalIntegrable
    0 (u * Z) (μ := volume)
  have he := (show Continuous (fun s : ℝ => 6*s/π * (Δ + (2*u*s+Δ)*ε))
    by fun_prop).intervalIntegrable 0 (u * Z) (μ := volume)
  have hz := mul_nonneg hu.le hZ
  unfold row
  rw [← main_integral hu hZ hlo, ← main_integral hu hZ hup, ← error_integral,
    ← intervalIntegral.integral_sub (hg _) he, ← intervalIntegral.integral_add (hg _) he]
  constructor
  · refine intervalIntegral.integral_mono_on_of_le_Ioo hz ((hg _).sub he) hp ?_
    intro s hs
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h s hs.1 hs.2.le).1
      (div_nonneg (mul_nonneg (by norm_num) hs.1.le) pi_pos.le)
  · refine intervalIntegral.integral_mono_on_of_le_Ioo hz hp ((hg _).add he) ?_
    intro s hs
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h s hs.1 hs.2.le).2
      (div_nonneg (mul_nonneg (by norm_num) hs.1.le) pi_pos.le)

private theorem inverse_cube {x y : ℝ} (hx : 1/4 ≤ x) (hxy : x ≤ y) :
    1 / x ^ 3 - 1 / y ^ 3 ≤ 768 * (y-x) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hu : 1 / x ≤ 4 := (div_le_iff₀ hx').mpr (by linarith)
  have hv : 1 / y ≤ 4 := (div_le_iff₀ hy').mpr (by linarith)
  have hd : 1 / x - 1 / y ≤ 16 * (y-x) := by
    have h : 1 / x * (1 / y) ≤ 16 :=
      (mul_le_mul hu hv (by positivity) (by norm_num)).trans (by norm_num)
    apply le_trans _ (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxy))
    exact le_of_eq (by field_simp)
  have hb : (1/x)^2 + 1/x * (1/y) + (1/y)^2 ≤ 48 := by
    nlinarith [mul_le_mul hu hv (by positivity) (by norm_num),
      pow_le_pow_left₀ (by positivity) hu 2, pow_le_pow_left₀ (by positivity) hv 2]
  calc
    _ = (1 / x - 1 / y) * ((1/x)^2 + 1/x * (1/y) + (1/y)^2) := by ring
    _ ≤ 16 * (y-x) * 48 :=
      mul_le_mul hd hb (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy))
    _ = _ := by ring

/-- A one-sided threshold comparison uniform in the length cutoff. -/
theorem main_change {x y : ℝ} (u : ℝ) (hZ : 0 ≤ Z) (hx : 1/4 ≤ x) (hxy : x ≤ y) :
    main u Z x - main u Z y ≤ 4608 * u ^ 4 * (y-x) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := hx'.trans_le hxy
  have hf : F (x*Z) ≤ F (y*Z) := by
    have h := (SignFiberDyadicSeries.cubic_F (x*Z) (mul_nonneg hx'.le hZ)
      (y/x) ((one_le_div hx').mpr hxy)).1
    rwa [show y / x * (x * Z) = y * Z by field_simp] at h
  have hb := (SignFiberDyadicSeries.bounded_F (x*Z) (mul_nonneg hx'.le hZ)).2
  have hd : 0 ≤ 1 / x ^ 3 - 1 / y ^ 3 :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx'.le hxy _))
  calc
    _ ≤ 6 * u ^ 4 / x ^ 3 * F (x*Z) - 6 * u ^ 4 / y ^ 3 * F (x*Z) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hf (by positivity)) _
    _ = 6 * u ^ 4 * ((1 / x ^ 3 - 1 / y ^ 3) * F (x*Z)) := by ring
    _ ≤ 6 * u ^ 4 * (768 * (y-x)) := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right hd hb).trans (inverse_cube hx hxy)) (by positivity)
    _ = _ := by ring

/-- Return both perturbed gates to the target. No loss in the constant
depends on the position of a possible shape cutoff. -/
theorem estimate (hu : 0 < u) (hZ : 0 ≤ Z) (hτ : 1/2 ≤ τ) (hτ' : τ ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hP : Measurable P)
    (hb : ∀ s, 0 < s → s ≤ u * Z → P s ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ s, 0 < s → s ≤ u * Z →
      2*u*s*√(1 - (min 1 (τ+η)*s/u)^2/4) - (Δ + (2*u*s+Δ)*ε) ≤ P s ∧
      P s ≤ 2*u*s*√(1 - ((τ-η)*s/u)^2/4) + (Δ + (2*u*s+Δ)*ε)) :
    |row u Z P - main u Z τ| ≤ error u Z Δ ε + 4608 * u ^ 4 * η := by
  obtain ⟨h₁,h₂⟩ := sandwich hu hZ hη (by linarith : η < τ) hP hb h
  have h₃ := main_change u hZ (by linarith : 1/4 ≤ τ-η) (sub_le_self τ hη)
  have h₄ := main_change u hZ (by linarith : 1/4 ≤ τ) (le_min hτ' (le_add_of_nonneg_right hη))
  have h₅ := mul_le_mul_of_nonneg_left
    (show min 1 (τ+η) - τ ≤ η by linarith [min_le_right (1:ℝ) (τ+η)])
    (show 0 ≤ 4608 * u ^ 4 by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- At the fixed cutoff four the target profile is already saturated.
The lower comparison is still valid when the upper gate is capped at one. -/
theorem four (hu : 0 < u) (hτ : 1/2 ≤ τ) (hτ' : τ ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hP : Measurable P)
    (hb : ∀ s, 0 < s → s ≤ u * 4 → P s ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ s, 0 < s → s ≤ u * 4 →
      2*u*s*√(1 - (min 1 (τ+η)*s/u)^2/4) - (Δ + (2*u*s+Δ)*ε) ≤ P s ∧
      P s ≤ 2*u*s*√(1 - ((τ-η)*s/u)^2/4) + (Δ + (2*u*s+Δ)*ε)) :
    |row u 4 P - 6 * u ^ 4 / τ ^ 3| ≤ error u 4 Δ ε + 4608 * u ^ 4 * η := by
  have he := estimate hu (show (0:ℝ) ≤ 4 by norm_num) hτ hτ' hη hη' hP hb h
  rwa [main, F_of_two_le (by linarith : 2 ≤ τ*4), mul_one] at he

/-- With both z ≤ 4 and τ z ≤ a the very same error works for all a ≥ 0.
The comparison hypotheses are only required through z = 4. -/
theorem four_cut (hu : 0 < u) (hτ : 1/2 ≤ τ) (hτ' : τ ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hP : Measurable P)
    (hb : ∀ s, 0 < s → s ≤ u * 4 → P s ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ s, 0 < s → s ≤ u * 4 →
      2*u*s*√(1 - (min 1 (τ+η)*s/u)^2/4) - (Δ + (2*u*s+Δ)*ε) ≤ P s ∧
      P s ≤ 2*u*s*√(1 - ((τ-η)*s/u)^2/4) + (Δ + (2*u*s+Δ)*ε))
    (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε) {a : ℝ} (ha : 0 ≤ a) :
    |row u (min 4 (a/τ)) P - 6 * u ^ 4 / τ ^ 3 * F a| ≤
      error u 4 Δ ε + 4608 * u ^ 4 * η := by
  have ht : 0 < τ := by linarith
  have hZ : 0 ≤ min 4 (a/τ) := le_min (by norm_num) (div_nonneg ha ht.le)
  have hZ' : min 4 (a/τ) ≤ 4 := min_le_left _ _
  have hcut := mul_le_mul_of_nonneg_left hZ' hu.le
  have he := estimate hu hZ hτ hτ' hη hη' hP
    (fun s hs hs' => hb s hs (hs'.trans hcut)) (fun s hs hs' => h s hs (hs'.trans hcut))
  have hf : F (τ * min 4 (a/τ)) = F a := by
    rcases le_total (a/τ) 4 with h₁|h₁
    · rw [min_eq_right h₁, mul_div_cancel₀ _ ht.ne']
    · have h₂ := (le_div_iff₀' ht).mp h₁
      rw [min_eq_left h₁, F_of_two_le (by linarith : 2 ≤ τ*4),
        F_of_two_le (by linarith : 2 ≤ a)]
  rw [main, hf] at he
  refine he.trans ?_
  unfold error
  gcongr

end
end GrossCrossings.Directional.SignFiberGateIntegral
