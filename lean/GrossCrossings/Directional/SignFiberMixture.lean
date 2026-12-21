import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Distribution under factorial-moment weighting

For a fixed finite cutoff, `B` is the truncated moment and `D` the
total moment. The geometric integral `K` has limiting value `F`.
The estimates for the two moments and the integral are assumptions.
This file proves the normalization bound and the two limits at that
cutoff. The geometry and the passage to a law on the compactified
half-line are separate arguments.
-/

namespace GrossCrossings.Directional.SignFiberMixture

open Filter Topology

/-- Error bounds for one order, written over the reals so that the order
can be a cast of any integer greater than three. -/
structure Bounds (A F r T K B D ε : ℝ) : Prop where
  order : 3 < r
  nonneg : 0 ≤ T
  lower : F ≤ K
  upper : K ≤ F + 3 / (r - 3)
  numerator : |B - A * T * K| ≤ ε
  denominator : |D - (1 + A * T * (r / (r - 3)))| ≤ ε
  small : ε ≤ 1 / 2

variable {A F : ℝ}

/-- Normalize without any upper bound on the size of the cusp term. -/
theorem normalized_error {r T K B D ε : ℝ} (hA : 0 < A)
    (hF : F ∈ Set.Icc (0 : ℝ) 1) (h : Bounds A F r T K B D ε) :
    0 < D ∧ |B / D - A * T / (1 + A * T) * F| ≤ 4 * ε + 3 / (r - 3) := by
  let q := A * T
  let δ := 3 / (r - 3)
  let y := q / (1 + q) * F
  have hq : 0 ≤ q := mul_nonneg hA.le h.nonneg
  have hq₁ : 0 < 1 + q := by linarith
  have hr := sub_pos.mpr h.order
  have hd : 0 ≤ δ := div_nonneg (by norm_num) hr.le
  have hε := le_trans (abs_nonneg _) h.numerator
  have hy : 0 ≤ y := mul_nonneg (div_nonneg hq hq₁.le) hF.1
  have hy₁ : y ≤ 1 := by
    have hz : q / (1 + q) ≤ 1 := div_le_one_of_le₀ (by linarith) hq₁.le
    exact (mul_le_mul_of_nonneg_right hz hF.1).trans (by simpa using hF.2)
  have hyq : (1 + q) * y = q * F := by
    dsimp only [y]
    rw [← mul_assoc, mul_div_cancel₀ _ hq₁.ne']
  have hden : |D - (1 + q + q * δ)| ≤ ε := by
    have heq : r / (r - 3) = 1 + δ := by
      dsimp only [δ]
      field_simp
      ring
    simpa only [heq, mul_add, mul_one, ← add_assoc, q] using h.denominator
  have hbase : q + 1 / 2 ≤ D := by
    linarith only [(abs_le.mp hden).1, h.small, mul_nonneg hq hd]
  have hD : 0 < D := by linarith
  have hnum : |B - q * K| ≤ ε := h.numerator
  have hmul : |(D - (1 + q + q * δ)) * y| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hy]
    exact (mul_le_mul_of_nonneg_right hden hy).trans
      ((mul_le_mul_of_nonneg_left hy₁ hε).trans (mul_one _).le)
  have hfit : 2 * ε + q * δ ≤ (4 * ε + δ) * D := by
    have half : 1 / 2 ≤ D := by linarith
    have hqd : q ≤ D := by linarith
    linarith only [mul_le_mul_of_nonneg_left half hε, mul_le_mul_of_nonneg_right hqd hd]
  refine ⟨hD, ?_⟩
  change |B / D - y| ≤ 4 * ε + δ
  rw [div_sub' hD.ne', abs_div, abs_of_pos hD, div_le_iff₀ hD]
  refine le_trans ?_ hfit
  have hup : q * K ≤ q * (F + δ) := mul_le_mul_of_nonneg_left h.upper hq
  have hlo : q * F ≤ q * K := mul_le_mul_of_nonneg_left h.lower hq
  have hδy : q * δ * y ≤ q * δ := by
    simpa using mul_le_mul_of_nonneg_left hy₁ (mul_nonneg hq hd)
  rw [abs_le]
  constructor
  · linarith only [hyq, hlo, hδy, (abs_le.mp hnum).1, (abs_le.mp hmul).2]
  · linarith only [hyq, hup, mul_nonneg (mul_nonneg hq hd) hy,
      (abs_le.mp hnum).2, (abs_le.mp hmul).1]

variable {r T K B D ε : ℕ → ℝ}

private theorem transfer {z : ℝ} (hA : 0 < A) (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ᶠ n in atTop, Bounds A F (r n) (T n) (K n) (B n) (D n) (ε n))
    (hr : Tendsto r atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hz : Tendsto (fun n => A * T n / (1 + A * T n) * F) atTop (𝓝 z)) :
    Tendsto (fun n => B n / D n) atTop (𝓝 z) := by
  have h3 : Tendsto (fun n => r n - 3) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (u + 3))] with n hn
    linarith only [hn]
  have he : Tendsto (fun n => 4 * ε n + 3 / (r n - 3)) atTop (𝓝 0) := by
    simpa using (hε.const_mul 4).add ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop h3)
  have hl := hz.sub he
  have hu := hz.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [h] with n hn
    exact sub_le_comm.mp (abs_sub_le_iff.mp (normalized_error hA hF hn).2).2
  · filter_upwards [h] with n hn
    exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (normalized_error hA hF hn).2).1

/-- The finite limiting cusp weight includes the case of zero weight. -/
theorem finite_limit {τ : ℝ} (hA : 0 < A) (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ᶠ n in atTop, Bounds A F (r n) (T n) (K n) (B n) (D n) (ε n))
    (hr : Tendsto r atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hT : Tendsto T atTop (𝓝 τ)) :
    Tendsto (fun n => B n / D n) atTop (𝓝 (A * τ / (1 + A * τ) * F)) := by
  have hτ : 0 ≤ τ := ge_of_tendsto hT (h.mono fun _ hn => hn.nonneg)
  have hpos : 0 < 1 + A * τ := by positivity
  have hq := hT.const_mul A
  exact transfer hA hF h hr hε ((hq.div (hq.const_add 1) hpos.ne').mul_const F)

/-- A diverging cusp weight leaves the full continuous component. -/
theorem infinite_limit (hA : 0 < A) (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ᶠ n in atTop, Bounds A F (r n) (T n) (K n) (B n) (D n) (ε n))
    (hr : Tendsto r atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => B n / D n) atTop (𝓝 F) := by
  have hq : Tendsto (fun n => 1 + A * T n) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [(hT.const_mul_atTop hA).eventually (eventually_ge_atTop u)] with n hn
    linarith only [hn]
  have hm : Tendsto (fun n => 1 - 1 / (1 + A * T n)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hq).const_sub 1
  apply transfer hA hF h hr hε
  have hh := hm.mul_const F
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [h] with n hn
  have hpos : 0 < 1 + A * T n := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA.le hn.nonneg)
  rw [one_sub_div hpos.ne']
  ring

end GrossCrossings.Directional.SignFiberMixture
