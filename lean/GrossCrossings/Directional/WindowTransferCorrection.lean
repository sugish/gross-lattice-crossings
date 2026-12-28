import GrossCrossings.Directional.WindowTransfer
import GrossCrossings.Directional.ThreeShrinking
import GrossCrossings.Directional.ThreePlaneCount

/-!
# Resolving the second-minimum correction against the arithmetic sample

This transfer concerns an additive discrepancy small relative to a vanishing
difference of two order-one quantities. A relative estimate for the last
minimum alone would be insufficient.
-/

noncomputable section

namespace GrossCrossings.Directional.WindowTransfer

open MeasureTheory Real Filter
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

/-- The change of the probability of seeing a plane costs at most
the increase in the expected number of planes, even with multiplicities. -/
theorem shell {N M : Y → ℕ} (hN : Measurable N) (hM : Measurable M)
    (hi : Integrable (fun y => (N y : ℝ)) μ) (hj : Integrable (fun y => (M y : ℝ)) μ)
    (hle : N ≤ M) :
    μ.real {y | 1 ≤ M y} - μ.real {y | 1 ≤ N y} ≤
      (∫ y, (M y : ℝ) ∂μ) - (∫ y, (N y : ℝ) ∂μ) := by
  obtain ⟨ni, ne⟩ := ThreePlaneCount.excess hN hi
  obtain ⟨mi, me⟩ := ThreePlaneCount.excess hM hj
  have he : (∫ y, ((N y - 1 : ℕ) : ℝ) ∂μ) ≤ (∫ y, ((M y - 1 : ℕ) : ℝ) ∂μ) := by
    refine integral_mono ni mi ?_
    intro y
    exact Nat.cast_le.mpr (Nat.sub_le_sub_right (hle y) 1)
  rw [ne, me] at he
  linarith

variable {A C δ d J κ p α : ℝ}

/-- A two-sided cumulative comparison and the three plane means.
The reference test can straddle the unit radius. -/
structure Displaced (μ : Measure Y) (δ J A C : ℝ) (N : Y → ℕ) : Prop where
  measurable : Measurable N
  integral : Integrable (fun y => (N y : ℝ)) μ
  mean : (∫ y, (N y : ℝ) ∂μ) = J
  shifts : ∃ L U : Y → ℕ,
    Measurable L ∧ Measurable U ∧
    Integrable (fun y => (L y : ℝ)) μ ∧ Integrable (fun y => (U y : ℝ)) μ ∧
    L ≤ N ∧ N ≤ U ∧
    (∫ y, (L y : ℝ) ∂μ) = exp (-(6 * δ)) * J ∧
    (∫ y, (U y : ℝ) ∂μ) = exp (6 * δ) * J ∧
    μ.real {y | 1 ≤ L y} - C * δ ≤ A ∧
    A ≤ μ.real {y | 1 ≤ U y} + C * δ

theorem cumulative {N : Y → ℕ} (hd : 0 < δ) (hs : δ ≤ 1/10)
    (hJ : 0 ≤ J) (hJ' : J ≤ 1) (h : Displaced μ δ J A C N) :
    |μ.real {y | 1 ≤ N y} - A| ≤ (15 + C) * δ := by
  obtain ⟨L,U,mL,mU,iL,iU,hL,hU,el,eu,al,au⟩ := h.shifts
  have hlo := shell mL h.measurable iL h.integral hL
  have hhi := shell h.measurable mU h.integral iU hU
  rw [h.mean, el] at hlo
  rw [eu, h.mean] at hhi
  have ht := mul_le_mul_of_nonneg_left hJ' hd.le
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(6 * δ))) hJ
  have hu := mul_le_mul_of_nonneg_right (ThreeShrinking.exp_upper hd hs) hJ
  rw [abs_le]
  constructor <;> linarith

/-- Width used for the cumulative distribution with the height cutoff. -/
def rho (d κ p : ℝ) := ThreeShrinking.eta d κ p ^ ThreeShrinking.rate d

variable {ι : Type*} {P H : ι → ℝ} {l : Filter ι}

theorem rho_pos (d κ : ℝ) (hp : 1 ≤ p) : 0 < rho d κ p :=
  Real.rpow_pos_of_pos (ThreeShrinking.eta_pos hp) _

theorem rho_zero (hd : 0 ≤ d) (hk : 0 < κ) (hp : Tendsto P l atTop) :
    Tendsto (fun i => rho d κ (P i)) l (𝓝 0) := by
  have hg : 0 < 2 * κ / (d + 1) := by positivity
  have ht : Tendsto (fun i => ThreeShrinking.eta d κ (P i)) l (𝓝 0) := by
    refine ((ThreeShrinking.log_two_mul_div_rpow hg).comp hp).congr' ?_
    filter_upwards [hp.eventually_ge_atTop 1] with i hi
    have hi' := zero_le_one.trans hi
    rw [ThreeShrinking.eta, show -2 * κ / (d + 1) = -(2 * κ / (d + 1)) by ring,
      Real.rpow_neg hi', Function.comp_apply, div_eq_mul_inv, mul_comm]
  have hr := ThreeShrinking.rate_pos hd
  simpa only [rho, Real.zero_rpow hr.ne'] using ht.rpow_const (.inr hr.le)

theorem correction_range (hd : 0 ≤ d) (hp : Tendsto P l atTop)
    (ha : α < 4 * κ / (7 * (3 * d + 1))) :
    Tendsto (fun i => rho d κ (P i) / mass (P i ^ (-α))) l (𝓝 0) := by
  let r := ThreeShrinking.rate d
  have hr : 0 < r := ThreeShrinking.rate_pos hd
  let e := 2 * κ / (d + 1) - (7/2) * α / r
  have he : 0 < e := by
    unfold e r ThreeShrinking.rate
    rw [lt_div_iff₀ (by positivity)] at ha
    field_simp
    linarith
  have ht := (ThreeShrinking.log_two_mul_div_rpow he).comp hp
  have hz := ht.rpow_const (.inr hr.le)
  rw [Real.zero_rpow hr.ne'] at hz
  refine hz.congr' ?_
  filter_upwards [hp.eventually_ge_atTop 1] with i hi
  have hpi := zero_lt_one.trans_le hi
  have hl : 0 ≤ log (2 * P i) := Real.log_nonneg (by linarith)
  dsimp only [Function.comp_apply, rho, mass, ThreeShrinking.eta]
  rw [Real.div_rpow hl (by positivity), ← Real.rpow_mul hpi.le,
    Real.mul_rpow (by positivity) hl, ← Real.rpow_mul hpi.le, ← Real.rpow_mul hpi.le,
    mul_div_right_comm, ← Real.rpow_sub hpi]
  rw [div_eq_mul_inv, ← Real.rpow_neg hpi.le]
  rw [show -(e * r) = -2 * κ / (d + 1) * ThreeShrinking.rate d - -α * (7/2) by
    unfold e
    rw [sub_mul, div_mul_cancel₀ _ hr.ne']
    unfold r
    ring, mul_comm]

/-- At full rank the three short lines give three planes. Elsewhere at
most one plane contributes. The pointwise input may exclude a null set. -/
theorem count_correction {N : Y → ℕ} {S : Set Y} (hs : MeasurableSet S)
    (hn : Measurable N) (hi : Integrable (fun y => (N y : ℝ)) μ)
    (hc : ∀ᵐ y ∂μ, (y ∈ S → N y = 3) ∧ (y ∉ S → N y ≤ 1)) :
    (∫ y, (N y : ℝ) ∂μ) - μ.real {y | 1 ≤ N y} = 2 * μ.real S := by
  rw [← (ThreePlaneCount.excess hn hi).2]
  have he : (fun y => ((N y - 1 : ℕ) : ℝ)) =ᵐ[μ] S.indicator (fun _ => (2 : ℝ)) := by
    filter_upwards [hc] with y hy
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h, hy.1 h]
      norm_num
    · rw [Set.indicator_of_notMem h, Nat.sub_eq_zero_of_le (hy.2 h)]
      simp
  rw [integral_congr_ae he, integral_indicator_const _ hs, smul_eq_mul, mul_comm]

/-- Transfer of the signed second-minimum correction for the power
range in (7). A is the arithmetic second-minimum probability, J is the
unrestricted Haar plane mean, S is the Haar last-minimum event. -/
theorem second_minimum {A J : ι → ℝ} {N : ι → Y → ℕ} {S : ι → Set Y} {c : ℝ}
    (hd : 0 ≤ d) (hk : 0 < κ) (hp : Tendsto P l atTop)
    (ha : α < 4 * κ / (7 * (3 * d + 1)))
    (ht : Tendsto (fun i => μ.real (S i) / mass (P i ^ (-α))) l (𝓝 c))
    (hinput : ∀ᶠ i in l, 0 ≤ J i ∧ J i ≤ 1 ∧
      Displaced μ (rho d κ (P i)) (J i) (A i) C (N i) ∧ MeasurableSet (S i) ∧
      ∀ᵐ y ∂μ, (y ∈ S i → N i y = 3) ∧ (y ∉ S i → N i y ≤ 1)) :
    Tendsto (fun i => (J i - A i) / mass (P i ^ (-α))) l (𝓝 (2 * c)) := by
  refine correction_limit (M := fun i => μ.real {y | 1 ≤ N i y}) ?_ ht ?_
  · filter_upwards [hinput] with i hi
    obtain ⟨_,_,hc,hs,hcount⟩ := hi
    rw [← hc.mean]
    exact count_correction hs hc.measurable hc.integral hcount
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (g := fun i => (15 + C) * (rho d κ (P i) / mass (P i ^ (-α)))) ?_ ?_
  · have hs := (rho_zero hd hk hp).eventually_le_const (by norm_num : (0:ℝ) < 1/10)
    filter_upwards [hp.eventually_ge_atTop 1, hs, hinput] with i pi si hi
    have hpi := zero_lt_one.trans_le pi
    have hm : 0 < mass (P i ^ (-α)) := by unfold mass; positivity
    rw [abs_div, abs_of_pos hm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (cumulative (rho_pos d κ pi) si hi.1 hi.2.1 hi.2.2.1) hm.le
  · simpa only [mul_zero] using (correction_range hd hp ha).const_mul (15 + C)

end GrossCrossings.Directional.WindowTransfer
