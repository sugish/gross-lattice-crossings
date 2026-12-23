import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancing the comparison error for the first two minima

This file isolates the scalar step from (5) to (6) of the transfer note.
The input is a two-sided comparison against the displaced Haar main terms,
with a fixed error constant. No arithmetic equidistribution or geometric
formula is assumed outside the hypotheses of the relevant theorems.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreeShrinking

open Real Filter
open scoped Topology

def loss (d : ℝ) : ℝ := 2 * d / (d + 1)

def rate (d : ℝ) : ℝ := (d + 1) / (3 * d + 1)

def width (d η J : ℝ) : ℝ := (η / J) ^ rate d

def eta (d κ p : ℝ) : ℝ := p ^ (-2 * κ / (d + 1)) * log (2 * p)

def height (d κ p δ : ℝ) : ℝ := (p ^ κ * δ ^ d) ^ (1 / (d + 1) : ℝ)

/-- Displaced Haar estimates and the scalar error from the comparison lemma. -/
def Sandwich (d C η J ν δ : ℝ) : Prop :=
  exp (-(6 * δ)) * J - C * (η * δ ^ (-loss d)) ≤ ν ∧
    ν ≤ exp (6 * δ) * J + C * (η * δ ^ (-loss d))

variable {d C κ p δ η J ν : ℝ}

theorem rate_pos (hd : 0 ≤ d) : 0 < rate d := by
  unfold rate
  positivity

theorem rate_balance (hd : 0 ≤ d) : rate d * (1 + loss d) = 1 := by
  unfold rate loss
  field_simp
  ring

theorem width_pos (hη : 0 < η) (hJ : 0 < J) : 0 < width d η J := by
  unfold width
  positivity

theorem balance (hd : 0 ≤ d) (hη : 0 < η) (hJ : 0 < J) :
    η * (width d η J) ^ (-loss d) = J * width d η J := by
  have hw : (width d η J) ^ (1 + loss d) = η / J := by
    unfold width
    rw [← Real.rpow_mul (div_pos hη hJ).le, rate_balance hd, Real.rpow_one]
  have hpos : 0 < width d η J := width_pos hη hJ
  calc
    _ = J * ((η / J) * (width d η J) ^ (-loss d)) := by field_simp
    _ = _ := by
      rw [← hw, ← Real.rpow_add hpos, add_neg_cancel_right, Real.rpow_one]

theorem exp_upper (hδ : 0 < δ) (hs : δ ≤ 1 / 10) : exp (6 * δ) ≤ 1 + 15 * δ := by
  have hu : (1 - 6 * δ) * exp (6 * δ) ≤ 1 := by
    rw [← le_div_iff₀ (exp_pos _), one_div, ← exp_neg]
    linarith [Real.add_one_le_exp (-(6 * δ))]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - 6 * δ by linarith)
  exact hu.trans (by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hs)])

/-- Finite, relative form of (6), retaining the comparison constant. -/
theorem relative_bound (hd : 0 ≤ d) (hη : 0 < η) (hJ : 0 < J)
    (hs : width d η J ≤ 1 / 10) (hsw : Sandwich d C η J ν (width d η J)) :
    |ν / J - 1| ≤ (15 + C) * width d η J := by
  have hw : 0 < width d η J := width_pos hη hJ
  unfold Sandwich at hsw
  rw [balance hd hη hJ] at hsw
  have hu := mul_le_mul_of_nonneg_right (exp_upper hw hs) hJ.le
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(6 * width d η J))) hJ.le
  have hp := mul_pos hw hJ
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hJ, div_le_iff₀ hJ]
  constructor <;> linarith

theorem eta_pos (hp : 1 ≤ p) : 0 < eta d κ p := by
  have hp' : 0 < p := by linarith
  exact mul_pos (Real.rpow_pos_of_pos hp' _) (log_pos (by linarith))

/-- The square of the cutoff cancels the full scalar error, including
the logarithmic factor. -/
theorem height_balance (hp : 0 < p) (hδ : 0 < δ) :
    (height d κ p δ) ^ 2 * (eta d κ p * δ ^ (-loss d)) = log (2 * p) := by
  have he : (height d κ p δ) ^ 2 =
      p ^ (2 * κ / (d + 1)) * δ ^ loss d := by
    unfold height loss
    rw [← Real.rpow_mul_natCast (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hp.le, ← Real.rpow_mul hδ.le]
    norm_num
    ring_nf
  rw [he, eta, show -2 * κ / (d + 1) = -(2 * κ / (d + 1)) by ring,
    Real.rpow_neg hp.le, Real.rpow_neg hδ.le]
  have hu : 0 < p ^ (2 * κ / (d + 1)) := by positivity
  have hv : 0 < δ ^ loss d := by positivity
  field_simp

variable {ι : Type*} {l : Filter ι} {P M A : ι → ℝ}

theorem width_tendsto (hd : 0 ≤ d)
    (hr : Tendsto (fun i => eta d κ (P i) / M i) l (𝓝 0)) :
    Tendsto (fun i => width d (eta d κ (P i)) (M i)) l (𝓝 0) := by
  simpa only [width, Real.zero_rpow (rate_pos hd).ne'] using
    hr.rpow_const (.inr (rate_pos hd).le)

/-- Uniform in any varying main term in (0,1]. The range condition
on the cutoff is a conclusion, not a separate asymptotic hypothesis. -/
theorem height_tendsto (hd : 0 ≤ d) (hp : Tendsto P l atTop)
    (hM : ∀ᶠ i in l, 0 < M i ∧ M i ≤ 1)
    (hr : Tendsto (fun i => eta d κ (P i) / M i) l (𝓝 0)) :
    Tendsto (fun i => height d κ (P i) (width d (eta d κ (P i)) (M i))) l atTop := by
  have hlog : Tendsto (fun i => log (2 * P i)) l atTop :=
    Real.tendsto_log_atTop.comp (hp.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hp.eventually_ge_atTop 1, hM, hlog.eventually_ge_atTop (b ^ 2),
    (width_tendsto hd hr).eventually_le_const zero_lt_one] with i hi hmi hbi hw
  have hη : 0 < eta d κ (P i) := eta_pos hi
  have hw' : 0 < width d (eta d κ (P i)) (M i) := width_pos hη hmi.1
  have hpi : 0 < P i := zero_lt_one.trans_le hi
  have hh := height_balance (d := d) (κ := κ) hpi hw'
  rw [balance hd hη hmi.1] at hh
  have hprod : M i * width d (eta d κ (P i)) (M i) ≤ 1 :=
    mul_le_one₀ hmi.2 hw'.le hw
  have hpos : 0 < height d κ (P i) (width d (eta d κ (P i)) (M i)) := by
    unfold height
    positivity
  have hs := mul_le_mul_of_nonneg_left hprod
    (sq_nonneg (height d κ (P i) (width d (eta d κ (P i)) (M i))))
  rw [hh, mul_one] at hs
  nlinarith

theorem cutoff_base_tendsto (hd : 0 ≤ d) (hp : Tendsto P l atTop)
    (hM : ∀ᶠ i in l, 0 < M i ∧ M i ≤ 1)
    (hr : Tendsto (fun i => eta d κ (P i) / M i) l (𝓝 0)) :
    Tendsto (fun i => P i ^ κ * width d (eta d κ (P i)) (M i) ^ d) l atTop := by
  have hd' : 0 < d + 1 := by positivity
  refine ((tendsto_rpow_atTop hd').comp (height_tendsto hd hp hM hr)).congr' ?_
  filter_upwards [hp.eventually_ge_atTop 1, hM] with i hi hmi
  have hpi : 0 < P i := zero_lt_one.trans_le hi
  have hw : 0 < width d (eta d κ (P i)) (M i) := width_pos (eta_pos hi) hmi.1
  dsimp only [Function.comp_apply, height]
  rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hd'.ne', Real.rpow_one]

/-- The comparison must hold throughout the admissible range, with the
same constant for both sides and all thresholds. -/
def Comparison (d κ C p J ν : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 10 → 2 ≤ height d κ p δ →
    Sandwich d C (eta d κ p) J ν δ

theorem eventually_relative_bound (hd : 0 ≤ d) (hp : Tendsto P l atTop)
    (hM : ∀ᶠ i in l, 0 < M i ∧ M i ≤ 1)
    (hr : Tendsto (fun i => eta d κ (P i) / M i) l (𝓝 0))
    (hc : ∀ᶠ i in l, Comparison d κ C (P i) (M i) (A i)) :
    ∀ᶠ i in l, |A i / M i - 1| ≤ (15 + C) * (eta d κ (P i) / M i) ^ rate d := by
  filter_upwards [hp.eventually_ge_atTop 1, hM, hc,
    (height_tendsto hd hp hM hr).eventually_ge_atTop 2,
    (width_tendsto hd hr).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 10)]
    with i hi hmi hci hheight hw
  exact relative_bound hd (eta_pos hi) hmi.1 hw
    (hci _ (width_pos (eta_pos hi) hmi.1) hw hheight)

theorem relative_tendsto (hd : 0 ≤ d) (hp : Tendsto P l atTop)
    (hM : ∀ᶠ i in l, 0 < M i ∧ M i ≤ 1)
    (hr : Tendsto (fun i => eta d κ (P i) / M i) l (𝓝 0))
    (hc : ∀ᶠ i in l, Comparison d κ C (P i) (M i) (A i)) :
    Tendsto (fun i => A i / M i) l (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (eventually_relative_bound hd hp hM hr hc) ?_
  simpa only [width, mul_zero] using (width_tendsto hd hr).const_mul (15 + C)

/-! ## Moving power thresholds

Here z is the normalizing constant ζ(3). Only z ≥ 1 is needed.
-/

def joint (z a b : ℝ) : ℝ := a ^ 4 * (3 * b ^ 2 - 2 * a ^ 2) / (2 * z)

def moving (z α β p : ℝ) : ℝ := joint z (p ^ (-α)) (p ^ (-β))

variable {z a b α β : ℝ}

theorem joint_bounds (hz : 1 ≤ z) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    a ^ 4 * b ^ 2 / (2 * z) ≤ joint z a b ∧ joint z a b ≤ 1 := by
  have hz' : 0 < 2 * z := by linarith
  have hb' : 0 ≤ b := ha.le.trans hab
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hab2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  unfold joint
  constructor
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hz'.le
  · rw [div_le_iff₀ hz', one_mul]
    have hm := mul_le_mul_of_nonneg_left hb2 (show 0 ≤ a ^ 4 by positivity)
    have hpoly : 0 ≤ (1 - a ^ 2) ^ 2 * (1 + 2 * a ^ 2) := by positivity
    nlinarith

theorem moving_thresholds (hp : 1 ≤ p) (hab : β ≤ α) (hb : 0 ≤ β) :
    0 < p ^ (-α) ∧ p ^ (-α) ≤ p ^ (-β) ∧ p ^ (-β) ≤ 1 ∧
      p ^ (-α) * (p ^ (-β)) ^ 2 ≤ 1 := by
  have hp' : 0 < p := by linarith
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hab)
  have h₂ := Real.rpow_le_one_of_one_le_of_nonpos hp (neg_nonpos.mpr hb)
  exact ⟨by positivity, h₁, h₂, mul_le_one₀ (h₁.trans h₂) (by positivity)
    (pow_le_one₀ (by positivity) h₂)⟩

theorem moving_product (hp' : 0 < p) (α β : ℝ) :
    (p ^ (-α)) ^ 4 * (p ^ (-β)) ^ 2 = p ^ (-(4 * α + 2 * β)) := by
  rw [← Real.rpow_mul_natCast hp'.le, ← Real.rpow_mul_natCast hp'.le,
    ← Real.rpow_add hp']
  norm_num
  ring_nf

theorem moving_bounds (hp : 1 ≤ p) (hz : 1 ≤ z) (hab : β ≤ α) (hb : 0 ≤ β) :
    p ^ (-(4 * α + 2 * β)) / (2 * z) ≤ moving z α β p ∧ moving z α β p ≤ 1 := by
  obtain ⟨ha, hab', hb', _⟩ := moving_thresholds hp hab hb
  have hp' : 0 < p := by linarith
  have hj := joint_bounds hz ha hab' hb'
  rw [moving_product hp' α β] at hj
  exact hj

theorem log_two_mul_div_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ => log (2 * x) / x ^ r) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℝ => log 2 / x ^ r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      (tendsto_rpow_atTop hr).inv_tendsto_atTop.const_mul (log 2)
  have h₂ := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have h := h₁.add h₂
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [log_mul (by norm_num) hx.ne', add_div]

theorem moving_ratio_bound (hp : 1 ≤ p) (hz : 1 ≤ z) (hab : β ≤ α) (hb : 0 ≤ β) :
    eta d κ p / moving z α β p ≤
      2 * z * (log (2 * p) / p ^ (2 * κ / (d + 1) - (4 * α + 2 * β))) := by
  have hp' : 0 < p := by linarith
  have hz' : 0 < z := by linarith
  have hm := (moving_bounds hp hz hab hb).1
  refine (div_le_div_of_nonneg_left (eta_pos hp).le (by positivity) hm).trans_eq ?_
  rw [eta, show -2 * κ / (d + 1) = -(2 * κ / (d + 1)) by ring,
    Real.rpow_sub hp', Real.rpow_neg hp'.le, Real.rpow_neg hp'.le]
  field_simp

theorem moving_range (hp : Tendsto P l atTop)
    (hz : 1 ≤ z) (hab : β ≤ α) (hb : 0 ≤ β) :
    ∀ᶠ i in l, 0 < moving z α β (P i) ∧ moving z α β (P i) ≤ 1 := by
  filter_upwards [hp.eventually_ge_atTop 1] with i hi
  have hpi : 0 < P i := zero_lt_one.trans_le hi
  have hz' : 0 < z := zero_lt_one.trans_le hz
  obtain ⟨hl, hu⟩ := moving_bounds hi hz hab hb
  exact ⟨lt_of_lt_of_le (by positivity) hl, hu⟩

theorem moving_ratio_tendsto (hp : Tendsto P l atTop)
    (hz : 1 ≤ z) (hab : β ≤ α) (hb : 0 ≤ β)
    (hmargin : 2 * α + β < κ / (d + 1)) :
    Tendsto (fun i => eta d κ (P i) / moving z α β (P i)) l (𝓝 0) := by
  have hr : 0 < 2 * κ / (d + 1) - (4 * α + 2 * β) := by
    rw [mul_div_assoc]
    linarith
  refine squeeze_zero' ?_ ?_
    (show Tendsto (fun i => 2 * z * (log (2 * P i) /
      P i ^ (2 * κ / (d + 1) - (4 * α + 2 * β)))) l (𝓝 0) from ?_)
  · filter_upwards [hp.eventually_ge_atTop 1, moving_range hp hz hab hb] with i hi hmi
    exact div_nonneg (eta_pos hi).le hmi.1.le
  · filter_upwards [hp.eventually_ge_atTop 1] with i hi
    exact moving_ratio_bound hi hz hab hb
  · simpa only [mul_zero, Function.comp_def] using
      ((log_two_mul_div_rpow hr).comp hp).const_mul (2 * z)

/-- The power-threshold specialization of (6). Its only measure-theoretic
input is the uniform comparison for the stated joint main term. -/
theorem moving_relative_bound (hd : 0 ≤ d) (hp : Tendsto P l atTop)
    (hz : 1 ≤ z) (hab : β ≤ α) (hb : 0 ≤ β)
    (hmargin : 2 * α + β < κ / (d + 1))
    (hc : ∀ᶠ i in l, Comparison d κ C (P i) (moving z α β (P i)) (A i)) :
    ∀ᶠ i in l, |A i / moving z α β (P i) - 1| ≤
      (15 + C) * (eta d κ (P i) / moving z α β (P i)) ^ rate d :=
  eventually_relative_bound hd hp (moving_range hp hz hab hb)
    (moving_ratio_tendsto hp hz hab hb hmargin) hc

theorem moving_relative_tendsto (hd : 0 ≤ d) (hp : Tendsto P l atTop)
    (hz : 1 ≤ z) (hab : β ≤ α) (hb : 0 ≤ β)
    (hmargin : 2 * α + β < κ / (d + 1))
    (hc : ∀ᶠ i in l, Comparison d κ C (P i) (moving z α β (P i)) (A i)) :
    Tendsto (fun i => A i / moving z α β (P i)) l (𝓝 1) :=
  relative_tendsto hd hp (moving_range hp hz hab hb)
    (moving_ratio_tendsto hp hz hab hb hmargin) hc

/-- At and beyond the boundary, the chosen *error-to-main-term parameter*
diverges. This does not assert that the actual relative error diverges. -/
theorem moving_ratio_atTop (hp : Tendsto P l atTop)
    (hz : 1 ≤ z) (hab : β ≤ α) (hb : 0 ≤ β)
    (hmargin : κ / (d + 1) ≤ 2 * α + β) :
    Tendsto (fun i => eta d κ (P i) / moving z α β (P i)) l atTop := by
  have hlog : Tendsto (fun i => log (2 * P i)) l atTop :=
    Real.tendsto_log_atTop.comp (hp.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  refine tendsto_atTop_mono' l ?_
    (hlog.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 3))
  filter_upwards [hp.eventually_ge_atTop 1, moving_range hp hz hab hb] with i hi hmi
  have hpi : 0 < P i := zero_lt_one.trans_le hi
  have hli := log_pos (show 1 < 2 * P i by linarith)
  have hm : moving z α β (P i) ≤ 3 * P i ^ (-(4 * α + 2 * β)) := by
    rw [moving, joint, ← moving_product hpi α β, div_le_iff₀ (by linarith : 0 < 2 * z)]
    calc
      _ ≤ (P i ^ (-α)) ^ 4 * (3 * (P i ^ (-β)) ^ 2) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = 3 * ((P i ^ (-α)) ^ 4 * (P i ^ (-β)) ^ 2) := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  have he : -(4 * α + 2 * β) ≤ -2 * κ / (d + 1) := by
    rw [mul_div_assoc]
    linarith
  rw [le_div_iff₀ hmi.1]
  calc
    _ ≤ log (2 * P i) * (1 / 3) * (3 * P i ^ (-(4 * α + 2 * β))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = P i ^ (-(4 * α + 2 * β)) * log (2 * P i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hi he) hli.le

end GrossCrossings.Directional.ThreeShrinking
