import Mathlib

/-!
# Propagating the weighted prime error through Abel summation

The input is the discrepancy of the sum of log-prime weights from t/8.
The correction at 2 corresponds to Li defined by integration starting at 2.
The bound on the integral uses the majorant C / √t. In particular it needs
no assumed bound on an average or on the ordinary prime count.
-/

noncomputable section
namespace PartialBound

open MeasureTheory Filter Asymptotics

/-- One explicit constant, uniform in the progression if the input is uniform. -/
def K (C : ℝ) : ℝ :=
  C + (2 * C + 1 / (4 * Real.log 2)) / Real.log 2

variable {F : ℝ → ℝ} {C y : ℝ}

lemma nonneg (hF : ∀ t : ℝ, 2 ≤ t → |F t| ≤ C * Real.sqrt t * Real.log t ^ 2) :
    0 ≤ C := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra! h
  exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)))
    (pow_pos hl 2)).not_ge ((abs_nonneg _).trans (hF 2 le_rfl))

theorem integral_bound (hF : ∀ t : ℝ, 2 ≤ t → |F t| ≤ C * Real.sqrt t * Real.log t ^ 2)
    (hy : 2 ≤ y) :
    |∫ t in (2:ℝ)..y, F t / (t * Real.log t ^ 2)| ≤
      2 * C * (Real.sqrt y - Real.sqrt 2) := by
  have hi : IntervalIntegrable (fun t : ℝ => C / Real.sqrt t) volume 2 y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hy]
    exact continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun t ht => (Real.sqrt_pos.2 (by linarith [ht.1] : 0 < t)).ne')
  have hderiv : ∀ t ∈ Set.uIcc 2 y,
      HasDerivAt (fun z : ℝ => 2 * C * Real.sqrt z) (C / Real.sqrt t) t := by
    rw [Set.uIcc_of_le hy]
    intro t ht
    have hp : 0 < t := by linarith [ht.1]
    convert (Real.hasDerivAt_sqrt hp.ne').const_mul (2 * C) using 1
    have hs := Real.sqrt_pos.2 hp
    field_simp
  calc
    _ ≤ ∫ t in (2:ℝ)..y, C / Real.sqrt t := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hy
        (Eventually.of_forall fun t ht => ?_) hi
      have ht' : 0 < t := by linarith [ht.1]
      have hs := Real.sqrt_pos.2 ht'
      have hl : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 2)]
      calc
        _ ≤ C * Real.sqrt t * Real.log t ^ 2 / (t * Real.log t ^ 2) :=
            div_le_div_of_nonneg_right (hF t ht.1.le) (by positivity)
        _ = C / Real.sqrt t := by
          field_simp
          nlinarith [congrArg (C * ·) (Real.sq_sqrt ht'.le)]
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
      ring

/-- The full centered expression includes its endpoint term. -/
theorem transfer (hF : ∀ t : ℝ, 2 ≤ t → |F t| ≤ C * Real.sqrt t * Real.log t ^ 2)
    (hy : 2 ≤ y) :
    |F y / Real.log y + (∫ t in (2:ℝ)..y, F t / (t * Real.log t ^ 2)) +
      1 / (4 * Real.log 2)| ≤ K C * Real.sqrt y * Real.log y := by
  have hC := nonneg hF
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hly := Real.log_le_log (by norm_num) hy
  have hp : 0 < Real.log y := hl.trans_le hly
  have hs : 1 ≤ Real.sqrt y := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ y by linarith)
  have hk : 0 ≤ 1 / (4 * Real.log 2) := by positivity
  have hratio : 1 ≤ Real.log y / Real.log 2 := (one_le_div hl).mpr hly
  have hterm : |F y / Real.log y| ≤ C * Real.sqrt y * Real.log y := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_assoc _ (Real.log y), ← sq]
    exact hF y hy
  have hint := integral_bound hF hy
  have hd := mul_le_mul_of_nonneg_left (show Real.sqrt y - Real.sqrt 2 ≤ Real.sqrt y
      from sub_le_self _ (Real.sqrt_nonneg _)) (show 0 ≤ 2 * C by positivity)
  have hb := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ (2 * C + 1 / (4 * Real.log 2)) * Real.sqrt y by positivity)
  calc
    _ ≤ C * Real.sqrt y * Real.log y + 2 * C * Real.sqrt y +
        1 / (4 * Real.log 2) :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add hterm (hint.trans hd))) (abs_of_nonneg hk).le)
    _ ≤ C * Real.sqrt y * Real.log y + (2 * C + 1 / (4 * Real.log 2)) *
        Real.sqrt y := by nlinarith [mul_le_mul_of_nonneg_left hs hk]
    _ ≤ C * Real.sqrt y * Real.log y + (2 * C + 1 / (4 * Real.log 2)) *
        Real.sqrt y * (Real.log y / Real.log 2) := by
      rw [mul_one] at hb
      exact add_le_add le_rfl hb
    _ = _ := by unfold K; ring

theorem transfer_isBigO
    (hF : ∃ D : ℝ, ∀ t : ℝ, 2 ≤ t → |F t| ≤ D * Real.sqrt t * Real.log t ^ 2) :
    (fun y : ℝ => F y / Real.log y + (∫ t in (2:ℝ)..y, F t / (t * Real.log t ^ 2)) +
      1 / (4 * Real.log 2)) =O[atTop] (fun y => Real.sqrt y * Real.log y) := by
  obtain ⟨D,hD⟩ := hF
  refine isBigO_iff.mpr ⟨K D, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt y * Real.log y),
    ← mul_assoc] using transfer hD hy

/-- If |F| stays below B up to y, the upper endpoint contribution and
the Abel kernel have total weight exactly 1/log 2. -/
theorem envelope {B : ℝ} (hy : 2 ≤ y)
    (hF : ∀ t ∈ Set.Icc (2:ℝ) y, |F t| ≤ B) :
    |F y / Real.log y + (∫ t in (2:ℝ)..y, F t / (t * Real.log t ^ 2))| ≤
      B / Real.log 2 := by
  have hlog : ∀ t ∈ Set.Icc (2:ℝ) y, 0 < Real.log t :=
    fun t ht => Real.log_pos (by linarith [ht.1])
  have hi : IntervalIntegrable (fun t : ℝ => B / (t * Real.log t ^ 2)) volume 2 y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hy]
    have hl : ContinuousOn Real.log (Set.Icc (2:ℝ) y) :=
      continuousOn_id.log (fun t ht => (show t ≠ 0 by linarith [ht.1]))
    refine continuousOn_const.div (continuousOn_id.mul (hl.pow 2)) ?_
    intro t ht
    exact mul_ne_zero (show t ≠ 0 by linarith [ht.1]) (pow_ne_zero _ (hlog t ht).ne')
  have hd : ∀ t ∈ Set.uIcc 2 y,
      HasDerivAt (fun z : ℝ => -B * (Real.log z)⁻¹) (B / (t * Real.log t ^ 2)) t := by
    rw [Set.uIcc_of_le hy]
    intro t ht
    have hp : 0 < t := by linarith [ht.1]
    have hl := hlog t ht
    convert ((Real.hasDerivAt_log hp.ne').inv hl.ne').const_mul (-B) using 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hint : |∫ t in (2:ℝ)..y, F t / (t * Real.log t ^ 2)| ≤
      ∫ t in (2:ℝ)..y, B / (t * Real.log t ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hy
      (Eventually.of_forall fun t ht => ?_) hi
    have ht' := Set.Ioc_subset_Icc_self ht
    have hp : 0 < t := by linarith [ht'.1]
    have hl := hlog t ht'
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * Real.log t ^ 2)]
    exact div_le_div_of_nonneg_right (hF t ht') (by positivity)
  have hend : |F y / Real.log y| ≤ B / Real.log y := by
    have hl := hlog y ⟨hy,le_rfl⟩
    rw [abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hF y ⟨hy,le_rfl⟩) hl.le
  refine ((abs_add_le _ _).trans (add_le_add hend hint)).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

/-- A power saving below 1/2 survives at the fluctuation scale. -/
theorem subcritical {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1/2) (hC : 0 ≤ C)
    (hF : ∀ t : ℝ, 2 ≤ t → |F t| ≤ C * t ^ r) :
    (fun y : ℝ => F y / Real.log y + (∫ t in (2:ℝ)..y, F t / (t * Real.log t ^ 2)))
      =o[atTop] (fun y => Real.sqrt y / Real.log y) := by
  have hO : (fun y : ℝ => F y / Real.log y + (∫ t in (2:ℝ)..y, F t / (t * Real.log t ^ 2)))
      =O[atTop] (fun y : ℝ => y ^ r) := by
    refine isBigO_iff.mpr ⟨C / Real.log 2, ?_⟩
    filter_upwards [eventually_ge_atTop (2:ℝ)] with y hy
    have hp : 0 < y := by linarith
    have h : ∀ t ∈ Set.Icc (2:ℝ) y, |F t| ≤ C * y ^ r := fun t ht =>
      (hF t ht.1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [ht.1]) ht.2 hr₀) hC)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le r)]
    exact (envelope hy h).trans_eq (by ring)
  apply hO.trans_isLittleO
  refine isLittleO_iff.mpr fun ε hε => ?_
  have hl := (isLittleO_log_rpow_atTop (sub_pos.mpr hr)).def hε
  filter_upwards [eventually_ge_atTop (2:ℝ), hl] with y hy hl'
  have hp : 0 < y := by linarith
  have hag : 0 < Real.log y := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hag,
    abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hl'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le r),
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt y / Real.log y),
      ← mul_div_assoc, le_div_iff₀ hag]
  calc
    _ ≤ y ^ r * (ε * y ^ (1/2 - r)) := mul_le_mul_of_nonneg_left hl' (by positivity)
    _ = ε * Real.sqrt y := by
      rw [mul_left_comm, ← Real.rpow_add hp, add_sub_cancel, Real.sqrt_eq_rpow]

/-- For the cube-root bound on the four higher-power contributions. -/
theorem power_transfer_isLittleO (hC : 0 ≤ C)
    (hF : ∀ t : ℝ, 2 ≤ t → |F t| ≤ C * t ^ (1/3 : ℝ)) :
    (fun y : ℝ => F y / Real.log y + (∫ t in (2:ℝ)..y, F t / (t * Real.log t ^ 2)))
      =o[atTop] (fun y => Real.sqrt y / Real.log y) :=
  subcritical (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) hC hF

end PartialBound
end

#print axioms PartialBound.nonneg
#print axioms PartialBound.integral_bound
#print axioms PartialBound.transfer
#print axioms PartialBound.transfer_isBigO
#print axioms PartialBound.envelope
#print axioms PartialBound.subcritical
#print axioms PartialBound.power_transfer_isLittleO
