import GrossCrossings.Directional.SignFiberEdgeUniform
import GrossCrossings.Directional.SignFiberEdgeRate
import GrossCrossings.Directional.SignFiberOrder

/-!
# Sharp asymptotic discrepancy at the upper cutoff

The absolute error in each cumulative mass is at most exp(-c m).
For Q at least exp(-c m / 2) and r = o(m), this error is negligible even
after division by both the geometric edge mass and the missing fraction
(2/3)^(r-3). The endpoint of the interval (2,3] attains that fraction.
-/

namespace GrossCrossings.Directional.SignFiberEdgeSharp
open Filter Topology Real SignFiberEdgeUniform SignFiberEdgeRatio SignFiberEdgeRate

noncomputable section

variable {m r : ℕ → ℕ} {B : ℕ → ℝ → ℝ} {Q ε : ℕ → ℝ} {c d : ℝ}

private theorem loss_pos (j : ℕ) : 0 < loss j := by
  unfold loss
  positivity

/-- Sublinear orders absorb the cost of dividing by the missing fraction. -/
theorem divided_bound (hm : Tendsto m atTop atTop)
    (hr : ∀ᶠ n in atTop, 3 < r n)
    (hsub : Tendsto (fun n => (r n : ℝ) / m n) atTop (𝓝 0))
    (hc : 0 < c)
    (hQ : ∀ᶠ n in atTop, exp (-c * (m n : ℝ) / 2) ≤ Q n)
    (hε : ∀ᶠ n in atTop, ε n ≤ exp (-c * (m n : ℝ))) :
    ∀ᶠ n in atTop, ε n / (Q n * loss (r n)) ≤ exp (-(c / 4) * (m n : ℝ)) := by
  have hlog : 0 < log (3 / 2) := log_pos (by norm_num)
  have hl := (hsub.mul_const (log (3 / 2))).eventually_le_const
    (show 0 * log (3 / 2) < c / 4 by linarith)
  filter_upwards [hm.eventually (eventually_gt_atTop 0), hr, hl, hQ, hε]
    with n hn hj hn' hq he
  have hn₀ : 0 < (m n : ℝ) := by exact_mod_cast hn
  have hcut : endpoint (r n) ≤ c * (m n : ℝ) / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn₀] at hn'
    unfold endpoint
    linarith
  rw [div_le_iff₀ (mul_pos ((exp_pos _).trans_le hq) (loss_pos _))]
  apply he.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hq (loss_pos _).le) (exp_pos _).le)
  rw [← endpoint_exp hj, ← exp_add, ← exp_add, exp_le_exp]
  linarith

private theorem scale_estimate {j : ℕ} {q e : ℝ}
    (hj : 3 < j) (hq : 0 < q) (he : 0 ≤ e) :
    e / scale j q / loss j ≤ π / 6 * (e / (q * loss j) * j * √(j : ℝ)) := by
  let D := (j : ℝ) / (j - 3 : ℝ) - SignFiberClipped.K j 2
  have hj' : (3 : ℝ) < j := by exact_mod_cast hj
  have hden : 0 < π * ((j : ℝ) - 3) * √(j : ℝ) :=
    mul_pos (mul_pos pi_pos (sub_pos.mpr hj')) (sqrt_pos.mpr (by linarith))
  have h₁ : 6 ≤ D * (π * ((j : ℝ) - 3) * √(j : ℝ)) :=
    (div_le_iff₀ hden).mp (SignFiberEdgeLimit.tail_lower hj)
  have hd : 0 < D := lt_of_lt_of_le (div_pos (by norm_num) hden)
    (SignFiberEdgeLimit.tail_lower hj)
  have h₂ : 6 ≤ D * (π * (j : ℝ) * √(j : ℝ)) := by
    linarith [mul_nonneg (mul_nonneg hd.le pi_pos.le) (sqrt_nonneg (j : ℝ))]
  change e / (q * D) / loss j ≤ _
  rw [← div_div, div_right_comm (e / q), div_div e q, div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_left h₂ (div_nonneg he (mul_pos hq (loss_pos j)).le)]

/-- The absolute cumulative error is negligible relative to the
untruncated mass times the omitted fraction. -/
theorem scaled_error (hm : Tendsto m atTop atTop)
    (hr : ∀ᶠ n in atTop, 3 < r n)
    (hsub : Tendsto (fun n => (r n : ℝ) / m n) atTop (𝓝 0))
    (hc : 0 < c)
    (hQ : ∀ᶠ n in atTop, exp (-c * (m n : ℝ) / 2) ≤ Q n)
    (hε₀ : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hε : ∀ᶠ n in atTop, ε n ≤ exp (-c * (m n : ℝ))) :
    Tendsto (fun n => ε n / scale (r n) (Q n) / loss (r n)) atTop (𝓝 0) := by
  have hrm : ∀ᶠ n in atTop, r n ≤ m n := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      hsub.eventually_le_const zero_lt_one] with n hn hle
    have hm' : 0 < (m n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (div_le_one hm').mp hle
  have hq : ∀ᶠ n in atTop, 0 < Q n := hQ.mono fun _ h => (exp_pos _).trans_le h
  have h := small_of_exp (Q := fun _ => 1) hm hrm (show 0 < c / 4 by positivity)
    (.of_forall fun n => exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg (m n))) (by norm_num)))
    (by filter_upwards [hε₀, hq] with n h₀ h₁
        exact div_nonneg h₀ (mul_pos h₁ (loss_pos _)).le)
    (divided_bound hm hr hsub hc hQ hε)
  have hh := h.const_mul (π / 6)
  simp only [div_one, mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hr, hq, hε₀] with n hj hq' h₀
    exact div_nonneg (div_nonneg h₀ (scale_pos hj hq').le) (loss_pos _).le
  · filter_upwards [hr, hq, hε₀] with n hj hq' h₀
    exact scale_estimate hj hq' h₀

/-- Sharp discrepancy from a uniform cumulative estimate. Only the size
of the error relative to the product of the two scales matters. -/
theorem of_scaled_error
    (hr : ∀ᶠ n in atTop, 3 < r n) (hQ : ∀ᶠ n in atTop, 0 < Q n)
    (hε₀ : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hB : ∀ᶠ n in atTop, Approx (r n) (B n) (Q n) (ε n))
    (hsmall : Tendsto (fun n => ε n / scale (r n) (Q n) / loss (r n)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, 0 < B n 3 - B n 2) ∧
    Tendsto (fun n => discrepancy (r n) (B n) / loss (r n)) atTop (𝓝 1) := by
  have h₁ : ∀ᶠ n in atTop, 12 * ε n ≤ scale (r n) (Q n) := by
    filter_upwards [hr, hQ, hsmall.eventually_le_const
      (show (0 : ℝ) < 1 / 12 by norm_num)] with n hj hq h
    have hs := scale_pos hj hq
    have hp : loss (r n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [div_le_iff₀ (loss_pos _), div_le_iff₀ hs] at h
    linarith [mul_le_mul_of_nonneg_right hp hs.le]
  have h₂ := (hsmall.const_mul 24).const_add 1
  simp only [mul_zero, add_zero] at h₂
  refine ⟨?_, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ ?_ ?_⟩
  · filter_upwards [hr, hQ, hε₀, h₁, hB] with n hj hq he hs hb
    exact denominator_pos hj hq he hs hb
  · filter_upwards [hr, hQ, hε₀, h₁, hB] with n hj hq he hs hb
    exact (one_le_div (loss_pos _)).mpr (discrepancy_bounds hj hq he hs hb).1
  · filter_upwards [hr, hQ, hε₀, h₁, hB] with n hj hq he hs hb
    apply le_trans (div_le_div_of_nonneg_right (discrepancy_bounds hj hq he hs hb).2
      (loss_pos (r n)).le)
    rw [add_div, div_self (loss_pos (r n)).ne', mul_div_assoc, mul_div_assoc 24]

/-- Sublinear orders and exponentially accurate input suffice. -/
theorem sharp_of_exp (hm : Tendsto m atTop atTop)
    (hr : ∀ᶠ n in atTop, 3 < r n)
    (hsub : Tendsto (fun n => (r n : ℝ) / m n) atTop (𝓝 0))
    (hc : 0 < c)
    (hQ : ∀ᶠ n in atTop, exp (-c * (m n : ℝ) / 2) ≤ Q n)
    (hε₀ : ∀ᶠ n in atTop, 0 ≤ ε n)
    (hε : ∀ᶠ n in atTop, ε n ≤ exp (-c * (m n : ℝ)))
    (hB : ∀ᶠ n in atTop, Approx (r n) (B n) (Q n) (ε n)) :
    (∀ᶠ n in atTop, 0 < B n 3 - B n 2) ∧
    Tendsto (fun n => discrepancy (r n) (B n) / loss (r n)) atTop (𝓝 1) :=
  of_scaled_error hr (hQ.mono fun _ h => (exp_pos _).trans_le h) hε₀ hB
    (scaled_error hm hr hsub hc hQ hε₀ hε)

/-- At critical orders the limit of the order parameter already gives
sublinearity. Here the error bound is supplied directly on [2,3]. -/
theorem sharp_of_order (hm : Tendsto m atTop atTop)
    (hr : ∀ᶠ n in atTop, 3 < r n)
    (hd : Tendsto (fun n => (2 : ℝ) ^ (r n - 1) / ((m n : ℝ) * log (m n : ℝ)))
      atTop (𝓝 d))
    (hc : 0 < c)
    (hQ : ∀ᶠ n in atTop, exp (-c * (m n : ℝ) / 2) ≤ Q n)
    (hB : ∀ᶠ n in atTop, Approx (r n) (B n) (Q n) (exp (-c * (m n : ℝ)))) :
    (∀ᶠ n in atTop, 0 < B n 3 - B n 2) ∧
    Tendsto (fun n => discrepancy (r n) (B n) / loss (r n)) atTop (𝓝 1) :=
  sharp_of_exp (ε := fun n => exp (-c * (m n : ℝ))) hm hr
    (SignFiberOrder.order_sublinear hm hd) hc hQ
    (.of_forall fun _ => (exp_pos _).le) (.of_forall fun _ => le_rfl) hB

end
end GrossCrossings.Directional.SignFiberEdgeSharp
