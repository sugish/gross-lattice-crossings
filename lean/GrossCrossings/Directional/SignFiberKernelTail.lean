import GrossCrossings.Directional.SignFiberAssembly
import GrossCrossings.Directional.SignFiberBeyond

/-!
# Restoring the full section coefficient in the central range

An exponentially growing cutoff saves any prescribed exponential rate
once the factorial order tends to infinity. The argument is uniform in
the choice of the free signs. Only the central error coefficient changes.
The ordinary, single-fiber and residual data are left untouched.
-/

namespace GrossCrossings.Directional.SignFiberKernelTail

open Filter Real SignFiberAssembly SignFiberBeyond SignFiberClipped
  SignFiberFormula SignFiberShape

noncomputable section

/-- The exact tail at diameter two is multiplied by exp(-(r-3)(εm-log 2)).
There is no upper bound on r in this estimate. -/
theorem kernel {r : ℕ} {m ε c : ℝ} (hr : 3 < r) (hm : 0 ≤ m)
    (he : 2 * log 2 ≤ ε * m) (hc : c ≤ ε / 2 * ((r : ℝ) - 3)) :
    |(r : ℝ) / ((r : ℝ) - 3) - K r (exp (ε * m))| ≤ 4 * exp (-c * m) := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r from hr)
  have hd : 0 < (r : ℝ) - 3 := by linarith
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hp : 0 ≤ (ε * m - log 2) * ((r : ℝ) - 3) :=
    mul_nonneg (by linarith) hd.le
  have h₁ : c * m ≤ (ε * m - log 2) * ((r : ℝ) - 3) := by
    calc
      _ ≤ ε / 2 * ((r : ℝ) - 3) * m := mul_le_mul_of_nonneg_right hc hm
      _ = ε * m / 2 * ((r : ℝ) - 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd.le
  have h₂ : (r : ℝ) / ((r : ℝ) - 3) - K r 2 ≤ 4 := by
    have hq : (r : ℝ) / ((r : ℝ) - 3) ≤ 4 := (div_le_iff₀ hd).mpr (by linarith)
    linarith [(F_mem (by norm_num : (0 : ℝ) ≤ 2)).1,
      (clipped_bounds hr (by norm_num : (0 : ℝ) ≤ 2)).1]
  have ht := K_tail_exp hr hp
  rw [mul_div_cancel_right₀ _ hd.ne', exp_sub, exp_log (by norm_num : (0 : ℝ) < 2),
    show 2 * (exp (ε * m) / 2) = exp (ε * m) by ring] at ht
  rw [ht, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (K_tail_pos hr le_rfl), mul_comm 4]
  exact mul_le_mul (exp_le_exp.mpr (by linarith)) h₂
    (K_tail_pos hr le_rfl).le (exp_pos _).le

/-- The rate c can be chosen after the exponential cutoff parameter ε. -/
theorem eventually_kernel {m r : ℕ → ℕ} {ε : ℝ} (he : 0 < ε)
    (hm : Tendsto m atTop atTop) (hr : Tendsto r atTop atTop) (c : ℝ) :
    ∀ᶠ n in atTop, |(r n : ℝ) / ((r n : ℝ) - 3) - K (r n) (exp (ε * m n))| ≤
      4 * exp (-c * m n) := by
  have hm' : Tendsto (fun n => (m n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hr' : Tendsto (fun n => (r n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  filter_upwards [hr.eventually (eventually_gt_atTop 3),
    hm'.eventually (eventually_ge_atTop (2 * log 2 / ε)),
    hr'.eventually (eventually_ge_atTop (c / (ε / 2) + 3))] with n hn hm₁ hr₁
  exact kernel hn (Nat.cast_nonneg _) ((div_le_iff₀' he).mp hm₁)
    ((div_le_iff₀' (by positivity : 0 < ε / 2)).mp (by linarith))

/-- Include the area normalization in the coefficient of the middle row. -/
theorem eventually_geometry {m r : ℕ → ℕ} {ε : ℝ} (he : 0 < ε)
    (hm : Tendsto m atTop atTop) (hr : Tendsto r atTop atTop) (c : ℝ) :
    ∀ᶠ n in atTop, |geometry (r n) - A * K (r n) (exp (ε * m n))| ≤
      4 * A * exp (-c * m n) := by
  filter_upwards [hr.eventually (eventually_gt_atTop 3), eventually_kernel he hm hr c]
    with n hn hk
  have hg : geometry (r n) = A * (r n / ((r n : ℝ) - 3)) := by
    rw [geometry, SignFiberSection.normalized_integral hn, A, div_mul_div_comm]
  rw [hg, ← mul_sub, abs_mul, abs_of_pos A_pos]
  exact (mul_le_mul_of_nonneg_left hk A_pos.le).trans_eq (by ring)

variable {ι : Type*} {I J : Finset ι} {r d : ℕ} {a b : ℝ} {X : Data ι}

/-- Pointwise middle estimate. Neither an average over J nor positivity
of the actual input X.single J is needed. -/
theorem middle (ht : |geometry r - A * K r a| ≤ b)
    (hs : |X.single J - A * K r a / M I * w r ^ J.card| ≤
      X.central / M I * w r ^ J.card) :
    |X.single J - geometry r / M I * w r ^ J.card| ≤
      (X.central + b) / M I * w r ^ J.card := by
  have hm : 0 < M I := by unfold M; positivity
  have hw : 0 < w r ^ J.card := by unfold w; positivity
  rw [add_div, add_mul]
  refine (abs_sub_le _ (A * K r a / M I * w r ^ J.card) _).trans (add_le_add hs ?_)
  rw [abs_sub_comm, ← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_pos hm, abs_of_pos hw]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht hm.le) hw.le

/-- Change just the error budget. Both endpoint estimates are reused. -/
theorem restore (ht : |geometry r - A * K r a| ≤ b)
    (h : Conditional I r d (A * K r a) X) :
    Conditional I r d (geometry r) {X with central := X.central + b} := by
  refine ⟨add_nonneg h.central_nonneg ((abs_nonneg _).trans ht),
    h.few_nonneg, h.many_nonneg, ?_, h.left, h.right⟩
  intro J hJ h₁ h₂
  exact middle (I := I) (J := J) (X := X) ht (h.middle J hJ h₁ h₂)

/-- One eventual estimate works for every middle row and every choice
of the endpoint cutoff, with the cardinality of I as the size parameter. -/
theorem eventually_restore {I : ℕ → Finset ι} {r : ℕ → ℕ} {ε : ℝ} (he : 0 < ε)
    (hm : Tendsto (fun n => (I n).card) atTop atTop) (hr : Tendsto r atTop atTop) (c : ℝ) :
    ∀ᶠ n in atTop, ∀ (d : ℕ) (X : Data ι),
      Conditional (I n) (r n) d (A * K (r n) (exp (ε * (I n).card))) X →
      Conditional (I n) (r n) d (geometry (r n))
        {X with central := X.central + 4 * A * exp (-c * (I n).card)} := by
  filter_upwards [eventually_geometry he hm hr c] with n ht
  exact fun _ _ h => restore ht h

end
end GrossCrossings.Directional.SignFiberKernelTail
