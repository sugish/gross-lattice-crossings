import GrossCrossings.Directional.SignFiberBeyond

/-!
# Ratios of restricted factorial moments beyond diameter two

The three approximation errors are measured on the geometric tail
scale at two. The mass past three vanishes on that scale. This lets
a fixed finite upper cutoff replace the complete geometric integral.
-/

namespace GrossCrossings.Directional.SignFiberEdgeRatio

open Filter Real SignFiberClipped SignFiberBeyond
open scoped Topology

noncomputable section

/-- A fixed displacement on the rescaled logarithmic axis. -/
def cut (r : ℕ) (t : ℝ) : ℝ := 2 * exp (t / ((r : ℝ) - 3))

/-- Unnormalized mass on the geometric tail past two. -/
def scale (r : ℕ) (Q : ℝ) : ℝ := Q * ((r : ℝ) / ((r : ℝ) - 3) - K r 2)

theorem scale_pos {r : ℕ} {Q : ℝ} (hr : 3 < r) (hq : 0 < Q) : 0 < scale r Q :=
  mul_pos hq (K_tail_pos hr le_rfl)

variable {r : ℕ → ℕ} {Q : ℕ → ℝ} {B : ℕ → ℝ → ℝ} {t : ℝ}

private theorem past_three (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ((2 : ℝ) / 3) ^ (r n - 3)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => r n - 3) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (k + 3))] with n hn
    omega
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)).comp h

private theorem normalize {x v : ℕ → ℝ} {c : ℝ}
    (hr : Tendsto r atTop atTop) (hq : ∀ᶠ n in atTop, 0 < Q n)
    (hv : Tendsto v atTop (𝓝 c))
    (hk : ∀ᶠ n in atTop, (r n : ℝ) / ((r n : ℝ) - 3) - K (r n) (x n) =
      v n * ((r n : ℝ) / ((r n : ℝ) - 3) - K (r n) 2))
    (he : Tendsto (fun n => (B n (x n) - Q n * K (r n) (x n)) / scale (r n) (Q n))
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (Q n * ((r n : ℝ) / ((r n : ℝ) - 3)) - B n (x n)) / scale (r n) (Q n))
      atTop (𝓝 c) := by
  have h := hv.sub he
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 3), hq, hk] with n hn hqn hkn
  have hs := (scale_pos hn hqn).ne'
  rw [← mul_div_cancel_right₀ (v n) hs, ← sub_div]
  congr 1
  unfold scale
  rw [mul_left_comm, ← hkn]
  ring

/-- A restricted increment measured in units of the tail at two. -/
theorem edge_increment (ht : 0 ≤ t) (hr : Tendsto r atTop atTop)
    (hq : ∀ᶠ n in atTop, 0 < Q n)
    (ha : Tendsto (fun n =>
      (B n (cut (r n) t) - Q n * K (r n) (cut (r n) t)) / scale (r n) (Q n))
      atTop (𝓝 0))
    (h₃ : Tendsto (fun n => (B n 3 - Q n * K (r n) 3) / scale (r n) (Q n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (B n 3 - B n (cut (r n) t)) / scale (r n) (Q n))
      atTop (𝓝 (exp (-t))) := by
  have hn := hr.eventually (eventually_gt_atTop 3)
  have ax := normalize (B := B) (x := fun n => cut (r n) t) hr hq
    (tendsto_const_nhds (x := exp (-t))) (hn.mono fun _ h => K_tail_exp h ht) ha
  have three := normalize (B := B) (x := fun _ => 3) hr hq (past_three hr)
    (hn.mono fun _ h => K_tail_scale h (by norm_num : (2 : ℝ) ≤ 3)) h₃
  have h := ax.sub three
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [← sub_div, sub_sub_sub_cancel_left]

/-- The base interval recovers the full asymptotic scale. -/
theorem edge_den_limit (hr : Tendsto r atTop atTop) (hq : ∀ᶠ n in atTop, 0 < Q n)
    (h₂ : Tendsto (fun n => (B n 2 - Q n * K (r n) 2) / scale (r n) (Q n))
      atTop (𝓝 0))
    (h₃ : Tendsto (fun n => (B n 3 - Q n * K (r n) 3) / scale (r n) (Q n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (B n 3 - B n 2) / scale (r n) (Q n)) atTop (𝓝 1) := by
  simpa [cut] using edge_increment (t := 0) le_rfl hr hq
    (B := B) (by simpa [cut] using h₂) h₃

/-- The denominator becomes positive. -/
theorem edge_den_pos (hr : Tendsto r atTop atTop) (hq : ∀ᶠ n in atTop, 0 < Q n)
    (h₂ : Tendsto (fun n => (B n 2 - Q n * K (r n) 2) / scale (r n) (Q n))
      atTop (𝓝 0))
    (h₃ : Tendsto (fun n => (B n 3 - Q n * K (r n) 3) / scale (r n) (Q n))
      atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < B n 3 - B n 2 := by
  have d := edge_den_limit hr hq h₂ h₃
  filter_upwards [hr.eventually (eventually_gt_atTop 3), hq,
    d.eventually (lt_mem_nhds zero_lt_one)] with n hn hqn hpos
  exact (div_pos_iff_of_pos_right (scale_pos hn hqn)).mp hpos

/-- Three local error hypotheses suffice for the conditional survival ratio. -/
theorem edge_ratio (ht : 0 ≤ t) (hr : Tendsto r atTop atTop)
    (hq : ∀ᶠ n in atTop, 0 < Q n)
    (h₂ : Tendsto (fun n => (B n 2 - Q n * K (r n) 2) / scale (r n) (Q n))
      atTop (𝓝 0))
    (ha : Tendsto (fun n =>
      (B n (cut (r n) t) - Q n * K (r n) (cut (r n) t)) / scale (r n) (Q n))
      atTop (𝓝 0))
    (h₃ : Tendsto (fun n => (B n 3 - Q n * K (r n) 3) / scale (r n) (Q n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (B n 3 - B n (cut (r n) t)) / (B n 3 - B n 2))
      atTop (𝓝 (exp (-t))) := by
  have d := edge_den_limit hr hq h₂ h₃
  have h := (edge_increment ht hr hq ha h₃).div d one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 3), hq] with n hn hqn
  exact div_div_div_cancel_right₀ (scale_pos hn hqn).ne' _ _

end

end GrossCrossings.Directional.SignFiberEdgeRatio
