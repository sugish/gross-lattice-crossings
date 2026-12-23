import GrossCrossings.Directional.SignFiberGateScale

/-!
# A uniform exponential bound for the normalized gate loss

For fixed δ the starting size and the exponent work simultaneously
for every free-sign count in the interior band. The horizontal envelope
controls both the overlap and its own square root. The discrepancy
estimate pays for the factor 2^(m−1) before the four errors are added.
-/

namespace GrossCrossings.Directional.SignFiberGateExponential

open Real Filter Topology SignFiberGateScale SignFiberGateDecay SignFiberGateNormalize
  SignFiberVerticalDecay SignFiberHorizontalExp

noncomputable section

variable {δ : ℝ}

private theorem horizontal_bounds {m k : ℕ} (hδ : 0 < δ) (hm : 1 ≤ m)
    (h : envelope m k ≤ exp (-δ/128 * (m:ℝ))) :
    (m : ℝ) / 2^k ≤ exp (-(δ/256) * (m:ℝ)) ∧
      η k ≤ exp (-(δ/256) * (m:ℝ)) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  constructor
  · calc
      _ = (m:ℝ) * (1/2:ℝ)^k := by rw [div_pow, one_pow, mul_one_div]
      _ ≤ envelope m k := by
        unfold envelope
        exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
          (by positivity) (by positivity)
      _ ≤ _ := h.trans (exp_le_exp.mpr (by nlinarith))
  · have hs : η k ^ 2 ≤ exp (-(δ/256) * (m:ℝ)) ^ 2 := by
      rw [η, Real.sq_sqrt (envelope_nonneg _ _), sq, ← exp_add,
        show -(δ/256) * (m:ℝ) + -(δ/256) * m = -δ/128 * m by ring]
      refine le_trans ?_ h
      unfold envelope
      exact mul_le_mul_of_nonneg_right (by norm_num; nlinarith) (by positivity)
    exact le_of_sq_le_sq hs (exp_pos _).le

private theorem vertical_bound {m k : ℕ}
    (h : Δ m k ≤ exp (-(log 2 + δ/256) * (m:ℝ))) :
    M m * Δ m k ≤ exp (-(δ/256) * (m:ℝ)) := by
  have hm : M m ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  calc
    _ ≤ (2:ℝ)^m * exp (-(log 2 + δ/256) * (m:ℝ)) :=
      mul_le_mul hm h (by unfold Δ; positivity) (by positivity)
    _ = _ := by
      rw [show (2:ℝ)^m = exp (m * log 2) by
        rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)], ← exp_add]
      congr 1
      ring

private def C : ℝ := 8192 / π^2 + 16 + 128 / (3 * π) + 768

private theorem combine {m k : ℕ} {B : ℝ} (hb : B ≤ 1)
    (hs : (m:ℝ) / 2^k ≤ B) (hv : M m * Δ m k ≤ B) (he : η k ≤ B) :
    loss m k ≤ C * B := by
  have h₁ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (8192 : ℝ) / π^2)
  have h₂ : M m * Δ m k * (1 + η k) ≤ B * 2 := by
    have hη := η_pos k
    exact mul_le_mul hv (by linarith) (by positivity) (hη.le.trans he)
  have h₃ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (128:ℝ) / (3 * π))
  unfold loss rel C
  rw [mul_div_assoc (8192 / π^2)]
  linarith only [h₁,h₂,h₃,he]

/-- The exponent and the starting dimension are independent of the
choice of the interior sign count, including both endpoints. -/
theorem uniform (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ k : ℕ, δ * (m:ℝ) ≤ (k:ℝ) → (k:ℝ) ≤ (1-δ)*(m:ℝ) →
      loss m k ≤ exp (-(δ/512) * (m:ℝ)) := by
  have hc : 0 ≤ log 2 + δ/256 := by have := log_pos (by norm_num : (1:ℝ)<2); positivity
  have hg : Tendsto (fun m : ℕ => exp (δ/512 * m)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1,envelope_exp hδ,error_eventually_exp hδ hc,
    hg.eventually_ge_atTop C] with m hm hh hv hC
  intro k hl hu
  obtain ⟨hs,he⟩ := horizontal_bounds hδ hm (hh k hl)
  have hmk : k ≤ m := by
    have hmn := Nat.cast_nonneg (α := ℝ) m
    exact_mod_cast (show (k:ℝ) ≤ m by nlinarith)
  have hmk' : δ * (m:ℝ) ≤ ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmk]
    linarith
  have hΔ := vertical_bound (δ := δ) (m := m) (k := k)
    (hv (m-k) (m-k).factorial hmk' le_rfl)
  have hb : exp (-(δ/256) * (m:ℝ)) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  calc
    _ ≤ C * exp (-(δ/256) * (m:ℝ)) := combine hb hs hΔ he
    _ ≤ exp (δ/512 * m) * exp (-(δ/256) * (m:ℝ)) :=
      mul_le_mul_of_nonneg_right hC (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem decay {m k : ℕ → ℕ} (hδ : 0 < δ) (hm : Tendsto m atTop atTop)
    (hl : ∀ᶠ n in atTop, δ * (m n : ℝ) ≤ (k n : ℝ))
    (hu : ∀ᶠ n in atTop, (k n : ℝ) ≤ (1-δ) * (m n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, loss (m n) (k n) ≤ exp (-c * (m n:ℝ)) := by
  obtain ⟨N,hN⟩ := uniform hδ
  refine ⟨δ/512, by positivity, ?_⟩
  filter_upwards [hm.eventually_ge_atTop N,hl,hu] with n hn hl' hu'
  exact hN _ hn _ hl' hu'

end
end GrossCrossings.Directional.SignFiberGateExponential
