import GrossCrossings.Directional.SignFiberGeneralWindow

/-!
# Additive precision from two endpoint rates

We retain the exact normalization and the exact slope at the later center.
Multiplying the spread of the endpoint slopes by log r gives a sufficient
error test. Replacing the later slope by θ requires its own rate.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Real SignFiberCenter SignFiberCrossing SignFiberLocation
  SignFiberRounding SignFiberWindow SignFiberClipped
noncomputable section

variable {p m n : ℕ → ℕ} {c a b : ℝ} {A B : ℕ → ℝ}

def κ (p : ℕ → ℕ) (r i : ℕ) := -log (factor p (2^(r-1)) (i-1))

theorem Scale.kappa (h : Scale p c) (ha : Power A a) (hm : Cross p A m) :
    Tendsto (fun r : ℕ => κ p r (m r)) atTop (𝓝 θ) := by
  have ht := (h.factor_limit ha hm (-1)).neg
  rw [neg_neg] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  rw [show shift (m r) (-1) = m r - 1 by unfold shift; omega]
  rfl

private theorem crossing_eq {r i : ℕ} (hr : 2 ≤ r) (ha : 0 < A r)
    (hi : IsCrossing (U p A r) i) :
    log (A r) + log (score p (2^(r-1)) i) =
      -κ p r i * ((i:ℝ) - center (U p A r) i) := by
  have hw : 1 < (2 : ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
  have he := crossing_log hi
  have hpos := hi.two_le
  have hs : step (U p A r) i (-1) = -κ p r i := by
    have hx : U p A r i = U p A r (i-1) * factor p (2^(r-1)) (i-1) := by
      rw [U, U, mul_assoc, ← score_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    rw [step_last, hx, U, log_mul (mul_pos ha (score_pos p hw _)).ne' (factor_pos p hw _).ne',
      add_sub_cancel_left, κ, neg_neg]
  rwa [hs, U, log_mul ha.ne' (score_pos p hw _).ne'] at he

/-- The finite error uses only the two crossing factors and the integer gap.
The estimate includes zero gap and crossings that occur exactly at integers. -/
theorem intercept_bounds {r i k : ℕ} (hp : StrictMono p) (hr : 2 ≤ r)
    (ha : 0 < A r) (hb : 0 < B r) (hi : IsCrossing (U p A r) i)
    (hk : IsCrossing (U p B r) k) (hki : k ≤ i) :
    0 ≤ κ p r i * (center (U p A r) i - center (U p B r) k) - (log (A r) - log (B r)) ∧
    κ p r i * (center (U p A r) i - center (U p B r) k) - (log (A r) - log (B r)) ≤
      (κ p r i - κ p r k) * ((i : ℝ) - k + 1) := by
  have hw : 1 < (2 : ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
  have h := SignFiberCenter.ratio_bounds hp hw k (i-k)
  rw [Nat.add_sub_of_le hki] at h
  have h₁ := log_le_log (pow_pos (factor_pos p hw _) _) h.1
  have h₂ := log_le_log (div_pos (score_pos p hw _) (score_pos p hw _)) h.2
  rw [log_pow, Nat.cast_sub hki, log_div (score_pos p hw _).ne' (score_pos p hw _).ne'] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_left
    (log_le_log (factor_pos p hw k) ((factor_strictAnti hp hw).antitone (Nat.sub_le k 1)))
    (sub_nonneg.mpr (Nat.cast_le.mpr hki : (k:ℝ) ≤ i))
  have hκ : 0 ≤ κ p r i - κ p r k := by
    rw [sub_nonneg, κ, κ, neg_le_neg_iff]
    exact log_le_log (factor_pos p hw _) ((factor_strictAnti hp hw).antitone (by omega))
  have h₄ := mul_nonneg hκ (phase_mem hk).1
  have h₅ := mul_le_mul_of_nonneg_left (phase_mem hk).2.le hκ
  have h₆ := crossing_eq hr ha hi
  have h₇ := crossing_eq hr hb hk
  unfold κ at h₄ h₅ h₆ h₇ ⊢
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇]

theorem Scale.intercept (h : Scale p c) (ha : Power A a) (hb : Power B b)
    (hab : b < a) (hm : Cross p A m) (hn : Cross p B n)
    (hs : Tendsto (fun r : ℕ => (κ p r (m r) - κ p r (n r)) * log r) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ => κ p r (m r) * (μ p A m r - μ p B n r) -
      (log (A r) - log (B r))) atTop (𝓝 0) := by
  have he := hs.mul ((h.integer_width ha hb hab hm hn).add (log_r.const_div_atTop 1))
  rw [zero_mul] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [ha.ordered hb hab hm hn, ha.pos, hb.pos, hm, hn, eventually_ge_atTop 2]
      with r hr h₁ h₂ hi hk he'
    exact (intercept_bounds h.mono he' h₁ h₂ hi hk hr).1
  · filter_upwards [ha.ordered hb hab hm hn, ha.pos, hb.pos, hm, hn, eventually_ge_atTop 2,
      log_r.eventually_gt_atTop 0] with r hr h₁ h₂ hi hk he' hl
    rw [← add_div, mul_assoc, mul_div_cancel₀ _ hl.ne']
    exact (intercept_bounds h.mono he' h₁ h₂ hi hk hr).2

def reference (r : ℕ) := (3/2) * log r - log (8 * √(2/π))

theorem geometric_constant :
    Tendsto (fun r : ℕ => log (full r) - log (edge r) - reference r) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun r : ℕ => 1 - 3 / (r : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_natCast_atTop_atTop.const_div_atTop (3:ℝ)).const_sub 1
  have ht := ((h₀.mul SignFiberEdgeConstant.edge_constant).log (by positivity)).const_sub
    (log (8 * √(2/π)))
  rw [one_mul, sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [full_power.pos, edge_power.pos, eventually_gt_atTop 3] with r hf he hr
  have hr' : 3 < (r:ℝ) := by exact_mod_cast hr
  have hp : 0 < (r:ℝ) := by linarith
  have h₃ : 0 < (r:ℝ)-3 := by linarith
  have hx : (1 - 3 / (r:ℝ)) * ((r:ℝ) * √(r:ℝ) * ((r:ℝ) / ((r:ℝ)-3) - K r 2)) =
      edge r / full r * ((r:ℝ) * √(r:ℝ)) := by
    rw [edge, full, C, one_sub_div hp.ne']
    field_simp
    ring
  rw [hx, log_mul (div_pos he hf).ne' (by positivity), log_div he.ne' hf.ne',
    log_mul hp.ne' (by positivity), log_sqrt hp.le, reference]
  ring

/-- An additive o(1) formula using the actual last slope. It requires a
rate only for the *difference* of the two local slopes. -/
theorem Scale.local_precision (h : Scale p c) (hm : Cross p full m) (hn : Cross p edge n)
    (hs : Tendsto (fun r : ℕ => (κ p r (m r) - κ p r (n r)) * log r) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ => μ p full m r - μ p edge n r - reference r / κ p r (m r))
      atTop (𝓝 0) := by
  have hu := h.kappa full_power hm
  have ht := ((h.intercept full_power edge_power (by norm_num) hm hn hs).add
    geometric_constant).div hu theta_pos.ne'
  rw [zero_add, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds theta_pos)] with r hr
  rw [Pi.div_apply, sub_add_sub_cancel, sub_div, mul_div_cancel_left₀ _ hr.ne']

def EndpointRate (p m : ℕ → ℕ) : Prop :=
  Tendsto (fun r : ℕ => (κ p r (m r) - θ) * log r) atTop (𝓝 0)

/-- Equation (3) from the two endpoint rates. Deriving those rates from
the selected-prime asymptotic with remainder is a separate step. -/
theorem Scale.constant_term (h : Scale p c) (hm : Cross p full m) (hn : Cross p edge n)
    (h₁ : EndpointRate p m) (h₂ : EndpointRate p n) :
    Tendsto (fun r : ℕ => μ p full m r - μ p edge n r - reference r / θ)
      atTop (𝓝 0) := by
  unfold EndpointRate at h₁ h₂
  have hs := h₁.sub h₂
  simp only [← sub_mul, sub_sub_sub_cancel_right, sub_zero] at hs
  have hw := h.width full_power edge_power (by norm_num) hm hn
  have ht := (((h.intercept full_power edge_power (by norm_num) hm hn hs).add
    geometric_constant).sub (h₁.mul hw)).div_const θ
  rw [zero_add, zero_mul, sub_zero, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [log_r.eventually_gt_atTop 0] with r hr
  rw [mul_assoc, mul_div_cancel₀ _ hr.ne']
  have := theta_pos
  field_simp
  ring

end
end GrossCrossings.Directional.SignFiberGeneral
