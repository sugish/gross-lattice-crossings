import GrossCrossings.Directional.SignFiberGeneralWidth
import GrossCrossings.Directional.SignFiberEdgeConstant
import GrossCrossings.Directional.SignFiberOuter
import GrossCrossings.Directional.SignFiberPNT

/-!
# The two exact critical windows

The first center interpolates log D and the second interpolates log (Q Rᵣ).
At the second center the geometric coefficient retains the exact diameter
tail. No local expansion on a growing interval is required. The three
moment estimates in the conditional limit remain explicit hypotheses.
-/

namespace GrossCrossings.Directional.SignFiberGeneral

open Filter Topology Real SignFiberCenter SignFiberCrossing SignFiberLocation
  SignFiberRounding SignFiberWindow SignFiberClipped SignFiberEdgeRatio
noncomputable section

variable {p m n : ℕ → ℕ} {c : ℝ}

def full (r : ℕ) := 2 * C r
def edge (r : ℕ) := 12 / π^2 * ((r : ℝ) / ((r : ℝ) - 3) - K r 2)
def Q (p : ℕ → ℕ) (r i : ℕ) := 6 / π^2 * T p (2^(r-1)) i

theorem full_eq (p : ℕ → ℕ) (r : ℕ) : U p full r = model p r := by
  funext i
  exact (D_eq p _ r i).symm

theorem edge_eq (p : ℕ → ℕ) (r i : ℕ) : U p edge r i = scale r (Q p r i) := by
  unfold U edge scale Q T
  ring

theorem full_power : Power full 0 := by
  have hc : 0 < 12 / π^2 := by positivity
  have ht : Tendsto full atTop (𝓝 (12 / π^2)) := by
    have hd := (tendsto_natCast_atTop_atTop.const_div_atTop (3:ℝ)).const_sub 1
    rw [sub_zero] at hd
    have hs := (tendsto_const_nhds (x := 12 / π^2)).div hd one_ne_zero
    rw [div_one] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop 3] with r hr
    have hr' : 3 < (r : ℝ) := by exact_mod_cast hr
    have hp : 0 < (r : ℝ) := by linarith
    rw [Pi.div_apply, full, C, one_sub_div hp.ne']
    field_simp
    ring
  exact ⟨ht.eventually (lt_mem_nhds hc), (ht.log hc.ne').div_atTop log_r⟩

theorem edge_power : Power edge (-(3/2)) := by
  have hp : ∀ᶠ r in atTop, 0 < edge r := by
    filter_upwards [eventually_gt_atTop 3] with r hr
    exact scale_pos hr (by positivity : 0 < 12 / π^2)
  have he : Tendsto (fun r : ℕ => (r : ℝ) * √(r:ℝ) * edge r) atTop
      (𝓝 (12 / π^2 * (8 * √(2 / π)))) := by
    refine (SignFiberEdgeConstant.edge_constant.const_mul (12 / π^2)).congr'
      (Eventually.of_forall fun r => ?_)
    unfold edge
    ring
  have ht := ((he.log (by positivity)).div_atTop log_r).sub_const (3/2)
  rw [zero_sub] at ht
  refine ⟨hp, ht.congr' ?_⟩
  filter_upwards [hp, eventually_gt_atTop 1] with r hr hn
  have hn' : 1 < (r : ℝ) := by exact_mod_cast hn
  have hp' := zero_lt_one.trans hn'
  have hl := log_pos hn'
  rw [log_mul (by positivity) hr.ne', log_mul hp'.ne' (by positivity), log_sqrt hp'.le]
  field_simp
  ring

/-- The two centers exist independently of a choice of subsequence.
This statement concerns the exact main terms only. -/
theorem Scale.double_window (h : Scale p c) :
    ∃ m n : ℕ → ℕ, AtCenter p m ∧ Cross p edge n ∧
      Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / ((m r : ℝ) * log (m r))) atTop (𝓝 (c*dStar)) ∧
      Tendsto (fun r : ℕ => (2:ℝ)^(r-1) / ((n r : ℝ) * log (n r))) atTop (𝓝 (c*dStar)) ∧
      Tendsto (fun r : ℕ => (center (model p r) (m r) - μ p edge n r) / log r)
        atTop (𝓝 (3 / (2*θ))) := by
  obtain ⟨m, hm⟩ := full_power.exists_cross h.mono
  obtain ⟨n, hn⟩ := edge_power.exists_cross h.mono
  have hu := h.width full_power edge_power (by norm_num) hm hn
  have hd : AtCenter p m := by simpa only [AtCenter, Cross, full_eq] using hm
  refine ⟨m, n, hd, hn, h.location full_power hm, h.location edge_power hn, ?_⟩
  rw [show (0 - -(3/2)) / θ = 3 / (2*θ) by ring] at hu
  simpa only [μ, full_eq] using hu

/-- The log-linear interpolant vanishes exactly once and the crossing
index is its ceiling. This applies separately to either normalization. -/
theorem Power.interpolant {A : ℕ → ℝ} {a : ℝ} (ha : Power A a) (hm : Cross p A m) :
    ∀ᶠ r in atTop, ⌈μ p A m r⌉₊ = m r ∧
      ∀ x, IsZero (U p A r) x ↔ x = μ p A m r := by
  filter_upwards [ha.pos, hm, eventually_ge_atTop 2] with r hr hh ht
  exact ⟨natCeil_center hh, fun _ => zero_iff hh fun _ _ =>
    mul_pos hr (score_pos p (one_lt_pow₀ (by norm_num) (by omega)) _)⟩

/-- Usual indexed prime lists are a special case, with PNT explicit. -/
theorem prime_scale (h : SignFiberPNT.PNT) (k : ℕ) : Scale (SignFiberPrime.q k) 1 :=
  ⟨SignFiberPrime.q_strictMono k, fun i => (SignFiberPrime.q_prime k i).pos,
    zero_lt_one, SignFiberPNT.nth_limit h k⟩

variable {R : ℕ → ℕ} {b t : ℝ}

/-- The second phase is computed at the exact interpolated root of log (Q Rᵣ). -/
theorem Scale.edge_limit (h : Scale p c) (hn : Cross p edge n) (hr : Tendsto R atTop atTop)
    (hb : Tendsto (fun i => (n (R i) : ℝ) - μ p edge n (R i)) atTop (𝓝 b)) (j : ℤ) :
    Tendsto (fun i => scale (R i) (Q p (R i) (shift (n (R i)) j))) atTop (𝓝 (excess j b)) := by
  simpa only [edge_eq] using (h.rounded edge_power hn hr hb j).2.2

/-- Conditional CDF on z > 2. The three absolute errors have to be checked
at the chosen sample sizes. No assumed score expansion or slope rate enters. -/
theorem Scale.outer (h : Scale p c) (hn : Cross p edge n) (hr : Tendsto R atTop atTop)
    (hb : Tendsto (fun i => (n (R i) : ℝ) - μ p edge n (R i)) atTop (𝓝 b)) (j : ℤ)
    (ht : 0 ≤ t) {H q : ℕ → ℝ} {B : ℕ → ℝ → ℝ}
    (hq : ∀ᶠ i in atTop, q i = Q p (R i) (shift (n (R i)) j))
    (hH : Tendsto (fun i => H i - (1 + q i * ((R i : ℝ) / (R i - 3 : ℝ)))) atTop (𝓝 0))
    (h₂ : Tendsto (fun i => B i 2 - q i * K (R i) 2) atTop (𝓝 0))
    (ha : Tendsto (fun i => B i (cut (R i) t) - q i * K (R i) (cut (R i) t)) atTop (𝓝 0)) :
    Tendsto (fun i => H i - B i 2) atTop (𝓝 (1 + excess j b)) ∧
    Tendsto (fun i => (B i (cut (R i) t) - B i 2) / (H i - B i 2)) atTop
      (𝓝 (excess j b * (1 - exp (-t)) / (1 + excess j b))) := by
  refine SignFiberOuter.finite_limit hr ht hH h₂ ha (exp_pos _).le
    ((h.edge_limit hn hr hb j).congr' ?_)
  filter_upwards [hq] with i hi
  rw [hi]

end
end GrossCrossings.Directional.SignFiberGeneral
