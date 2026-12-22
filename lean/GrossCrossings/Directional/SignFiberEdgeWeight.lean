import GrossCrossings.Directional.SignFiberUnified
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Positive weight at the rounded fiber center

No limiting phase or prime number theorem is needed here. Moving one
step to the right multiplies the product by more than one half. At any
nonempty position strictly before the crossing the model exceeds one.
-/

namespace GrossCrossings.Directional.SignFiberEdgeWeight

open Real Filter Topology SignFiberWindow SignFiberRounding SignFiberCrossing
  SignFiberPrime SignFiberUnified

variable {a : ℕ} {m R : ℕ → ℕ} {c : ℝ}

/-- A finite lower bound. The offset to the left may go all the way to
sample size one. -/
theorem model_lower {p : ℕ → ℕ} {r M k : ℕ} (hp : StrictMono p)
    (hr : 4 ≤ r) (hc : IsCrossing (model p r) M) (hk : 0 < k) :
    (1/2:ℝ) * (1/2:ℝ)^(k-M) < model p r k := by
  rcases lt_or_ge k M with hl | hl
  · rw [Nat.sub_eq_zero_of_le hl.le, pow_zero, mul_one]
    exact lt_trans (by norm_num) (hc.before k hk hl)
  · have hw : 1 < (2:ℝ)^(r-1) := one_lt_pow₀ (by norm_num) (by omega)
    have hC : 0 < C r := (by norm_num : (0:ℝ) < 1/2).trans (half_lt_C hr)
    have hρ : (1/2:ℝ)^(k-M) ≤ model p r k / model p r M := by
      have h := (SignFiberCrossing.ratio_bounds hp hw
        (show 0 < 2 * C r by positivity) M (k-M)).1
      rw [Nat.add_sub_of_le hl, ← D_eq, ← D_eq] at h
      exact (pow_le_pow_left₀ (by norm_num)
        (SignFiberCenter.half_lt_factor p hw _).le (k-M)).trans h
    have hpos : 0 < model p r M := D_pos _ hr _
    rw [le_div_iff₀ hpos, mul_comm] at hρ
    exact (mul_lt_mul_of_pos_right hc.lower (by positivity)).trans_le hρ

/-- The edge uses A times the finite grid whereas the crossing uses D.
This equality keeps the finite-order correction explicit. -/
theorem weight_eq (a : ℕ) (m R : ℕ → ℕ) (j : ℤ) {n : ℕ}
    (hr : 4 ≤ R n) (hk : 0 < shift (m (R n)) j) :
    SignFiberShape.A * grid a m R j n =
      ((R n : ℝ) - 3) / (R n : ℝ) * model (q a) (R n) (shift (m (R n)) j) := by
  have hr' : (4:ℝ) ≤ R n := by exact_mod_cast hr
  have h₀ : 0 < (R n:ℝ) := by linarith
  have h₃ : 0 < (R n:ℝ) - 3 := by linarith
  rw [grid, score_eq_T _ _ hk, model, D, C, SignFiberShape.A]
  field_simp

theorem finite_lower {n : ℕ} (j : ℤ) (hr : 6 ≤ R n)
    (hc : IsCrossing (model (q a) (R n)) (m (R n))) (hk : 0 < shift (m (R n)) j) :
    (1/4:ℝ) * (1/2:ℝ)^j.toNat < SignFiberShape.A * grid a m R j n := by
  have hr' : (6:ℝ) ≤ R n := by exact_mod_cast hr
  have hρ : (1/2:ℝ) ≤ ((R n : ℝ) - 3) / (R n : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hl := model_lower (q_strictMono a) (by omega : 4 ≤ R n) hc hk
  rw [show shift (m (R n)) j - m (R n) = j.toNat by unfold shift; omega] at hl
  rw [weight_eq a m R j (by omega) hk,
    show (1/4:ℝ) = (1/2)*(1/2) by norm_num, mul_assoc]
  exact (mul_lt_mul_of_pos_left hl (by norm_num : (0:ℝ) < 1/2)).trans_le
    (mul_le_mul_of_nonneg_right hρ (D_pos _ (by omega : 4 ≤ R n) _).le)

theorem sample_growth (hc : AtCenter (q a) m) (hr : Tendsto R atTop atTop) (j : ℤ) :
    Tendsto (fun n => shift (m (R n)) j) atTop atTop := by
  have hm : Tendsto m atTop atTop :=
    SignFiberLocation.crossing_atTop (q_strictMono a) (hc.mono fun _ h => Or.inr h)
  exact (SignFiberShift.index_atTop hm j).comp hr

theorem eventual_lower (hc : AtCenter (q a) m) (hr : Tendsto R atTop atTop) (j : ℤ) :
    ∀ᶠ n in atTop, (1/4:ℝ) * (1/2:ℝ)^j.toNat < SignFiberShape.A * grid a m R j n := by
  filter_upwards [hr.eventually (eventually_ge_atTop 6), hr.eventually hc,
    (sample_growth hc hr j).eventually (eventually_gt_atTop 0)] with n hn hcn hkn
  exact finite_lower j hn hcn hkn

/-- Supplies the lower-bound hypothesis in SignFiberEdgeLimit.edge_limit_of_exp. -/
theorem exp_le (hc : AtCenter (q a) m) (hr : Tendsto R atTop atTop) (j : ℤ) (hc' : 0 < c) :
    ∀ᶠ n in atTop, exp (-c * (shift (m (R n)) j : ℝ) / 2) ≤
      SignFiberShape.A * grid a m R j n := by
  have ht : Tendsto (fun n => (shift (m (R n)) j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (sample_growth hc hr j)
  have he := Real.tendsto_exp_atBot.comp ((ht.const_mul_atTop_of_neg
    (neg_neg_of_pos hc')).atBot_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [eventual_lower hc hr j, he.eventually
    (gt_mem_nhds (show (0:ℝ) < (1/4:ℝ) * (1/2:ℝ)^j.toNat by positivity))] with n hn hn'
  exact (hn'.trans hn).le

end GrossCrossings.Directional.SignFiberEdgeWeight
