import GrossCrossings.Directional.SignFiberVerticalDecay
import GrossCrossings.Directional.SignFiberHorizontalExp

/-!
# Errors in the two-sided interior of the sign-count range

The number of free signs and the number of external coordinates each
exceed a fixed positive proportion of m. The horizontal and vertical
estimates use opposite sides of this condition and are kept separate.
-/

namespace GrossCrossings.Directional.SignFiberGateDecay

open Real Filter Topology SignFiberVerticalDecay SignFiberHorizontalExp

noncomputable section

def Δ (m k : ℕ) : ℝ := 4 * 3 ^ (m-k) / √((m-k).factorial : ℝ)

def η (k : ℕ) : ℝ := √(envelope 1 k)

theorem η_pos (k : ℕ) : 0 < η k := by
  unfold η envelope
  positivity

theorem envelope_div (k : ℕ) : envelope 1 k / η k = η k := by
  rw [div_eq_iff (η_pos k).ne', ← sq, η, Real.sq_sqrt (envelope_nonneg 1 k)]

variable {m k : ℕ → ℕ} {δ : ℝ}

theorem grows (hδ : 0 < δ) (hm : Tendsto m atTop atTop)
    (hl : ∀ᶠ n in atTop, δ * (m n : ℝ) ≤ (k n : ℝ)) :
    Tendsto k atTop atTop := by
  have ht := (tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hδ
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [ht.eventually_ge_atTop (b:ℝ),hl] with n hn hn'
  exact_mod_cast hn.trans hn'

theorem small (hδ : 0 < δ) (hm : Tendsto m atTop atTop)
    (hl : ∀ᶠ n in atTop, δ * (m n : ℝ) ≤ (k n : ℝ)) :
    Tendsto (fun n => (m n : ℝ) / 2 ^ k n) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt 1
    (by norm_num : (1:ℝ)<2)).comp (grows hδ hm hl)).div_const δ
  rw [zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [hl] with n hn
    rw [Function.comp_apply, pow_one, div_right_comm]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hδ).mpr (by rwa [mul_comm])) (by positivity)

theorem vertical (hδ : 0 < δ) (hm : Tendsto m atTop atTop)
    (hu : ∀ᶠ n in atTop, (k n : ℝ) ≤ (1-δ) * (m n : ℝ)) :
    Tendsto (fun n => (2:ℝ)^(m n-1) * Δ (m n) (k n)) atTop (𝓝 0) := by
  have hk : ∀ᶠ n in atTop, δ * (m n : ℝ) ≤ ((m n - k n : ℕ) : ℝ) := by
    filter_upwards [hu] with n hn
    have hle : k n ≤ m n := by
      have hmn := Nat.cast_nonneg (α := ℝ) (m n)
      exact_mod_cast (show (k n:ℝ) ≤ (m n:ℝ) by nlinarith)
    rw [Nat.cast_sub hle]
    linarith
  have ht := error_ratio (k := fun n => m n - k n) (P := fun n => (m n - k n).factorial)
    hδ (log 2) hm hk (Eventually.of_forall fun _ => le_rfl)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => by unfold Δ; positivity
  · refine Eventually.of_forall fun n => ?_
    rw [neg_mul, exp_neg, div_inv_eq_mul, mul_comm (log 2), exp_nat_mul,
      exp_log (by norm_num : (0:ℝ)<2), mul_comm ((2:ℝ)^(m n-1))]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le (m n) 1)) (by unfold Δ; positivity)

theorem horizontal (hδ : 0 < δ) (hm : Tendsto m atTop atTop)
    (hl : ∀ᶠ n in atTop, δ * (m n : ℝ) ≤ (k n : ℝ)) :
    Tendsto (fun n => η (k n)) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 63/64) (by norm_num)).comp (grows hδ hm hl)
  simpa only [η,envelope,Nat.cast_one, one_pow, mul_one, mul_zero,
    Function.comp_apply,Real.sqrt_zero] using (ht.const_mul 8).sqrt

end
end GrossCrossings.Directional.SignFiberGateDecay
