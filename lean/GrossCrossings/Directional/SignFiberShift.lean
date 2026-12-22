import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fixed shifts of the endpoint in the finite prime product

The prime number theorem for a zero-based enumeration is an input.
For any fixed integer shift we keep the exact change of index, including
the truncation to zero for the finitely many negative indices.
-/

namespace GrossCrossings.Directional.SignFiberShift

open Filter Topology Real

variable {m p : ℕ → ℕ} {d : ℝ}

/-- A fixed integer shift preserves divergence, without any monotonicity
assumption on the original index sequence. -/
theorem index_atTop (hm : Tendsto m atTop atTop) (j : ℤ) :
    Tendsto (fun r ↦ ((m r : ℤ) + j).toNat) atTop atTop := by
  refine tendsto_atTop.mpr fun n ↦ ?_
  filter_upwards [hm.eventually_ge_atTop (n + j.natAbs)] with r hr
  omega

private theorem cast_shift (hm : Tendsto m atTop atTop) (j : ℤ) :
    ∀ᶠ r in atTop, (((m r : ℤ) + j).toNat : ℝ) + 1 =
      (m r : ℝ) + ((j : ℝ) + 1) := by
  filter_upwards [hm.eventually_ge_atTop j.natAbs] with r hr
  have h : 0 ≤ (m r : ℤ) + j := by omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h, Int.cast_add, Int.cast_natCast, add_assoc]

private theorem one_add_small {x y : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop atTop) (hy : Tendsto y atTop (𝓝 a)) :
    Tendsto (fun r ↦ (x r + y r) / x r) atTop (𝓝 1) := by
  have h : Tendsto (fun r ↦ 1 + y r / x r) atTop (𝓝 1) := by
    simpa only [add_zero] using (hy.div_atTop hx).const_add 1
  refine h.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with r hr
  rw [add_div, div_self hr.ne']

/-- Translation by a constant preserves the asymptotic scale x log x. -/
theorem translate_scale {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (b : ℝ) :
    Tendsto (fun r ↦ ((x r + b) * log (x r + b)) / (x r * log (x r)))
      atTop (𝓝 1) := by
  have ha := one_add_small hx (tendsto_const_nhds (x := b))
  have hb := one_add_small (tendsto_log_atTop.comp hx)
    ((tendsto_log_comp_add_sub_log b).comp hx)
  simpa only [Function.comp_apply, add_sub_cancel, div_mul_div_comm, mul_one] using ha.mul hb

/-- A shifted endpoint has the same prime asymptotic on the original scale. -/
theorem shift_asymptotic
    (hp : Tendsto (fun i : ℕ ↦ (p i : ℝ) / (((i : ℝ) + 1) * log ((i : ℝ) + 1)))
      atTop (𝓝 1))
    (hm : Tendsto m atTop atTop) (j : ℤ) :
    Tendsto (fun r ↦ (p ((m r : ℤ) + j).toNat : ℝ) /
      ((m r : ℝ) * log (m r : ℝ))) atTop (𝓝 1) := by
  have hx : Tendsto (fun r ↦ (m r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hy := index_atTop hm j
  have ht := (hp.comp hy).mul (translate_scale hx ((j : ℝ) + 1))
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [cast_shift hm j, hy.eventually_gt_atTop 0] with r he hi
  have hn : 0 < (((m r : ℤ) + j).toNat : ℝ) := Nat.cast_pos.mpr hi
  have h1 : 1 < (((m r : ℤ) + j).toNat : ℝ) + 1 := lt_add_of_pos_left _ hn
  have h2 := mul_pos (zero_lt_one.trans h1) (log_pos h1)
  dsimp only [Function.comp_apply]
  rw [← he, ← mul_div_assoc, div_mul_cancel₀ _ h2.ne']

/-- The real value of the prime tends to infinity along the shifted indices. -/
theorem shift_prime
    (hp : Tendsto (fun i : ℕ ↦ (p i : ℝ) / (((i : ℝ) + 1) * log ((i : ℝ) + 1)))
      atTop (𝓝 1))
    (hm : Tendsto m atTop atTop) (j : ℤ) :
    Tendsto (fun r ↦ (p ((m r : ℤ) + j).toNat : ℝ)) atTop atTop := by
  have hx : Tendsto (fun r ↦ (m r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have ha := hx.atTop_mul_atTop₀ (tendsto_log_atTop.comp hx)
  refine ((shift_asymptotic hp hm j).pos_mul_atTop zero_lt_one ha).congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0] with r hr
  exact div_mul_cancel₀ _ hr.ne'

/-- The order-dependent numerator can be used at every fixed shift. -/
theorem shift_ratio
    (hp : Tendsto (fun i : ℕ ↦ (p i : ℝ) / (((i : ℝ) + 1) * log ((i : ℝ) + 1)))
      atTop (𝓝 1))
    (hm : Tendsto m atTop atTop)
    (hd : Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (r - 1) /
      ((m r : ℝ) * log (m r : ℝ))) atTop (𝓝 d)) (j : ℤ) :
    Tendsto (fun r : ℕ ↦ (2 : ℝ) ^ (r - 1) / (p ((m r : ℤ) + j).toNat : ℝ))
      atTop (𝓝 d) := by
  have hx : Tendsto (fun r ↦ (m r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have ha := hx.atTop_mul_atTop₀ (tendsto_log_atTop.comp hx)
  have ht := hd.div (shift_asymptotic hp hm j) one_ne_zero
  rw [div_one] at ht
  refine ht.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0] with r hr
  exact div_div_div_cancel_right₀ hr.ne' _ _

end GrossCrossings.Directional.SignFiberShift
