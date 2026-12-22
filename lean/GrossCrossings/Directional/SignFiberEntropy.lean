import GrossCrossings.Directional.SignTransition

/-!
# The entropy limit of the comparison product

The forward difference of x log x differs from 1 + log (x+1)
by a number in [-1/(x+1),0]. Subtracting the two differences
before summing gives a uniform harmonic error, including the
singular endpoint i = 0. No prime asymptotic is used here.
-/

namespace GrossCrossings.Directional.SignFiberEntropy

open Finset Real Filter Topology

private noncomputable def g (x : ℝ) := x * log x

private theorem step {x : ℝ} (hx : 0 ≤ x) :
    1 - 1 / (x + 1) ≤ g (x + 1) - g x - log (x + 1) ∧
      g (x + 1) - g x - log (x + 1) ≤ 1 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [g]
  have ht : 0 < (x + 1) / x := by positivity
  have e : g (x + 1) - g x - log (x + 1) = x * log ((x + 1) / x) := by
    rw [log_div (by positivity) h.ne']
    unfold g
    ring
  rw [e]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ht) hx)
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)
  · refine le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) hx) ?_
    exact le_of_eq (by field_simp; ring)

private theorem point {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    |log (1 + a / (x + 1)) -
      ((g (a + (x + 1)) - g (a + x)) - (g (x + 1) - g x))| ≤ 1 / (x + 1) := by
  have he : 1 + a / (x + 1) = (a + x + 1) / (x + 1) := by field_simp; ring
  rw [he, log_div (by positivity) (by positivity), ← add_assoc]
  have hi := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < x + 1)
    (show x + 1 ≤ a + x + 1 by linarith)
  obtain ⟨h₁,h₂⟩ := step hx
  obtain ⟨h₃,h₄⟩ := step (add_nonneg ha hx)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem telescopes {d : ℝ} {m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    ∑ i ∈ range m, ((g (d * m + ((i : ℝ) + 1)) - g (d * m + i)) -
      (g ((i : ℝ) + 1) - g i)) = (m : ℝ) * SignTransition.f d := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu := sum_range_sub (fun i : ℕ => g (d * m + i)) m
  have hv := sum_range_sub (fun i : ℕ => g i) m
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at hu hv
  rw [sum_sub_distrib, hu, hv, show d * m + m = (1 + d) * (m : ℝ) by ring]
  unfold g SignTransition.f
  rw [log_mul (by positivity) hm'.ne', log_mul hd.ne' hm'.ne']
  ring

/-- The unnormalized error is at most the harmonic sum. -/
theorem error_harmonic {d : ℝ} {m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    |(∑ i ∈ range m, log (1 + d * (m:ℝ) / ((i:ℝ)+1))) - (m:ℝ) * SignTransition.f d| ≤
      ∑ i ∈ range m, (1:ℝ) / ((i:ℝ) + 1) := by
  rw [← telescopes hd hm, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => point (Nat.cast_nonneg i) (by positivity))

private theorem harmonic (m : ℕ) :
    ∑ i ∈ range m, (1:ℝ) / ((i:ℝ) + 1) ≤ log m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      simp
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have he := one_sub_inv_le_log_of_pos (by positivity : 0 < ((m:ℝ) + 1) / m)
    rw [inv_div, log_div (by positivity) hm.ne',
      show 1 - (m:ℝ) / (m + 1) = 1 / (m + 1) by field_simp; ring] at he
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith

/-- Explicit error in the average, uniform for all positive arguments. -/
theorem error {d : ℝ} {m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    |(∑ i ∈ range m, log (1 + d * (m:ℝ) / ((i:ℝ)+1))) / (m:ℝ) - SignTransition.f d| ≤
      (log m + 1) / (m : ℝ) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_sub' hm'.ne', abs_div, abs_of_pos hm']
  exact div_le_div_of_nonneg_right ((error_harmonic hd hm).trans (harmonic m)) hm'.le

/-- Logarithmic comparison sum at a fixed positive argument. -/
theorem limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun m : ℕ => (∑ i ∈ range m, log (1 + d * (m:ℝ) / ((i:ℝ)+1))) / (m:ℝ))
      atTop (𝓝 (SignTransition.f d)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun m : ℕ => log m / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hm
  have hb : Tendsto (fun m : ℕ => (log m + 1) / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using hlo.add (hm.const_div_atTop 1)
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ h => error hd h) hb

end GrossCrossings.Directional.SignFiberEntropy
