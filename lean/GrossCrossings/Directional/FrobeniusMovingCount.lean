import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting dyadic scales in a moving interval

The ratio of the largest and smallest admissible values is at most
the square of the parameter. Taking logarithms removes the moving
center of the interval, even when some intermediate scales are absent.
-/

namespace GrossCrossings.Directional.FrobeniusMovingCount

noncomputable def K : ℝ := 1 + 2 / Real.log 2

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem K_nonneg : 0 ≤ K :=
  add_nonneg zero_le_one (div_nonneg (by norm_num) log_two_pos.le)

/-- The number of dyadic scales in `[1, k²]` is uniform in `Y`. -/
theorem count {Y : ℝ} {k : ℕ} (hY : 0 < Y) (hk : 0 < k) (S : Finset ℕ)
    (h : ∀ i ∈ S, 1 ≤ Y / 2 ^ i ∧ Y / 2 ^ i ≤ (k : ℝ)^2) :
    (S.card : ℝ) ≤ K * (1 + Real.log k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog := Real.log_nonneg hk'
  rcases S.eq_empty_or_nonempty with he | hs
  · rw [he, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg K_nonneg (by positivity)
  let a := S.min' hs
  let b := S.max' hs
  have hb := Real.log_le_log zero_lt_one (h b (S.max'_mem hs)).1
  have ha := Real.log_le_log (by positivity) (h a (S.min'_mem hs)).2
  rw [Real.log_one, Real.log_div hY.ne' (by positivity), Real.log_pow] at hb
  rw [Real.log_div hY.ne' (by positivity), Real.log_pow, Real.log_pow] at ha
  have hab : a ≤ b := S.min'_le b (S.max'_mem hs)
  have hsub : S ⊆ Finset.Icc a b := fun i hi =>
    Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hcard' : (S.card : ℝ) + a ≤ (b : ℝ) + 1 := by
    exact_mod_cast (show S.card + a ≤ b+1 by omega)
  have hgap : (b : ℝ) - a ≤ 2 * Real.log k / Real.log 2 := by
    rw [le_div_iff₀ log_two_pos]
    norm_num at ha
    linarith
  unfold K
  rw [mul_add, mul_one, add_mul, one_mul, div_mul_eq_mul_div]
  linarith [div_nonneg (show (0:ℝ) ≤ 2 by norm_num) log_two_pos.le]

end GrossCrossings.Directional.FrobeniusMovingCount
