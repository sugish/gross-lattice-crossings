import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential moments and weak tails

The sample consists of all integers in a half-open period. The bounds use
inclusive thresholds and do not require independence or a sign condition
on the summands.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusMarkov

/-- Exponential Markov inequality with the power coefficient made explicit.
Only the threshold, not the random variable, must be positive. -/
theorem moment_tail (q r : ℕ) (X : ℕ → ℝ) {A B u : ℝ} (ha : 0 < A) (hu : 0 < u)
    (h : ∑ t ∈ range q, Real.exp (X t / A) ≤ (q : ℝ) * B) :
    u ^ r * (((range q).filter fun t => u ≤ X t).card : ℝ) ≤
      (q : ℝ) * B * (r.factorial : ℝ) * A ^ r := by
  let S := (range q).filter fun t => u ≤ X t
  have hf : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hA : 0 < A ^ r := pow_pos ha r
  have hl : u ^ r ≤ Real.exp (u / A) * (r.factorial : ℝ) * A ^ r := by
    have hp := Real.pow_div_factorial_le_exp (u / A) (div_pos hu ha).le r
    rw [div_pow, div_le_iff₀ hf, div_le_iff₀ hA] at hp
    exact hp
  have hs : ∑ t ∈ S, Real.exp (X t / A) ≤ (q : ℝ) * B := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) h
    exact fun t _ _ => (Real.exp_pos _).le
  calc
    u ^ r * (S.card : ℝ) = ∑ _t ∈ S, u ^ r := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ S, Real.exp (X t / A) * (r.factorial : ℝ) * A ^ r := by
      apply sum_le_sum
      intro t ht
      have ht' := (mem_filter.mp ht).2
      have he := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht' ha.le)
      exact hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hf.le) hA.le)
    _ ≤ (q : ℝ) * B * (r.factorial : ℝ) * A ^ r := by
      rw [← sum_mul, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hf.le) hA.le

/-- The elementary union bound for three summands. -/
theorem three_card (q : ℕ) (X Y Z : ℕ → ℝ) (u : ℝ) :
    ((range q).filter fun t => u ≤ X t + Y t + Z t).card ≤
      ((range q).filter fun t => u / 3 ≤ X t).card +
      ((range q).filter fun t => u / 3 ≤ Y t).card +
      ((range q).filter fun t => u / 3 ≤ Z t).card := by
  let S (W : ℕ → ℝ) := (range q).filter fun t => u / 3 ≤ W t
  have hs : ((range q).filter fun t => u ≤ X t + Y t + Z t) ⊆ S X ∪ S Y ∪ S Z := by
    intro t ht
    obtain ⟨htq, hle⟩ := mem_filter.mp ht
    simp only [S, mem_union, mem_filter, htq, true_and]
    by_contra! h
    linarith [h.1.1, h.1.2, h.2]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- It suffices to check each weak bound at the single threshold `u / 3`. -/
theorem three_tail (q r : ℕ) (X Y Z : ℕ → ℝ) {u B₁ B₂ B₃ : ℝ} (hu : 0 < u)
    (hx : (u / 3) ^ r * (((range q).filter fun t => u / 3 ≤ X t).card : ℝ) ≤ B₁)
    (hy : (u / 3) ^ r * (((range q).filter fun t => u / 3 ≤ Y t).card : ℝ) ≤ B₂)
    (hz : (u / 3) ^ r * (((range q).filter fun t => u / 3 ≤ Z t).card : ℝ) ≤ B₃) :
    u ^ r * (((range q).filter fun t => u ≤ X t + Y t + Z t).card : ℝ) ≤
      (3 : ℝ) ^ r * (B₁ + B₂ + B₃) := by
  have hc := (Nat.cast_le (α := ℝ)).mpr (three_card q X Y Z u)
  rw [Nat.cast_add, Nat.cast_add] at hc
  have h := mul_le_mul_of_nonneg_left hc (pow_nonneg (div_pos hu (by norm_num : (0 : ℝ) < 3)).le r)
  rw [mul_add, mul_add] at h
  have hs := mul_le_mul_of_nonneg_left (h.trans (add_le_add (add_le_add hx hy) hz))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) r)
  rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at hs
  exact hs

/-- Uniform version with the common sample size kept on the right. -/
theorem three_tail_uniform (q r : ℕ) (X Y Z : ℕ → ℝ) {B₁ B₂ B₃ : ℝ}
    (hx : ∀ v : ℝ, 0 < v →
      v ^ r * (((range q).filter fun t => v ≤ X t).card : ℝ) ≤ (q : ℝ) * B₁)
    (hy : ∀ v : ℝ, 0 < v →
      v ^ r * (((range q).filter fun t => v ≤ Y t).card : ℝ) ≤ (q : ℝ) * B₂)
    (hz : ∀ v : ℝ, 0 < v →
      v ^ r * (((range q).filter fun t => v ≤ Z t).card : ℝ) ≤ (q : ℝ) * B₃)
    (u : ℝ) (hu : 0 < u) :
    u ^ r * (((range q).filter fun t => u ≤ X t + Y t + Z t).card : ℝ) ≤
      (q : ℝ) * ((3 : ℝ) ^ r * (B₁ + B₂ + B₃)) := by
  have hv : 0 < u / 3 := by positivity
  refine (three_tail q r X Y Z hu (hx _ hv) (hy _ hv) (hz _ hv)).trans_eq ?_
  ring

end GrossCrossings.Directional.FrobeniusMarkov
