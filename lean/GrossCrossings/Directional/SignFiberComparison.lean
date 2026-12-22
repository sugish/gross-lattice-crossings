import GrossCrossings.Directional.SignFiberCrossing
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Finite comparison of the prime product with a logarithmic sum

Changing the scale in a single numerator costs at most the distance
between the two logarithmic scales. The other error comes from replacing
p + 1 by p. Its Cesàro mean vanishes for every strictly increasing sequence.
-/

namespace GrossCrossings.Directional.SignFiberComparison

open Finset Real Filter Topology SignFiberCrossing

variable {x y c : ℝ} {p : ℕ → ℕ}

private theorem log_ratio (hx : 0 < x) (hc : 0 < c) :
    log (1 + c / x) = log (x + c) - log x := by
  rw [← log_div (by positivity) hx.ne', add_div, div_self hx.ne']

private theorem ordered (hx : 0 < x) (hxy : x ≤ y) (hc : 0 < c) :
    |log (1 + c / x) - log (1 + c / y)| ≤ |log x - log y| := by
  have hy := hx.trans_le hxy
  have h₁ : log (1 + c / y) ≤ log (1 + c / x) :=
    log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_left hc.le hx hxy) 1)
  rw [abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonpos (sub_nonpos.mpr (log_le_log hx hxy)),
    log_ratio hx hc, log_ratio hy hc]
  linarith only [log_le_log (add_pos hx hc) (add_le_add_left hxy c)]

theorem change_scale (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    |log (1 + c / x) - log (1 + c / y)| ≤ |log (x / y)| := by
  rw [log_div hx.ne' hy.ne']
  rcases le_total x y with h | h
  · exact ordered hx h hc
  · rw [abs_sub_comm, abs_sub_comm (log x)]
    exact ordered hy h hc

theorem local_bound (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    |log ((x + c) / (x + 1)) - log (1 + c / y)| ≤
      |log (x / y)| + log (1 + 1 / x) := by
  have he : log ((x + c) / (x + 1)) - log (1 + c / y) =
      (log (1 + c / x) - log (1 + c / y)) - log (1 + 1 / x) := by
    rw [log_div (by positivity) (by positivity), log_ratio hx hc, log_ratio hx one_pos]
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add (change_scale hx hy hc) ?_)
  exact le_of_eq (abs_of_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))))

/-- This estimate is finite and does not require any prime number theorem. -/
theorem comparison {m : ℕ} {d : ℝ} (hp : ∀ i, 0 < p i) (hm : 2 ≤ m) (hd : 0 < d) :
    |log (P p (d * m * log m) m) / m -
        (∑ i ∈ range m, log (1 + d * m / ((i : ℝ) + 1))) / m| ≤
      (∑ i ∈ range m, |log ((p i : ℝ) / (((i : ℝ) + 1) * log m))|) / m +
        (∑ i ∈ range m, log (1 + 1 / (p i : ℝ))) / m := by
  have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have hl := log_pos hm'
  have hn : ∀ i ∈ range m, ((p i : ℝ) + d * m * log m) / ((p i : ℝ) + 1) ≠ 0 :=
    fun i _ => by have := hp i; positivity
  rw [P, log_prod hn, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)), ← add_div,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun i _ => ?_
  have h := local_bound (Nat.cast_pos.mpr (hp i) : 0 < (p i : ℝ))
    (show 0 < ((i : ℝ) + 1) * log m by positivity)
    (show 0 < d * m * log m by positivity)
  rwa [mul_div_mul_right _ _ hl.ne'] at h

/-- Strict growth alone suffices for the denominator correction. -/
theorem correction_tendsto (hp : StrictMono p) :
    Tendsto (fun m : ℕ => (∑ i ∈ range m, log (1 + 1 / (p i : ℝ))) / m)
      atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => (p i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop
  have hu : Tendsto (fun i : ℕ => (1 : ℝ) + 1 / (p i : ℝ)) atTop (𝓝 1) := by
    simpa only [one_div, add_zero, Pi.inv_apply] using h.inv_tendsto_atTop.const_add 1
  have ht := (hu.log one_ne_zero).cesaro
  simpa only [log_one, div_eq_inv_mul] using ht

end GrossCrossings.Directional.SignFiberComparison
