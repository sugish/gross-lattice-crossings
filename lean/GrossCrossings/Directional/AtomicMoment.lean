import GrossCrossings.Directional.AtomicPrimitive
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Moments beyond the critical exponent

We group the multiplier sum by the height h of a shortest relation.
The arithmetic and geometric inputs are a limit at each fixed height
and a uniform upper bound. This file proves convergence of the
primitive shell series and justifies summing the height-wise limits.
-/

open Filter Topology Real
open GrossCrossings.Directional.AtomicHeight
open GrossCrossings.Directional.AtomicPrimitive

namespace GrossCrossings.Directional.AtomicMoment

/-- The two signed corners at height one account for the subtraction. -/
noncomputable def term (t : ℝ) (h : ℕ) : ℝ :=
  ((4 * h.totient - (if h = 1 then 2 else 0) : ℕ) : ℝ) * (h : ℝ) ^ (-t)

/-- The coefficient is the actual number of primitive pairs in the
signed box at height h. -/
theorem term_eq_shell (t : ℝ) {h M : ℕ} (hh : 1 ≤ h) (hm : h ≤ M) :
    term t h = (((primBox M).filter fun v => height v = h).card : ℝ) *
      (h : ℝ) ^ (-t) := by
  rw [primitive_shell_card hh hm]
  rfl

theorem term_nonneg (t : ℝ) (h : ℕ) : 0 ≤ term t h := by
  unfold term
  positivity

theorem term_le (t : ℝ) (h : ℕ) :
    term t h ≤ 4 * (h : ℝ) ^ (-t + 1) := by
  unfold term
  have hc : ((4 * h.totient - (if h = 1 then 2 else 0) : ℕ) : ℝ) ≤ 4 * (h : ℝ) := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 4 (Nat.totient_le h))
  calc
    _ ≤ 4 * (h : ℝ) * (h : ℝ) ^ (-t) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      by_cases h0 : h = 0
      · subst h
        rw [Nat.cast_zero, mul_zero, zero_mul]
        positivity
      · rw [Real.rpow_add_one (by exact_mod_cast h0 : (h : ℝ) ≠ 0)]
        exact le_of_eq (by ring)

/-- Convergence of the limiting moment constant with a real exponent. -/
theorem term_summable {t : ℝ} (ht : 2 < t) : Summable (term t) := by
  have hs : Summable (fun h : ℕ => (h : ℝ) ^ (-t + 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact Summable.of_nonneg_of_le (term_nonneg t) (term_le t) (hs.mul_left 4)

/-- At fixed height the limit is the primitive shell weight. A common
envelope for all heights is needed only for sufficiently late indices.
The filter may in particular select primes or a subsequence of primes. -/
theorem moment_limit {ι : Type*} {l : Filter ι} {f : ι → ℕ → ℝ}
    {d : ℕ} {s C : ℝ} (hd : 0 < d) (hs : 2 / (d : ℝ) < s)
    (hlim : ∀ h, Tendsto (fun n => f n h) l (𝓝 (term (d*s) h)))
    (hbound : ∀ᶠ n in l, ∀ h, 0 ≤ f n h ∧ f n h ≤ C * term (d*s) h) :
    Tendsto (fun n => ∑' h, f n h) l (𝓝 (∑' h, term (d*s) h)) := by
  have ht : 2 < (d : ℝ) * s := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mp hs
  refine tendsto_tsum_of_dominated_convergence ((term_summable ht).mul_left C) hlim ?_
  filter_upwards [hbound] with n hn
  intro h
  rw [Real.norm_of_nonneg (hn h).1]
  exact (hn h).2

end GrossCrossings.Directional.AtomicMoment
