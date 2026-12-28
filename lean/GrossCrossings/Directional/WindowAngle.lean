import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The angular weight on a fixed domain

The signed log coordinates w of the partial correlations give a
density relative to ordinary Lebesgue measure. This file bounds the
finite product appearing in that density and recovers ordinary angles.
The Haar change of variables is a separate input, documented in
paper/gross-minima/window-angles-v17.md.
-/

namespace GrossCrossings.Directional.WindowAngle

open Real Filter Topology MeasureTheory

noncomputable section

/-- The multiplier converting a signed log coordinate to a correlation. -/
def psi (t : ℝ) : ℝ :=
  if t = 0 then 1 else √((1 - exp (-(2 * t))) / (2 * t))

theorem psi_bounds {t : ℝ} (ht : 0 ≤ t) :
    exp (-t) ≤ psi t ∧ psi t ≤ 1 := by
  rcases ht.eq_or_lt with h | h
  · simp [psi, ← h]
  rw [psi, if_neg h.ne']
  have hp : 0 < 2 * t := by positivity
  have he : exp (-(2 * t)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
  have hnon : 0 ≤ (1 - exp (-(2 * t))) / (2 * t) := div_nonneg (sub_nonneg.mpr he) hp.le
  constructor
  · rw [Real.le_sqrt (exp_pos _).le hnon, le_div_iff₀ hp, sq, ← exp_add,
      show -t + -t = -(2 * t) by ring]
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * t))
      (exp_pos (-(2 * t))).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h₁
    linarith
  · rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, (div_le_iff₀ hp).mpr (by linarith [Real.add_one_le_exp (-(2 * t))])⟩

theorem psi_pos {t : ℝ} (ht : 0 ≤ t) : 0 < psi t :=
  (exp_pos _).trans_le (psi_bounds ht).1

theorem psi_identity {t : ℝ} (ht : 0 ≤ t) :
    2 * t * psi t ^ 2 = 1 - exp (-(2 * t)) := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  have hp : 0 < 2 * t := by positivity
  have he : exp (-(2 * t)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
  rw [psi, if_neg h.ne', Real.sq_sqrt (div_nonneg (sub_nonneg.mpr he) hp.le)]
  exact mul_div_cancel₀ _ hp.ne'

theorem psi_measurable : Measurable psi := by
  unfold psi
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (by fun_prop)

/-- The column labels are zero based. -/
abbrev Pair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

variable {n : ℕ}

def row (p : Pair n) : ℝ := (p.val.1.val : ℝ) + 1

theorem row_bounds (p : Pair n) : 0 ≤ row p ∧ row p + 1 ≤ (n : ℝ) := by
  have h : p.val.1.val + 1 + 1 ≤ n := Nat.succ_le_of_lt
    (lt_of_le_of_lt (Nat.succ_le_of_lt p.property) p.val.2.isLt)
  unfold row
  exact ⟨by positivity, by exact_mod_cast h⟩

/-- One scalar factor of the unnormalized angular density. -/
def factor (r t : ℝ) : ℝ := exp (r * t) / psi t

theorem factor_bounds {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    1 ≤ factor r t ∧ factor r t ≤ exp ((r + 1) * t) := by
  rw [factor, le_div_iff₀ (psi_pos ht), div_le_iff₀ (psi_pos ht), one_mul]
  constructor
  · exact (psi_bounds ht).2.trans (Real.one_le_exp_iff.mpr (mul_nonneg hr ht))
  · have hh := mul_le_mul_of_nonneg_left (psi_bounds ht).1 (exp_pos ((r+1)*t)).le
    rwa [← exp_add, show (r+1)*t + -t = r*t by ring] at hh

/-- Density with the factors depending only on h removed. -/
def weight (h : ℝ) (w : Pair n → ℝ) : ℝ :=
  ∏ p, factor (row p) (h * w p ^ 2)

theorem weight_bounds {h : ℝ} (hh : 0 ≤ h) {w : Pair n → ℝ}
    (hw : ∑ p, w p ^ 2 ≤ 1) :
    1 ≤ weight h w ∧ weight h w ≤ exp (n * h) := by
  have hf (p : Pair n) := factor_bounds (row_bounds p).1 (mul_nonneg hh (sq_nonneg (w p)))
  constructor
  · exact Finset.one_le_prod fun p _ => (hf p).1
  · calc
      weight h w ≤ ∏ p, exp ((row p + 1) * (h * w p ^ 2)) :=
        Finset.prod_le_prod (fun p _ => zero_le_one.trans (hf p).1) (fun p _ => (hf p).2)
      _ = exp (∑ p, (row p + 1) * (h * w p ^ 2)) := (Real.exp_sum _ _).symm
      _ ≤ exp (n * h) := by
        apply exp_le_exp.mpr
        calc
          _ ≤ ∑ p, (n : ℝ) * (h * w p ^ 2) :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_right (row_bounds p).2 (mul_nonneg hh (sq_nonneg _))
          _ ≤ n * h := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh hw) (Nat.cast_nonneg _)

theorem weight_tendsto {w : Pair n → ℝ} (hw : ∑ p, w p ^ 2 ≤ 1) :
    Tendsto (fun h => weight h w) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hu : Tendsto (fun h : ℝ => exp (n * h)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (n : ℝ))).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0))).rexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (eventually_mem_nhdsWithin.mono fun _ h => (weight_bounds (le_of_lt h) hw).1)
    (eventually_mem_nhdsWithin.mono fun _ h => (weight_bounds (le_of_lt h) hw).2)

end

end GrossCrossings.Directional.WindowAngle
