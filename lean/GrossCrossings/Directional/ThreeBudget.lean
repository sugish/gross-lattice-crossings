import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic budget for the simultaneous selector

With zero-based indexing the first odd prime is q 0. We extend the
budget to m = 0 by a 0 = 4, so the same recurrence holds at every step.
The uniform lower bound for the corrected Euler product uses growth
of the moduli in addition to the local lower bound three.
-/

namespace GrossCrossings.Directional.ThreeBudget

open Finset

noncomputable section

def factor (x : ℝ) : ℝ := (x^2 - 1) / (x^3 - 1)

theorem factor_pos {x : ℝ} (hx : 3 ≤ x) : 0 < factor x :=
  div_pos (sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < x) (by decide : 2 ≠ 0)))
    (sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < x) (by decide : 3 ≠ 0)))

theorem inverse_factor {x : ℝ} (hx : 3 ≤ x) :
    (x + 1 / (x + 1)) * factor x = 1 := by
  have hx1 : 0 < x + 1 := by linarith
  have hx3 : 0 < x^3 - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < x) (by decide))
  unfold factor
  field_simp
  ring

theorem corrected_factor {x : ℝ} (hx : 3 ≤ x) :
    x * factor x = 1 - 1 / (x^2 + x + 1) := by
  have hxd : 0 < x^2 + x + 1 := by nlinarith
  have hx3 : 0 < x^3 - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < x) (by decide))
  unfold factor
  field_simp
  ring

theorem factor_bounds {x : ℝ} (hx : 3 ≤ x) :
    12/13 ≤ x * factor x ∧ x * factor x ≤ 1 := by
  have hd : 13 ≤ x^2 + x + 1 := by nlinarith
  rw [corrected_factor hx]
  have hu := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 13) hd
  have hl := one_div_pos.mpr (show 0 < x^2 + x + 1 by linarith)
  constructor <;> linarith

variable {q : ℕ → ℕ}

/-- At m ≥ 1 this equals the product divided by the square of 2^(m-1). -/
def a (q : ℕ → ℕ) (m : ℕ) : ℝ :=
  (4 / 4^m) * ∏ i ∈ range m, factor (q i)

theorem a_eq (q : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    a q m = (∏ i ∈ range m, factor (q i)) / ((2 : ℝ)^(m-1))^2 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [a, Nat.succ_sub_one, pow_succ, ← pow_mul, mul_comm m 2, pow_mul,
      show (2 : ℝ)^2 = 4 by norm_num]
    field_simp

theorem a_pos (hq : ∀ i, 3 ≤ q i) (m : ℕ) : 0 < a q m := by
  apply mul_pos (by positivity)
  exact prod_pos fun i _ => factor_pos (by exact_mod_cast hq i)

theorem a_succ (q : ℕ → ℕ) (m : ℕ) :
    a q (m+1) = (a q m / 4) * factor (q m) := by
  rw [a, a, pow_succ, prod_range_succ]
  ring

theorem ratio (hq : ∀ i, 3 ≤ q i) (m : ℕ) :
    a q m / a q (m+1) = 4 * ((q m : ℝ) + 1 / (q m + 1)) := by
  apply (div_eq_iff (a_pos hq _).ne').mpr
  rw [a_succ]
  have h := inverse_factor (show (3 : ℝ) ≤ q m by exact_mod_cast hq m)
  calc
    _ = a q m * (((q m : ℝ) + 1 / (q m + 1)) * factor (q m)) := by rw [h,mul_one]
    _ = _ := by ring

/-- This has the exact type of the step premise of ThreeSelector.choose_prefix. -/
theorem step {K : ℕ} (hq : ∀ i, 3 ≤ q i) :
    ∀ i < K, 12 * a q (i+1) ≤ a q i := by
  intro i _
  apply (le_div_iff₀ (a_pos hq (i+1))).mp
  rw [ratio hq]
  have h : (3 : ℝ) ≤ q i := by exact_mod_cast hq i
  linarith [show 0 < (1 : ℝ) / (q i + 1) by positivity]

/-- Normalized Euler product, with the leading reciprocal moduli removed. -/
def correction (q : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∏ i ∈ range m, ((q i : ℝ) * factor (q i))

theorem correction_bounds (hq : ∀ i, 3 ≤ q i) (m : ℕ) :
    (12/13 : ℝ)^m ≤ correction q m ∧ correction q m ≤ 1 := by
  induction m with
  | zero => simp [correction]
  | succ m ih =>
    obtain ⟨hlo,hhi⟩ := factor_bounds (show (3 : ℝ) ≤ q m by exact_mod_cast hq m)
    have hp : 0 ≤ (12/13 : ℝ)^m := by positivity
    rw [pow_succ, correction, prod_range_succ]
    exact ⟨mul_le_mul ih.1 hlo (by norm_num) (hp.trans ih.1),
      mul_le_one₀ ih.2 ((by norm_num : (0:ℝ) ≤ 12/13).trans hlo) hhi⟩

/-- The total loss is bounded by a telescoping series for growing orders. -/
theorem correction_lower (hg : ∀ i, i + 3 ≤ q i) (m : ℕ) :
    2/3 + 1/((m : ℝ) + 3) ≤ correction q m := by
  have hq (i : ℕ) : 3 ≤ q i := le_trans (by omega) (hg i)
  induction m with
  | zero => norm_num [correction]
  | succ m ih =>
    have hx : (m : ℝ) + 3 ≤ q m := by exact_mod_cast hg m
    have hx3 : (3 : ℝ) ≤ q m := by exact_mod_cast hq m
    have hden : ((m : ℝ) + 3) * (m + 4) ≤ (q m : ℝ)^2 + q m + 1 := by
      nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ m + 3) hx]
    have hd := one_div_le_one_div_of_le (by positivity) hden
    have hc := (correction_bounds hq m).2
    have he : 1 / (((m : ℝ) + 3) * (m + 4)) = 1 / (m + 3) - 1 / (m + 4) := by
      field_simp
      ring
    rw [he] at hd
    have hmul := mul_le_of_le_one_left
      (by positivity : (0 : ℝ) ≤ 1 / ((q m : ℝ)^2 + q m + 1)) hc
    rw [correction, prod_range_succ, corrected_factor hx3, Nat.cast_succ]
    change 2/3 + 1/((m : ℝ) + 1 + 3) ≤
      correction q m * (1 - 1 / ((q m : ℝ)^2 + q m + 1))
    rw [show (m : ℝ) + 1 + 3 = m + 4 by ring, mul_sub, mul_one]
    linarith only [ih, hd, hmul]

theorem scaled_eq (q : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    a q m * (((2 : ℝ)^(m-1))^2 * ∏ i ∈ range m, (q i : ℝ)) = correction q m := by
  rw [a_eq q hm, correction, prod_mul_distrib]
  field_simp

/-- For strictly increasing orders starting at three or above, the budget is
within a fixed factor of 1 / (M² ∏ qᵢ). -/
theorem scaled_bounds (h0 : 3 ≤ q 0) (hg : StrictMono q) {m : ℕ} (hm : 1 ≤ m) :
    a q m * (((2 : ℝ)^(m-1))^2 * ∏ i ∈ range m, (q i : ℝ)) ∈ Set.Icc (2/3 : ℝ) 1 := by
  have hq (i : ℕ) : i + 3 ≤ q i := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      exact (Nat.succ_le_succ ih).trans (hg (Nat.lt_succ_self i))
  rw [scaled_eq q hm]
  refine ⟨le_trans ?_ (correction_lower hq m),
    (correction_bounds (fun i => le_trans (by omega) (hq i)) m).2⟩
  exact le_add_of_nonneg_right (by positivity)

end

end GrossCrossings.Directional.ThreeBudget
