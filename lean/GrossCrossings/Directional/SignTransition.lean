import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A numerical certificate for the Poisson divergence test

The root in Section 1 of `poisson-second-order.md` is unique. Two integer
power comparisons certify the published bracket without evaluating any
logarithms. The final exponential bounds use seven Taylor terms.
-/

namespace GrossCrossings.Directional.SignTransition

open Real Set

noncomputable def f (x : ℝ) : ℝ := (1 + x) * log (1 + x) - x * log x

private theorem derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt f (log (1 + x) - log x) x := by
  have h := (hasDerivAt_id' x).const_add 1
  have hn : 1 + x ≠ 0 := by positivity
  have hd := (h.mul (h.log hn)).sub ((hasDerivAt_id' x).mul (hasDerivAt_log hx.ne'))
  simp only [one_div, one_mul, mul_inv_cancel₀ hn, mul_inv_cancel₀ hx.ne',
    add_sub_add_right_eq_sub] at hd
  exact hd

private theorem continuous : ContinuousOn f (Ioi 0) :=
  fun _ hx ↦ (derivative hx).continuousAt.continuousWithinAt

theorem increasing : StrictMonoOn f (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) continuous
  intro x hx
  have h : 0 < x := interior_subset hx
  rw [(derivative h).deriv]
  exact sub_pos.mpr (log_lt_log h (by linarith))

/-- Integer powers give the sign of the transcendental comparison. -/
theorem scaled_gap (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (b : ℝ) * (f (a / (b : ℝ)) - log 2) =
    log (((a+b)^(a+b) : ℕ) : ℝ) - log ((2^b * a^a * b^b : ℕ) : ℝ) := by
  have hp : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have h : 1 + a / (b : ℝ) = ((a : ℝ) + b) / b := by field_simp; ring
  simp only [f, h, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow, Nat.cast_add]
  field_simp
  ring

private theorem compare_logs {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    log (a : ℝ) < log (b : ℝ) :=
  log_lt_log (Nat.cast_pos.mpr ha) (Nat.cast_lt.mpr hab)

set_option exponentiation.threshold 130000 in
theorem bracket :
    f (29381 / 100000) < log 2 ∧ log 2 < f (29382 / 100000) := by
  have lo : (29381+100000)^(29381+100000) < 2^100000 * 29381^29381 * 100000^100000 := by
    decide +kernel
  have hi : 2^100000 * 29382^29382 * 100000^100000 < (29382+100000)^(29382+100000) := by
    decide +kernel
  have below := sub_neg.mpr (compare_logs (by positivity) lo)
  have above := sub_pos.mpr (compare_logs (by positivity) hi)
  rw [← scaled_gap 29381 100000 (by decide) (by decide)] at below
  rw [← scaled_gap 29382 100000 (by decide) (by decide)] at above
  norm_cast at below above
  constructor <;> linarith

private theorem log_bounds {d : ℝ} (hl : 29381 / 100000 ≤ d)
    (hu : d ≤ 29382 / 100000) :
    -(532 / 1000) < log (2*d) ∧ log (2*d) < -(531 / 1000) := by
  have hp : 0 < 2*d := by linarith
  have l := (abs_le.mp (exp_bound (x := -(532 / 1000)) (by norm_num) (n := 7)
    (by decide))).2
  have u := (abs_le.mp (exp_bound (x := -(531 / 1000)) (by norm_num) (n := 7)
    (by decide))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at l u
  rw [lt_log_iff_exp_lt hp, log_lt_iff_lt_exp hp]
  constructor <;> linarith

/-- The root and both published intervals. This concerns the constant,
not the claim that the divergence criterion is necessary. -/
theorem root :
    ∃ d : ℝ, 0 < d ∧ f d = log 2 ∧ (∀ x : ℝ, 0 < x → f x = log 2 → x = d) ∧
      29381 / 100000 < d ∧ d < 29382 / 100000 ∧
      -(532 / 1000) < log (2*d) ∧ log (2*d) < -(531 / 1000) := by
  have h : Icc (29381 / 100000 : ℝ) (29382 / 100000) ⊆ Ioi 0 :=
    fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  obtain ⟨d, hd, he⟩ := intermediate_value_Icc (by norm_num) (continuous.mono h)
    (show log 2 ∈ Icc _ _ from ⟨bracket.1.le, bracket.2.le⟩)
  refine ⟨d, h hd, he, fun x hx ex ↦ increasing.injOn hx (h hd) (ex.trans he.symm),
    lt_of_le_of_ne hd.1 ?_, lt_of_le_of_ne hd.2 ?_, log_bounds hd.1 hd.2⟩
  · exact fun heq ↦ bracket.1.ne ((congrArg f heq).trans he)
  · exact fun heq ↦ bracket.2.ne (he.symm.trans (congrArg f heq))

end GrossCrossings.Directional.SignTransition
