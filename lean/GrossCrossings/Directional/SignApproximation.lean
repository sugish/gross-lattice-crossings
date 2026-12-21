import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Approximating any positive threshold by integer moment orders

Choose a sufficiently large power of two and the first sample size
at which the target exceeds that power. The relative step tends to zero.
-/

open Real

namespace GrossCrossings.Directional.SignApproximation

private theorem step {x : ℝ} (hx : 0 < x) :
    (x + 1) * log (x + 1) - x * log x ≤ log (x + 1) + 1 := by
  have h := log_le_sub_one_of_pos (div_pos (by positivity : 0 < x + 1) hx)
  rw [log_div (by positivity) hx.ne', div_sub_one hx.ne'] at h
  have he := (le_div_iff₀ hx).mp h
  linarith

private theorem crosses {d : ℝ} (hd : 0 < d) (X : ℝ) (K : ℕ) :
    ∃ m : ℕ, K ≤ m ∧ X < d * ((m : ℝ) * log m) := by
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨m, hm⟩ := exists_nat_gt (X / (d * log 2))
  let L := max m (max K 2)
  have hm' : m ≤ L := le_max_left _ _
  have hl : 2 ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨L, le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  have hh := (div_lt_iff₀ (mul_pos hd h2)).mp (hm.trans_le (Nat.cast_le.mpr hm'))
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ L by exact_mod_cast hl)
  refine hh.trans_le ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hd.le

/-- Select an approximation strictly below the prescribed threshold. -/
theorem below {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (N : ℕ) :
    ∃ m r : ℕ, N ≤ m ∧ 0 < r ∧
      d - ε < (2 : ℝ) ^ (r - 1) / ((m : ℝ) * log m) ∧
      (2 : ℝ) ^ (r - 1) / ((m : ℝ) * log m) < d := by
  classical
  obtain ⟨p, hp⟩ := exists_nat_gt (d * (1 + 1 / log 2) / ε)
  let K := max p (max N 2)
  have hkp : p ≤ K := le_max_left _ _
  have hkn : N ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk2 : 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (d * ((K : ℝ) * log K)) (by norm_num : (1 : ℝ) < 2)
  have hex := crosses hd ((2 : ℝ) ^ k) K
  let m := Nat.find hex
  have hm : K ≤ m ∧ (2 : ℝ) ^ k < d * ((m : ℝ) * log m) := Nat.find_spec hex
  have hkm : K < m := by
    apply lt_of_le_of_ne hm.1
    intro e
    rw [e] at hk
    exact hk.not_ge hm.2.le
  have hmin : d * (((m - 1 : ℕ) : ℝ) * log (m - 1 : ℕ)) ≤ (2 : ℝ) ^ k := by
    exact le_of_not_gt fun h => Nat.find_min hex (show m - 1 < m by omega) ⟨by omega, h⟩
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hmin
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hk2.trans hm.1
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 2) hm2
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hpos := h2.trans_le hlog
  have hstep := step (show 0 < (m : ℝ) - 1 by linarith)
  rw [sub_add_cancel] at hstep
  have hbd := (div_lt_iff₀ he).mp (hp.trans_le (Nat.cast_le.mpr (hkp.trans hm.1)))
  have hh : 1 ≤ 1 / log 2 * log m := by
    rw [one_div, le_inv_mul_iff₀ h2, mul_one]
    exact hlog
  have herr : d * (log m + 1) < ε * ((m : ℝ) * log m) := by
    refine lt_of_le_of_lt ?_ (show d * (1 + 1 / log 2) * log m < _ from
      (mul_lt_mul_of_pos_right hbd hpos).trans_eq (by ring))
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hd.le
  refine ⟨m, k + 1, hkn.trans hm.1, Nat.succ_pos _, ?_, ?_⟩
  · rw [Nat.add_sub_cancel, lt_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hstep hd.le]
  · rw [Nat.add_sub_cancel, div_lt_iff₀ (by positivity)]
    exact hm.2

theorem approx {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (N : ℕ) :
    ∃ m r : ℕ, N ≤ m ∧ 0 < r ∧
      |(2 : ℝ) ^ (r - 1) / ((m : ℝ) * log m) - d| < ε := by
  obtain ⟨m, r, hm, hr, h₁, h₂⟩ := below hd he N
  exact ⟨m, r, hm, hr, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end GrossCrossings.Directional.SignApproximation
