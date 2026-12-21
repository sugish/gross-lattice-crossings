import GrossCrossings.Directional.FrobeniusMany

/-!
# A logarithmic envelope for the arithmetic weak statistic

Both the constant term and the number of distinct prime factors
are bounded by log q / log 2 for every q ≥ 2.
-/

namespace GrossCrossings.Directional.FrobeniusGcdLog

open FrobeniusTailLower FrobeniusClassification FrobeniusBandWeak

noncomputable def K (r : ℕ) : ℝ :=
  (2 + factor r) * ((1 + (r.factorial : ℝ)) / Real.log 2)

theorem K_pos (r : ℕ) : 0 < K r := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold K factor
  positivity

theorem bound (r : ℕ) {q : ℕ} (hq : 1 < q) :
    1 + gcdWeak r q ≤ K r * Real.log q := by
  have hq' : 0 < q := by omega
  have h₁ : 1 ≤ Real.log q / Real.log 2 := by
    apply (one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hq)
  have hP := (P_le_factorial_mul_card r q).trans
    (mul_le_mul_of_nonneg_left (FrobeniusMany.omega_bound hq') (Nat.cast_nonneg _))
  refine (gcd_to_bands r hq').trans ?_
  have hf : 0 ≤ 2 + factor r := by unfold factor; positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ hP) hf).trans_eq (by unfold K; ring)

end GrossCrossings.Directional.FrobeniusGcdLog
