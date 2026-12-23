import GrossCrossings.Directional.ThreeRates

/-!
# The piecewise branch of the three-dimensional rate

For small parameters the first branch is linear. Its entire linear piece lies
strictly below the threshold. The two branches are compared before taking
the positive part, so the sign at and below the critical point is retained.
-/

noncomputable section

namespace GrossCrossings.Directional.ThreeGamma

open Real Set GrossCrossings.Directional.ThreeRates

def J (c : ℝ) : ℝ := if c ≤ 1 then c else 1 + log c

def Γ (x : ℝ) : ℝ := max (J (2 * x)) (f x)

theorem one_lt_twice_log_two : 1 < 2 * log 2 := by
  have hl := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    (show (2 : ℝ)⁻¹ ≠ 1 by norm_num)
  rw [log_inv] at hl
  linarith

theorem one_lt_twice_critical : 1 < 2 * critical := by
  have hhalf : (1 / 2 : ℝ) < critical := by
    apply (strictMonoOn_g.lt_iff_lt (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show critical ∈ Ioi (0 : ℝ) from critical_pos)).mp
    rw [g_critical, g, one_div, log_inv]
    linarith [one_lt_twice_log_two]
  linarith

theorem strictMono_J : StrictMono J := by
  intro a b hab
  unfold J
  by_cases hb : b ≤ 1
  · rw [if_pos (hab.le.trans hb), if_pos hb]
    exact hab
  · have hb' := lt_of_not_ge hb
    rw [if_neg hb]
    by_cases ha : a ≤ 1
    · rw [if_pos ha]
      linarith [log_pos hb']
    · rw [if_neg ha]
      linarith [log_lt_log (zero_lt_one.trans (lt_of_not_ge ha)) hab]

theorem strictMonoOn_gamma : StrictMonoOn Γ (Ioi 0) := by
  intro a ha b hb hab
  have hJ := strictMono_J (show 2 * a < 2 * b by linarith)
  exact max_lt (lt_of_lt_of_le hJ (le_max_left ..))
    (lt_of_lt_of_le (strictMonoOn_f ha hb hab) (le_max_right ..))

variable {x : ℝ}

theorem J_log_branch (hx : 0 < x) (hx' : 1 < 2 * x) :
    J (2 * x) - 2 * log 2 = g x := by
  rw [J, if_neg hx'.not_ge, log_mul (by norm_num) hx.ne', g]
  ring

theorem gamma_critical : Γ critical = 2 * log 2 := by
  have hJ := J_log_branch critical_pos one_lt_twice_critical
  rw [g_critical, sub_eq_zero] at hJ
  rw [Γ, hJ, max_eq_left (sub_neg.mp h_critical_neg).le]

theorem gamma_neg_iff (hx : 0 < x) :
    Γ x - 2 * log 2 < 0 ↔ x < 2 / exp 1 := by
  rw [sub_neg, ← gamma_critical]
  exact strictMonoOn_gamma.lt_iff_lt hx critical_pos

theorem gamma_zero_iff (hx : 0 < x) :
    Γ x - 2 * log 2 = 0 ↔ x = 2 / exp 1 := by
  rw [sub_eq_zero, ← gamma_critical]
  exact strictMonoOn_gamma.eq_iff_eq hx critical_pos

theorem gamma_pos_iff (hx : 0 < x) :
    0 < Γ x - 2 * log 2 ↔ 2 / exp 1 < x := by
  rw [sub_pos, ← gamma_critical]
  exact strictMonoOn_gamma.lt_iff_lt critical_pos hx

/-- The linear piece gives zero after taking the positive part. On the
logarithmic piece this reduces to the comparison of the two scalar rates. -/
theorem gamma_envelope (hx : 0 < x) :
    max 0 (Γ x - 2 * log 2) = max 0 (g x) := by
  rcases le_or_gt (2 * x) 1 with hsmall | hlarge
  · have hs : x < critical := by linarith [one_lt_twice_critical]
    rw [max_eq_left ((gamma_neg_iff hx).mpr hs).le,
      ← envelope_eq hx, (envelope_eq_zero_iff hx).mpr hs.le]
  · rw [Γ, ← max_sub_sub_right, J_log_branch hx hlarge]
    exact envelope_eq hx

theorem gamma_eq_g_of_critical_le (hx : 2 / exp 1 ≤ x) :
    Γ x - 2 * log 2 = g x := by
  have hp := critical_pos.trans_le hx
  have hΓ := not_lt.mp (mt (gamma_neg_iff hp).mp hx.not_gt)
  have hg := strictMonoOn_g.monotoneOn (show critical ∈ Ioi (0 : ℝ) from critical_pos)
    (show x ∈ Ioi (0 : ℝ) from hp) hx
  rw [g_critical] at hg
  simpa only [max_eq_right hΓ, max_eq_right hg] using gamma_envelope hp

end GrossCrossings.Directional.ThreeGamma
