import GrossCrossings.Directional.AxisBound

/-!
# Moving the finite cutoff down to the lower endpoint

All divisions are cleared. The threshold is (n+1)/(6n), and R = 36n.
The local residue criterion giving strict score inequalities, the supply
of centered lifts, and the global prime-selection argument are separate.
-/

namespace GrossCrossings.Directional

variable {n p d h m T k b W g l t u : ℤ}

private theorem rate_powers (hn : 21 ≤ n) (hp : (36*n+1)^4 ≤ p) :
    0 < p ∧ (36*n)^2 < p ∧ (36*n)^3 < p ∧ (36*n)^4 < p := by
  have h₁ : 1 ≤ 36*n := by omega
  have h₂ : (36*n)^2 ≤ (36*n)^3 := pow_le_pow_right₀ h₁ (by decide)
  have h₃ : (36*n)^3 ≤ (36*n)^4 := pow_le_pow_right₀ h₁ (by decide)
  have h₄ : (36*n)^4 < p := lt_of_lt_of_le
    (pow_lt_pow_left₀ (show 36*n < 36*n+1 by omega) (by omega) (by decide)) hp
  exact ⟨(sq_nonneg _).trans_lt ((h₂.trans h₃).trans_lt h₄),
    (h₂.trans h₃).trans_lt h₄, h₃.trans_lt h₄, h₄⟩

/-- The volume estimate gives d/p < 3/R. -/
theorem rate_volume (hn : 21 ≤ n) (hp : (36*n+1)^4 ≤ p)
    (hv : 27*d^3 ≤ 256*p^2) : 12*n*d < p := by
  obtain ⟨hp₀,_,hp₃,_⟩ := rate_powers hn hp
  by_contra! hbad
  have hd₀ := hp₀.le.trans hbad
  have h₂ := mul_le_mul hbad hbad hp₀.le hd₀
  have h₃ := mul_le_mul h₂ hbad hp₀.le (mul_nonneg hd₀ hd₀)
  linarith only [h₃, mul_le_mul_of_nonneg_left hv (pow_nonneg (show (0:ℤ) ≤ 12*n by omega) 3),
    mul_lt_mul_of_pos_right hp₃ (sq_pos_of_pos hp₀), mul_pos (sq_pos_of_pos hp₀) hp₀]

/-- Large axes. The split at 2R treats even d = R+1 without rounding. -/
theorem rate_long (hn : 21 ≤ n) (hp : (36*n+1)^4 ≤ p) (hd : 36*n < d)
    (hv : 27*d^3 ≤ 256*p^2) (hu : 6*d*(h-d) ≤ (d+36)*p) :
    6*n*h < (n+1)*p := by
  obtain ⟨hp₀,_,hp₃,_⟩ := rate_powers hn hp
  have hn₀ : 0 < n := by omega
  have hd₀ : 0 < d := by omega
  have cost : 6*n*d^2 < (d-36*n)*p := by
    by_cases hs : d ≤ 72*n
    · have h₂ := mul_le_mul hs hs hd₀.le (hd₀.le.trans hs)
      have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ d-36*n by omega) hp₀.le
      linarith only [h₁, hp₃, hp₀, mul_le_mul_of_nonneg_left h₂ hn₀.le]
    · have h₁ := mul_lt_mul_of_pos_right (rate_volume hn hp hv) hd₀
      have h₂ := mul_le_mul_of_nonneg_right (show d ≤ 2*(d-36*n) by omega) hp₀.le
      linarith only [h₁,h₂]
  apply lt_of_mul_lt_mul_left _ hd₀.le
  linarith only [cost,mul_le_mul_of_nonneg_left hu hn₀.le]

theorem rate_long_axis (hn : 21 ≤ n) (hp : (36*n+1)^4 ≤ p) (hd : 36*n < d)
    (a : AxisData p d k b W g l t u) (hg : d ≤ g) (w : AxisWitness h d k g l t) :
    6*n*h < (n+1)*p :=
  rate_long hn hp hd (a.volume hg) (axis_bound_36 a (by omega) le_rfl w)

/-- The strict score gap is at least 6/R². -/
theorem rate_score_gap (hn : 21 ≤ n) (hd : d ≤ 36*n)
    (hs : 24*n*m < (n+1)*d) :
    36*n*d ≤ (36*n)^2*((n+1)*d-24*n*m) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (show 1 ≤ (n+1)*d-24*n*m by omega) (sq_nonneg (36*n))
  linarith only [h₁, mul_le_mul_of_nonneg_left hd (show 0 ≤ n by omega)]

/-- The correction T²/(dp) is strictly smaller than 1/(32R²). -/
theorem rate_error (hn : 21 ≤ n) (hp : (36*n+1)^4 ≤ p)
    (hd₀ : 0 < d) (hd : d ≤ 36*n) (he : 32*T^2 < d^3) :
    32*(36*n)^2*T^2 < d*p := by
  have h₂ := mul_le_mul hd hd hd₀.le (hd₀.le.trans hd)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (36*n))
  have h₄ := (rate_powers hn hp).2.2.2
  linarith only [mul_le_mul_of_nonneg_left he.le (sq_nonneg (36*n)),
    mul_le_mul_of_nonneg_left h₃ hd₀.le, mul_lt_mul_of_pos_left h₄ hd₀]

theorem rate_short (hn : 21 ≤ n) (hp : (36*n+1)^4 ≤ p)
    (hd₀ : 0 < d) (hd : d ≤ 36*n) (hs : 24*n*m < (n+1)*d)
    (hl : d*h = 4*m*p+T^2) (he : 32*T^2 < d^3) :
    6*n*h < (n+1)*p := by
  have hp₀ := (rate_powers hn hp).1
  have hr : 0 < 36*n := by omega
  have h₁ := mul_le_mul_of_nonneg_right (rate_score_gap hn hd hs) hp₀.le
  have h₂ := mul_lt_mul_of_pos_left (rate_error hn hp hd₀ hd he) hr
  apply lt_of_mul_lt_mul_left _ (mul_pos (sq_pos_of_pos hr) hd₀).le
  linarith only [h₁,h₂, mul_pos hr (mul_pos hd₀ hp₀),
    congrArg (fun z : ℤ => (36*n)^2*n*z) hl]

/-- Explicit geometric alternatives. Only the short lift uses the
strict score test from the prime residue calculation. -/
def RateInput (n p d h : ℤ) : Prop :=
  if d ≤ 36*n then
    h ≤ d ∨ ∃ m T : ℤ, 24*n*m < (n+1)*d ∧ d*h = 4*m*p+T^2 ∧ 32*T^2 < d^3
  else
    ∃ k b W g l t u : ℤ, AxisData p d k b W g l t u ∧
      d ≤ g ∧ AxisWitness h d k g l t

theorem rate_cutoff (hn : 21 ≤ n) (hp : (36*n+1)^4 ≤ p) (hd : 0 < d)
    (input : RateInput n p d h) : 6*n*h < (n+1)*p := by
  unfold RateInput at input
  split at input
  next hsmall =>
    rcases input with hfirst | ⟨m,T,hs,hl,he⟩
    · obtain ⟨hp₀,hp₂,_⟩ := rate_powers hn hp
      have hn₀ : 0 ≤ n := by omega
      linarith only [hp₀,hp₂,mul_nonneg hn₀ hp₀.le,
        mul_le_mul_of_nonneg_left (hfirst.trans hsmall) hn₀]
    · exact rate_short hn hp hd hsmall hs hl he
  next hlong =>
    obtain ⟨_,_,_,_,_,_,_,a,hg,hw⟩ := input
    exact rate_long_axis hn hp (lt_of_not_ge hlong) a hg hw

end GrossCrossings.Directional
