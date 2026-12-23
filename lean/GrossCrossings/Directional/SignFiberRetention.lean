import GrossCrossings.Directional.SignFiberSmooth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Retention of the smoothed fourth-power height cutoff

In the standard reduced shape (x,y) the second squared minimum of the
Gross plane of determinant 4kp is 2√(kp)(y + x²/y). Section 6 of
`poisson-fiber-law.md` needs this quantity strictly below p/k on the
smoothed support. The growth argument uses just a single term in the
exponential series. Its threshold in m depends only on η.
-/

namespace GrossCrossings.Directional.SignFiberRetention

open Real Filter SignFiberExperiment SignFiberSmooth

noncomputable section

variable {p k η H x y s t τ : ℝ}

/-- A finite sufficient condition for the actual strict second-minimum
cutoff, using the reduced-domain inequality even for y below one. -/
theorem retained_of_height (hp : 0 < p) (hk : 0 < k)
    (hy : 0 < y) (hx : |x| ≤ 1 / 2) (hd : 1 ≤ x ^ 2 + y ^ 2)
    (hyH : y ≤ H) (hH : 4 * H * k * √k < √p) :
    2 * √(k * p) * (y + x ^ 2 / y) < p / k := by
  have hx2 : x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact hx)
  have hxy : x ^ 2 / y ≤ y := (div_le_iff₀ hy).mpr (by linarith)
  rw [lt_div_iff₀ hk, sqrt_mul hk.le]
  calc
    _ ≤ 2 * (√k * √p) * (2 * H) * k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hxy, hyH]) (by positivity)) hk.le
    _ = 4 * H * k * √k * √p := by ring
    _ < √p * √p := mul_lt_mul_of_pos_right hH (sqrt_pos.mpr hp)
    _ = p := Real.mul_self_sqrt hp.le

/-- A change in shortest length by a factor at most exp(τ) in the
forward direction expands the pullback of a height cutoff by exp(2τ). -/
theorem pullback_height (hs : 0 < s) (ht : 0 < t)
    (hst : t ≤ exp τ * s) (hh : 1 / t ^ 2 ≤ H) :
    1 / s ^ 2 ≤ exp (2 * τ) * H := by
  calc
    _ = exp (2 * τ) * (1 / (exp τ * s) ^ 2) := by
      rw [two_mul, exp_add]
      field_simp
    _ ≤ exp (2 * τ) * H :=
      mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (pow_pos ht 2)
        (pow_le_pow_left₀ ht.le hst 2)).trans hh) (exp_pos _).le

/-- A fixed exponential base can be chosen arbitrarily large. -/
theorem factorial_log_bound (m : ℕ) (X : ℝ) (hk : (m.factorial : ℝ) ≤ k) :
    (m : ℝ) * X - exp X ≤ log k := by
  have hp : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h := log_le_log (by positivity) (pow_div_factorial_le_exp (exp X) (exp_pos X).le m)
  rw [log_div (by positivity) hp.ne', log_pow, log_exp, log_exp] at h
  linarith only [h, log_le_log hp hk]

/-- A uniform logarithmic margin for the geometric cutoff. -/
theorem eventual_log_gap (hη : η < 1 / 3) :
    ∀ᶠ m : ℕ in atTop, ∀ p k : ℝ, 1 ≤ p → (m.factorial : ℝ) ≤ k → k ≤ p ^ η →
      10 + 8 * (m : ℝ) + 3 * log k < log p := by
  let δ := 1 - 3 * η
  have hδ : 0 < δ := by unfold δ; linarith
  let X := 10 / δ
  obtain ⟨N, hN⟩ := exists_nat_gt (10 + δ * exp X)
  filter_upwards [eventually_ge_atTop N] with m hm
  intro p k hp hk hkp
  have hp' := zero_lt_one.trans_le hp
  have hk' : 0 < k := lt_of_lt_of_le (by exact_mod_cast Nat.factorial_pos m) hk
  have hlog := log_le_log hk' hkp
  rw [log_rpow hp'] at hlog
  have hkmax : k ≤ p := hkp.trans
    ((rpow_le_rpow_of_exponent_le hp (by linarith : η ≤ 1)).trans_eq (rpow_one p))
  have hlow : 10 * (m : ℝ) - δ * exp X ≤ δ * log p := by
    have he : δ * X = 10 := by unfold X; field_simp
    have hmul := mul_le_mul_of_nonneg_left
      ((factorial_log_bound m X hk).trans (log_le_log hk' hkmax)) hδ.le
    rw [mul_sub, mul_left_comm δ, he] at hmul
    linarith only [hmul]
  have hm' := hN.trans_le (Nat.cast_le.mpr hm)
  unfold δ at hlow hm'
  linarith only [hm', hlow, hlog, Nat.cast_nonneg (α := ℝ) m]

/-- For M = 2^(m-1), even the enlarged height H = exp(2τ) M⁴ meets
the level argument's strict numerical condition. The bound is uniform
in all τ ≤ 1 and in both arithmetic parameters. -/
theorem eventual_height_room (hη : η < 1 / 3) :
    ∀ᶠ m : ℕ in atTop, ∀ p k τ : ℝ, 1 ≤ p → (m.factorial : ℝ) ≤ k → k ≤ p ^ η →
      τ ≤ 1 → 4 * (exp (2 * τ) * ((2 : ℝ) ^ (m - 1)) ^ 4) * k * √k < √p := by
  filter_upwards [eventual_log_gap hη, eventually_ge_atTop (1 : ℕ)] with m hg hm
  intro p k τ hp hk hkp hτ
  have hp' := zero_lt_one.trans_le hp
  have hk' : 0 < k := lt_of_lt_of_le (by exact_mod_cast Nat.factorial_pos m) hk
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hk'.ne',
    log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    log_sqrt hk'.le, log_sqrt hp'.le, log_exp, log_pow, log_pow]
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
    (Nat.cast_nonneg (α := ℝ) (m - 1))
  rw [Nat.cast_sub hm, Nat.cast_one] at h2 ⊢
  push_cast
  linarith only [hg p k hp hk hkp, h2, hτ, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The original sample is retained whenever its perturbed sample is
below the fourth-power cutoff. Here Sample Ω (m-1) has m inputs for m ≥ 1.
The hypothesis τ ≤ 1/M includes smoothing exactly at radius 1/M. -/
theorem eventual_retention (hη : η < 1 / 3) :
    ∀ᶠ m : ℕ in atTop, ∀ p k τ : ℝ, 1 ≤ p → (m.factorial : ℝ) ≤ k → k ≤ p ^ η →
      τ ≤ 1 / (2 : ℝ) ^ (m - 1) →
      ∀ (E F : Sample Ω (m - 1)) (ω : Ω) (f : (ℝ × ℝ) ≃ (ℝ × ℝ)),
      Distortion E F ω τ f → 1 / F.s ω ^ 2 ≤ ((2 : ℝ) ^ (m - 1)) ^ 4 →
      let y := 1 / E.s ω ^ 2
      2 * √(k * p) * (y + E.β ω ^ 2 / y) < p / k := by
  filter_upwards [eventual_height_room hη] with m hr
  intro p k τ hp hk hkp hτ E F ω f h ht
  have hk' : 0 < k := lt_of_lt_of_le (by exact_mod_cast Nat.factorial_pos m) hk
  have h1 : τ ≤ 1 := hτ.trans
    ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have hs := E.hs ω
  exact retained_of_height (zero_lt_one.trans_le hp) hk' (by positivity) (E.hβ ω) (E.hdom ω)
    (pullback_height hs (F.hs ω) (shortest_le h) ht) (hr p k τ hp hk hkp h1)

end

end GrossCrossings.Directional.SignFiberRetention
