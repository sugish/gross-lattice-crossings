import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The numerical part of the least-prime bound for the supply of planes

The two alternatives are those of LLS, Theorem 1.4, at modulus 216p
and index 144. For 24p ≥ 10^18 both imply q² ≤ 24p. This file only
estimates the displayed real expression. It assumes neither a prime
existence theorem nor a zero-free region.

Write 24p = 10^18 r^4 with r ≥ 1. Then log(216p) ≤ 64r and
(log L)^2 ≤ 4L for L ≥ 1, so the square in the second alternative
is at most (11000 r)^2 ≤ 10^9 r².
-/

open Real Filter
namespace GrossCrossings.Directional

namespace PlaneLog

private theorem log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith only [h]

private theorem log_log_sq {x : ℝ} (hx : 1 ≤ x) : log x ^ 2 ≤ 4*x := by
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hs := log_le_self (sqrt_nonneg x)
  rw [log_sqrt hx₀] at hs
  have h := pow_le_pow_left₀ (log_nonneg hx) (by linarith only [hs] : log x ≤ 2*√x) 2
  rw [mul_pow,sq_sqrt hx₀] at h
  linarith only [h]

private theorem log_scaled {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ log (9*10^18*r^4) ∧ log (9*10^18*r^4) ≤ 64*r := by
  have hr₀ : 0 < r := by linarith only [hr]
  have h₀ : 1 ≤ r^4 := one_le_pow₀ hr
  have h₁ : log ((2:ℝ)^2) ≤ log (9*10^18*r^4) :=
    log_le_log (by norm_num) (by linarith only [h₀])
  have h₂ := log_le_log (by norm_num : (0:ℝ) < 9*10^18)
    (by norm_num : (9:ℝ)*10^18 ≤ 2^64)
  rw [log_pow] at h₁ h₂
  constructor
  · norm_num at h₁ ⊢
    linarith only [h₁,log_two_lower]
  · rw [log_mul (by norm_num) (by positivity),log_pow]
    norm_num at h₂ ⊢
    linarith only [h₂,log_le_sub_one_of_pos hr₀,hr,
      log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem log_bound {r : ℝ} (hr : 1 ≤ r) :
    (((144:ℝ)-1)*log (9*10^18*r^4) + 3*((144:ℝ)+1) +
      5/2*log (log (9*10^18*r^4))^2)^2 ≤ 10^9*r^2 := by
  obtain ⟨hl,hu⟩ := log_scaled hr
  have hs := log_log_sq hl
  have hn := sq_nonneg (log (log (9*10^18*r^4)))
  generalize log (9*10^18*r^4) = L at hl hu hs hn ⊢
  apply le_trans (b := (11000*r)^2)
  · exact pow_le_pow_left₀ (by linarith only [hl,hn]) (by linarith only [hu,hs,hr]) 2
  linarith only [sq_nonneg r]

end PlaneLog

/-- Explicit threshold. The first branch alone requires 24p ≥ 10^18
if all one uses about q is its displayed upper bound. -/
theorem plane_log_of_size {p : ℕ} (hp : 10^18 ≤ 24*p) (q : ℕ)
    (h : (q:ℝ) ≤ 10^9 ∨
      (q:ℝ) ≤ (((144:ℝ)-1)*log (↑(216*p) : ℝ) + 3*((144:ℝ)+1) +
        5/2*log (log (↑(216*p) : ℝ))^2)^2) :
    q^2 ≤ 24*p := by
  have hp' : (10:ℝ)^18 ≤ 24*p := by exact_mod_cast hp
  let x := 24*(p:ℝ)/10^18
  have hx : 1 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by norm_num),one_mul]
    exact hp'
  have hy : 1 ≤ √x := le_sqrt_of_sq_le (by simpa using hx)
  let r := √(√x)
  have hr : 1 ≤ r := le_sqrt_of_sq_le (by simpa using hy)
  have he : r^4 = x := by
    unfold r
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (by linarith only [hx])]
  have hscaled : (↑(216*p) : ℝ) = 9*10^18*r^4 := by
    rw [he]
    unfold x
    push_cast
    ring
  have hq : (q:ℝ) ≤ 10^9*r^2 := by
    rcases h with h|h
    · exact h.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr))
    rw [hscaled] at h
    exact h.trans (PlaneLog.log_bound hr)
  have hq' : (q:ℝ)^2 ≤ 24*p := by
    apply (pow_le_pow_left₀ (by positivity) hq 2).trans
    rw [mul_pow,←pow_mul r,show (2:ℕ)*2 = 4 by decide,he]
    unfold x
    exact le_of_eq (by ring)
  exact_mod_cast hq'

theorem eventual_plane_log : ∀ᶠ p : ℕ in atTop, ∀ q : ℕ,
    ((q:ℝ) ≤ 10^9 ∨
      (q:ℝ) ≤ (((144:ℝ)-1)*log (↑(216*p) : ℝ) + 3*((144:ℝ)+1) +
        5/2*log (log (↑(216*p) : ℝ))^2)^2) → q^2 ≤ 24*p := by
  filter_upwards [eventually_ge_atTop (10^18 : ℕ)] with p hp
  exact plane_log_of_size (by omega)

end GrossCrossings.Directional
