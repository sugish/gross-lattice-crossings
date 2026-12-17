import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-!
# Rational frequencies and powers in the multiplier argument

The finite Fourier blocks use the exact divisibility and gcd formulas
below. The estimates for exponential sums, the sieve, the integral
operators, and the moment inequalities are analytic inputs on paper.
All exponent calculations omit constants and subpower factors.
-/

namespace GrossCrossings.Directional.HighPooled

/-- The reduced denominator of M/(uv) divides both matrix dimensions. -/
theorem reduced_period {u v M : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hum : u ∣ M) (hvm : v ∣ M) :
    let g := Nat.gcd (u * v) M
    let k := (u * v) / g
    k ∣ u ∧ k ∣ v ∧ g * k = u * v := by
  have hg := Nat.gcd_dvd_left (u * v) M
  have hpos := Nat.gcd_pos_of_pos_left M (Nat.mul_pos hu hv)
  have h₁ := Nat.dvd_gcd (dvd_mul_left v u) hvm
  have h₂ := Nat.dvd_gcd (dvd_mul_right u v) hum
  refine ⟨(Nat.div_dvd_iff_dvd_mul hg hpos).mpr ?_,
          (Nat.div_dvd_iff_dvd_mul hg hpos).mpr ?_, Nat.mul_div_cancel' hg⟩
  · rw [Nat.mul_comm (Nat.gcd (u * v) M)]
    exact Nat.mul_dvd_mul_left u h₁
  · exact Nat.mul_dvd_mul_right h₂ v

/-- In the sum over multiples of lcm(u,v), strip off that common factor. -/
theorem sum_gcd (u v m : ℕ) :
    Nat.gcd (u * v) (Nat.lcm u v * m) =
      Nat.lcm u v * Nat.gcd (Nat.gcd u v) m := by
  rw [← Nat.gcd_mul_lcm u v, Nat.mul_comm (Nat.gcd u v), Nat.gcd_mul_left]

noncomputable section

def scale (α : ℝ) : ℝ := min (6 / 100) (16 * α - 4)
def saving (α : ℝ) : ℝ := (scale α - 4 / 1000) / 32
def common (α κ : ℝ) : ℝ := min (saving α) (κ / 16)

/-- Exact exponent from the duality argument and its threshold.
The third equality is the large-A fallback at α = 0.2575. -/
theorem threshold (α κ : ℝ) :
    saving α = min (7 / 4000) ((α - 1001 / 4000) / 2) ∧
    (0 < common α κ ↔ 1001 / 4000 < α ∧ 0 < κ) ∧
    min (1 / 10 : ℝ) ((16 * (2575 / 10000) - 4) / 2) = 6 / 100 := by
  have h : saving α = min (7 / 4000) ((α - 1001 / 4000) / 2) := by
    unfold saving scale
    rcases le_total (6 / 100) (16 * α - 4) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right h, min_eq_right (by linarith)]
      linarith
  refine ⟨h, ?_, by norm_num [min_def]⟩
  unfold common
  rw [h, lt_min_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨_, ha⟩, hk⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hk⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem small_gain {ε : ℝ} (he : ε ≤ 35 / 10000) :
    saving (1001 / 4000 + ε) = ε / 2 ∧
    -2 * saving (1001 / 4000 + ε) = -ε := by
  have h := (threshold (1001 / 4000 + ε) 1).1
  rw [min_eq_right (by linarith)] at h
  exact ⟨by linarith, by linarith⟩

/-- Base R. a = log_R A and s is the fourth-moment saving.
The geometric inequalities include the endpoint s = 0.004. -/
theorem arcs {α a : ℝ} (ha : 1001 / 4000 ≤ α)
    (hlo : 8 * α ≤ a) (hhi : a ≤ 8 * (2575 / 10000)) :
    let s := scale α
    4 / 1000 ≤ s ∧ s ≤ 6 / 100 ∧ 4 - 2 * a ≤ -s ∧
    9 * s < 1 ∧ 8 * s < 4 - 8 * s ∧
    2 * a - 4 + 8 * s ≤ 6 / 10 ∧ 7 / 10 - a < -(18 * s) := by
  have h₁ : scale α ≤ 6 / 100 := min_le_left _ _
  have h₂ : scale α ≤ 16 * α - 4 := min_le_right _ _
  have h₃ : 4 / 1000 ≤ scale α := le_min (by linarith) (by linarith)
  refine ⟨h₃, h₁, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Base R. With m = log_R M and v = log_R V, the number of points
times the integral-operator norm squared costs at most M R⁴/A². -/
theorem frequency_cost {s a m v : ℝ} (ha : 4 - 2 * a ≤ -s) :
    let t := 2 * a + v - 4 - m
    v - max 0 t ≤ m + 4 - 2 * a ∧
    v - max 0 t - 2 * m ≤ -m - s := by
  have ht := le_max_right (0 : ℝ) (2 * a + v - 4 - m)
  exact ⟨by linarith, by linarith⟩

/-- Exponents of the two fourth moments and the small-conductor
estimate, now in base P. -/
theorem duality (α κ : ℝ) :
    (1 / 2 - 2 * (24975 / 100000)) / 4 - scale α / 32 = -saving α ∧
    max (-saving α) (-κ / 16) = -common α κ := by
  refine ⟨by unfold saving; linarith, ?_⟩
  unfold common
  rcases le_total (saving α) (κ / 16) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]
    linarith

/-- The three summands in the rounded multiplicative-energy estimate.
Here the exponents are in base P, with log losses ignored only on
the two strict inequalities for the terms that include a log. -/
theorem rounded_energy :
    let h : ℝ := 1999 / 8000
    let j : ℝ := 1998 / 8000
    let ρ : ℝ := -1 / 8000
    let r : ℝ := 1 / 8
    2 * h + 4 * ρ < 2 * j ∧ 2 * h + 2 * ρ = 2 * j ∧
    2 * r + 4 * ρ + h ≤ 2 * j ∧ 2 * r + 2 * ρ + h / 2 < 2 * j ∧
    2 * ρ + 3 * h - 2 * r ≤ 2 * j ∧ 1 / 2 - j = 1001 / 4000 := by
  norm_num

/-- The critical residue moment for k ≥ 1. The equality at two
quantifies the deficit in a second-moment bound. -/
theorem residue_threshold {k : ℝ} (hk : 1 ≤ k) :
    (2002 / (8000 * k) - 1999 / 16000 < 0 ↔ 4004 / 1999 < k) ∧
    (2002 / (8000 * 2) - 1999 / 16000 : ℝ) = 3 / 16000 ∧
    (4004 / 1999 : ℝ) < 641 / 320 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [sub_neg, div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end
end GrossCrossings.Directional.HighPooled
