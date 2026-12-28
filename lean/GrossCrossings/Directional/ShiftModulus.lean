import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact period of a rational shift

The integer relation already supplies a Bézout identity. Thus reduction
of the rational shift does not shorten the period 4|s|, even for
negative s or composite q₁ and q₂.
-/

namespace GrossCrossings.Directional.ShiftModulus

variable {κ q₁ q₂ s d : ℤ}

theorem coprime (h : 8*κ*q₂*s - 1 = q₁*d) : IsCoprime d (4*s) :=
  ⟨-q₁, 2*κ*q₂, by linarith only [h]⟩

/-- The shift after a step of length q₂. -/
def step (κ q₁ q₂ s : ℤ) : ℚ :=
  (2*(κ:ℚ)/q₁ - 1/(4*(q₁:ℚ)*q₂*s)) * q₂

theorem step_eq (h : 8*κ*q₂*s - 1 = q₁*d) (hn : q₁*q₂*s ≠ 0) :
    step κ q₁ q₂ s = (d:ℚ)/(4*(s:ℚ)) := by
  obtain ⟨hq, hs⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hq
  have h₁ : (q₁:ℚ) ≠ 0 := by exact_mod_cast ha
  have h₂ : (q₂:ℚ) ≠ 0 := by exact_mod_cast hb
  have h₃ : (s:ℚ) ≠ 0 := by exact_mod_cast hs
  have hr : 8*(κ:ℚ)*q₂*s - 1 = (q₁:ℚ)*d := by exact_mod_cast h
  unfold step
  field_simp
  linarith only [hr]

theorem reduced_period_iff (hd : IsCoprime d (4*s)) (hs : s ≠ 0) (k : ℤ) :
    (∃ n : ℤ, (k:ℚ)*((d:ℚ)/(4*(s:ℚ))) = n) ↔ 4*s ∣ k := by
  have hp : 4*(s:ℚ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hs)
  simp_rw [← mul_div_assoc, div_eq_iff hp]
  constructor
  · rintro ⟨n, hn⟩
    have he : k*d = n*(4*s) := by exact_mod_cast hn
    exact hd.symm.dvd_of_dvd_mul_right ⟨n, he.trans (mul_comm _ _)⟩
  rintro ⟨m, rfl⟩
  refine ⟨m*d, ?_⟩
  push_cast
  ring

theorem period_iff (h : 8*κ*q₂*s - 1 = q₁*d) (hn : q₁*q₂*s ≠ 0) (k : ℤ) :
    (∃ n : ℤ, (k:ℚ)*step κ q₁ q₂ s = n) ↔ 4*s ∣ k := by
  rw [step_eq h hn]
  exact reduced_period_iff (coprime h) (mul_ne_zero_iff.mp hn).2 k

theorem least_period (h : 8*κ*q₂*s - 1 = q₁*d) (hn : q₁*q₂*s ≠ 0) :
    IsLeast {k : ℤ | 0 < k ∧ ∃ n : ℤ, (k:ℚ)*step κ q₁ q₂ s = n} (4*|s|) := by
  have hp := mul_pos (by norm_num : (0:ℤ) < 4) (abs_pos.mpr (mul_ne_zero_iff.mp hn).2)
  have hd (k : ℤ) : 4*|s| ∣ k ↔ 4*s ∣ k := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    rw [abs_of_nonpos hs, mul_neg, neg_dvd]
  refine ⟨⟨hp, (period_iff h hn _).mpr ((hd _).mp dvd_rfl)⟩, ?_⟩
  intro k hk
  exact Int.le_of_dvd hk.1 ((hd _).mpr ((period_iff h hn k).mp hk.2))

end GrossCrossings.Directional.ShiftModulus
