import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Divisor gaps for the resultant of a putative factor

We separate the divisors of 156^6 from four real targets scaled by c^4.
The finite check uses only natural numbers. Rational bounds on the
square roots then give a strict relative separation of 1/400.
-/

namespace GrossCrossings.Directional.Resultant
noncomputable section

private abbrev misses (N C : ℕ) : Prop :=
  (100 * N < 154 * C ∨ 157 * C < 100 * N) ∧
  (100 * N < 3210 * C ∨ 3240 * C < 100 * N) ∧
  (100 * N < 5000 * C ∨ 5033 * C < 100 * N) ∧
  (100 * N < 35105 * C ∨ 35300 * C < 100 * N)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem check : ∀ i : Fin 13, ∀ j k : Fin 7, ∀ u : Fin 3,
    misses (2 ^ i.val * 3 ^ j.val * 13 ^ k.val) ((13 ^ u.val) ^ 4) := by
  decide +kernel

private theorem divisors {N c : ℕ} (hN : N ∣ 156 ^ 6)
    (hc : c = 1 ∨ c = 13 ∨ c = 169) : misses N (c ^ 4) := by
  rw [show (156 : ℕ) ^ 6 = (2 ^ 12 * 3 ^ 6) * 13 ^ 6 by decide] at hN
  obtain ⟨b, d, hb, hd, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hN
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hu
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hv
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp hd
  have he : ∃ a : Fin 3, c = 13 ^ a.val := by
    rcases hc with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨a, rfl⟩ := he
  exact check ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j, Nat.lt_succ_of_le hj⟩ ⟨k, Nat.lt_succ_of_le hk⟩ a

/-- Positive real root of 13 T^4 + 2 T^2 − 3. -/
def a : ℝ := Real.sqrt ((-1 + Real.sqrt 40) / 13)

/-- Squared modulus of either imaginary root of the same quartic. -/
def bSq : ℝ := (1 + Real.sqrt 40) / 13

theorem root_bounds :
    (639985 / 1000000 ≤ a ∧ a ≤ 639986 / 1000000) ∧
    (563427 / 1000000 ≤ bSq ∧ bSq ≤ 563428 / 1000000) := by
  have hl : 6324555 / 1000000 ≤ Real.sqrt 40 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : Real.sqrt 40 ≤ 6324556 / 1000000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold a bSq
  exact ⟨⟨Real.le_sqrt_of_sq_le (by linarith),
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)⟩, by constructor <;> linarith⟩

private theorem separate {N C l u : ℕ} {B : ℝ}
    (h : 100 * N < l * C ∨ u * C < 100 * N)
    (hl : (l : ℝ) ≤ 399 / 4 * B) (hu : 401 / 4 * B ≤ (u : ℝ)) :
    (C : ℝ) * B / 400 < |(N : ℝ) - (C : ℝ) * B| := by
  have hC : 0 ≤ (C : ℝ) := Nat.cast_nonneg _
  rcases h with h | h
  · have hn : 100 * (N : ℝ) < (l : ℝ) * (C : ℝ) := by exact_mod_cast h
    linarith only [hn, mul_le_mul_of_nonneg_right hl hC, neg_le_abs ((N : ℝ) - C * B)]
  · have hn : (u : ℝ) * (C : ℝ) < 100 * (N : ℝ) := by exact_mod_cast h
    linarith only [hn, mul_le_mul_of_nonneg_right hu hC, le_abs_self ((N : ℝ) - C * B)]

private theorem square_gap {N C l u : ℕ} {k y : ℝ} (s t : ℝ)
    (h : 100 * N < l * C ∨ u * C < 100 * N)
    (hk : 0 ≤ k) (hs : 0 ≤ s) (hs' : s ≤ y) (ht : y ≤ t)
    (hl : (l : ℝ) ≤ 399 / 4 * (k * s ^ 2)) (hu : 401 / 4 * (k * t ^ 2) ≤ (u : ℝ)) :
    (C : ℝ) * (k * y ^ 2) / 400 < |(N : ℝ) - (C : ℝ) * (k * y ^ 2)| := by
  apply separate h
  · exact hl.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs' 2) hk) (by norm_num))
  · exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs.trans hs') ht 2) hk) (by norm_num)) hu

/-- Every positive divisor N is separated from every scaled target.
The divisibility of a factor resultant is an input to this theorem. -/
theorem resultant_gap {N c : ℕ} {B : ℝ} (hN : N ∣ 156 ^ 6)
    (hc : c = 1 ∨ c = 13 ∨ c = 169)
    (hB : B = 12 * (1 - a) ^ 2 ∨ B = 12 * (1 + a) ^ 2 ∨
      B = 144 * (1 - a ^ 2) ^ 2 ∨ B = 144 * (1 + bSq) ^ 2) :
    (c : ℝ) ^ 4 * B / 400 < |(N : ℝ) - (c : ℝ) ^ 4 * B| := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := divisors hN hc
  obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := root_bounds
  rw [← Nat.cast_pow]
  rcases hB with rfl | rfl | rfl | rfl
  · apply square_gap (360014 / 1000000) (360015 / 1000000) h₁ <;> norm_num <;> linarith
  · apply square_gap (1639985 / 1000000) (1639986 / 1000000) h₂ <;> norm_num <;> linarith
  · have ha₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 639985 / 1000000) ha 2
    have ha₂' := pow_le_pow_left₀ (by linarith : 0 ≤ a) ha' 2
    apply square_gap (590417 / 1000000) (590420 / 1000000) h₃ <;> norm_num <;> linarith
  · apply square_gap (1563427 / 1000000) (1563428 / 1000000) h₄ <;> norm_num <;> linarith

end
end GrossCrossings.Directional.Resultant
