import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Divisors at the lower end of the spectrum

All inequalities are over the reals. The bounds on q include equality,
whereas the cutoffs on D are strict. The argument works for every x > 0
and does not need primality of q.
-/

namespace GrossCrossings.Directional

/-- Allowed classes of q and their lower endpoints. -/
def divisorLower (x : ℝ) (q : ℕ) : Prop :=
  (q % 24 = 13 ∧ 3*x ≤ q) ∨ (q % 24 = 17 ∧ x ≤ q) ∨
  (q % 24 = 19 ∧ 5*x ≤ q) ∨ (q % 24 = 23 ∧ 25*x ≤ q)

/-- Allowed classes of D and their upper endpoints. -/
def divisorUpper (x : ℝ) (D : ℕ) : Prop :=
  (D % 24 = 13 ∧ (D : ℝ) < 3*x) ∨ (D % 24 = 17 ∧ (D : ℝ) < x) ∨
  (D % 24 = 19 ∧ (D : ℝ) < 3*x) ∨ (D % 24 = 23 ∧ (D : ℝ) < 25*x)

private theorem multiplier_lt {x : ℝ} {m q D a b : ℕ} (hx : 0 < x)
    (he : D = m*q) (hl : (a : ℝ)*x ≤ q) (hu : (D : ℝ) < (b : ℝ)*x) :
    m*a < b := by
  rw [he, Nat.cast_mul] at hu
  have h := (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) m)).trans_lt hu
  rw [← mul_assoc] at h
  exact_mod_cast lt_of_mul_lt_mul_right h hx.le

/-- For D=mq the only surviving class is D=7q with q ≡ 17 mod 24.
Conversely such a q below the indicated threshold produces D ≡ 23. -/
theorem tail_divisor_iff {x : ℝ} {m q D : ℕ} (hx : 0 < x) (hm : 0 < m)
    (he : D = m*q) (hl : divisorLower x q) :
    divisorUpper x D ↔ q % 24 = 17 ∧ m = 7 ∧ (q : ℝ) < 25*x/7 := by
  have hmod : D % 24 = (m % 24 * (q % 24)) % 24 := by rw [he, Nat.mul_mod]
  constructor
  · intro hu
    obtain ⟨a, ha, hq⟩ : ∃ a : ℕ, (a : ℝ)*x ≤ q ∧
        ((q % 24 = 13 ∧ a = 3) ∨ (q % 24 = 17 ∧ a = 1) ∨
         (q % 24 = 19 ∧ a = 5) ∨ (q % 24 = 23 ∧ a = 25)) := by
      rcases hl with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
      · exact ⟨3, by simpa using k, Or.inl ⟨h,rfl⟩⟩
      · exact ⟨1, by simpa using k, Or.inr (Or.inl ⟨h,rfl⟩)⟩
      · exact ⟨5, by simpa using k, Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))⟩
      · exact ⟨25, by simpa using k, Or.inr (Or.inr (Or.inr ⟨h,rfl⟩))⟩
    obtain ⟨b, hb, hD⟩ : ∃ b : ℕ, (D : ℝ) < (b : ℝ)*x ∧
        ((D % 24 = 13 ∧ b = 3) ∨ (D % 24 = 17 ∧ b = 1) ∨
         (D % 24 = 19 ∧ b = 3) ∨ (D % 24 = 23 ∧ b = 25)) := by
      rcases hu with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
      · exact ⟨3, by simpa using k, Or.inl ⟨h,rfl⟩⟩
      · exact ⟨1, by simpa using k, Or.inr (Or.inl ⟨h,rfl⟩)⟩
      · exact ⟨3, by simpa using k, Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))⟩
      · exact ⟨25, by simpa using k, Or.inr (Or.inr (Or.inr ⟨h,rfl⟩))⟩
    have hlt := multiplier_lt hx he ha hb
    have only : q % 24 = 17 ∧ m = 7 ∧ b = 25 := by
      rcases hq with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> rw [h] at hmod <;> omega
    obtain ⟨h,rfl,rfl⟩ := only
    rw [he, Nat.cast_mul] at hb
    norm_num at hb
    exact ⟨h, rfl, by linarith only [hb]⟩
  · rintro ⟨h,rfl,hq⟩
    refine Or.inr (Or.inr (Or.inr ⟨?_,?_⟩))
    · rw [hmod, h]
    · rw [he, Nat.cast_mul]
      norm_num
      linarith only [hq]

end GrossCrossings.Directional
