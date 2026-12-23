import GrossCrossings.Directional.SignFiberShape

/-!
# Removing the two displaced radii from a smooth-test comparison

For a log-radius displacement t the ordinary, total geometric and
restricted geometric contributions change by exp(2rt), exp(4t) and
exp(4t), respectively. The cutoff is in units of the displaced radius.
-/

namespace GrossCrossings.Directional.SignFiberRadius

open Real SignFiberClipped SignFiberShape

noncomputable section

/-- An error independent of the length cutoff and the sign of the shift. -/
def loss (r : ℕ) (Q τ : ℝ) : ℝ := (4 * r + 32 * Q) * τ

/-- Bound the two unshifted main terms even when the score grows. -/
theorem size {r : ℕ} {a Q : ℝ} (hr : 3 < r) (ha : 0 ≤ a) (hq : 0 ≤ Q) :
    |Q * K r a| ≤ 4 * Q ∧ |Q * ((r : ℝ) / (r - 3 : ℝ))| ≤ 4 * Q := by
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r from hr)
  have hp : (0 : ℝ) < r - 3 := by linarith
  have hs : 3 / ((r : ℝ) - 3) ≤ 3 := (div_le_iff₀ hp).mpr (by linarith)
  have hd : (r : ℝ) / (r - 3 : ℝ) ≤ 4 := (div_le_iff₀ hp).mpr (by linarith)
  have hf := F_mem ha
  obtain ⟨h₁,h₂⟩ := clipped_bounds hr ha
  have h₃ : 0 ≤ K r a := by linarith [hf.1]
  have h₄ : K r a ≤ 4 := by linarith [hf.2]
  constructor
  · rw [abs_of_nonneg (mul_nonneg hq h₃), mul_comm 4]
    exact mul_le_mul_of_nonneg_left h₄ hq
  · rw [abs_of_nonneg (mul_nonneg hq (div_nonneg (Nat.cast_nonneg _) hp.le)), mul_comm 4]
    exact mul_le_mul_of_nonneg_left hd hq

theorem movement {r : ℕ} {a Q τ t : ℝ} (hr : 3 < r) (ha : 0 ≤ a) (hq : 0 ≤ Q)
    (ht : |t| ≤ τ) (hsmall : 2 * r * τ ≤ 1) :
    |exp (4 * t) * (Q * K r a) - Q * K r a| ≤ loss r Q τ ∧
    |(exp (2 * r * t) + exp (4 * t) * (Q * ((r : ℝ) / (r - 3 : ℝ)))) -
        (1 + Q * ((r : ℝ) / (r - 3 : ℝ)))| ≤ loss r Q τ := by
  have ht' := (abs_nonneg t).trans ht
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r from hr)
  have h₁ : |4 * t| ≤ 4 * τ := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]; gcongr
  have h₂ : |2 * (r : ℝ) * t| ≤ 2 * r * τ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (r : ℝ))]
    gcongr
  have h₃ : 4 * τ ≤ 1 := by nlinarith
  have geo (x : ℝ) (hx : |x| ≤ 4 * Q) : |exp (4 * t) * x - x| ≤ 32 * Q * τ := by
    rw [← sub_one_mul, abs_mul]
    calc
      _ ≤ (2 * (4 * τ)) * (4 * Q) :=
        mul_le_mul ((abs_exp_sub_one_le (h₁.trans h₃)).trans (by gcongr)) hx
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hs := size hr ha hq
  constructor
  · unfold loss
    exact (geo _ hs.1).trans (by rw [add_mul]; exact le_add_of_nonneg_left (by positivity))
  · rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    unfold loss
    have hi := (abs_exp_sub_one_le (h₂.trans hsmall)).trans
      (show 2 * |2 * (r : ℝ) * t| ≤ 2 * (2 * r * τ) by gcongr)
    linarith [geo _ hs.2]

end
end GrossCrossings.Directional.SignFiberRadius
