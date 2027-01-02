import Mathlib.Data.Nat.Basic

/-! # The complementary quotient for the two delta cases -/

namespace GrossCrossings.Directional.LensDelta60

/-- At the first admissible index the complementary quotient is zero.
Each subsequent index adds exactly one. -/
theorem complementary_div {w a j : ℕ} (hw : 0 < w) (ha : a < w * j) :
    1 + a / w ≤ j ∧ (w * j - 1 - a) / w = j - (1 + a / w) := by
  have hj : a / w < j := (Nat.div_lt_iff_lt_mul hw).2 (by
    rw [Nat.mul_comm]
    exact ha)
  have h₀ : 1 + a / w ≤ j := by omega
  refine ⟨h₀, le_antisymm ?_ ?_⟩
  · have hlt : (w * j - 1 - a) / w + a / w < j := by
      apply (Nat.mul_lt_mul_right hw).mp
      rw [Nat.add_mul, Nat.mul_comm j w]
      have ht := Nat.div_mul_le_self (w * j - 1 - a) w
      have hu := Nat.div_mul_le_self a w
      omega
    omega
  · apply (Nat.le_div_iff_mul_le hw).2
    have hu : a < (1 + a / w) * w := (Nat.div_lt_iff_lt_mul hw).1 (by omega)
    have hs : (j - (1 + a / w) + (1 + a / w)) * w = w * j := by
      rw [Nat.sub_add_cancel h₀, Nat.mul_comm]
    rw [Nat.add_mul] at hs
    omega

/-- The two admissibility bounds in terms of the named index and remainder. -/
theorem delta_bounds {w a j j₀ t : ℕ} (hw : 0 < w) (ha : a < w * j)
    (hj₀ : j₀ = 1 + a / w) (ht : t = w * j - 1 - a) :
    j₀ ≤ j ∧ t / w ≤ j - j₀ := by
  rw [hj₀, ht]
  obtain ⟨h, e⟩ := complementary_div hw ha
  exact ⟨h, by omega⟩

#print axioms complementary_div
#print axioms delta_bounds

end GrossCrossings.Directional.LensDelta60
