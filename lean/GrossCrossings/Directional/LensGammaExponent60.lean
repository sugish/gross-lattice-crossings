import GrossCrossings.Directional.LensOpt46

/-! # The digit-cylinder exponent and the factorial valuation -/

namespace GrossCrossings.Directional.LensGamma60

noncomputable def G (p δ a : ℕ) : ℕ :=
  1 + δ + a / (p - 1) + (p.digits a).sum / (p - 1)

private theorem val_add_digits {p : ℕ} (hp : p.Prime) (a : ℕ) :
    padicValNat p a.factorial + (p.digits a).sum / (p - 1) = a / (p - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have := hp.two_le
  rw [← Nat.mul_add_div (show 0 < p - 1 by omega),
    sub_one_mul_padicValNat_factorial (p := p), Nat.sub_add_cancel (Nat.digit_sum_le _ _)]

theorem exponent_add {p : ℕ} (hp : p.Prime) (δ a : ℕ) :
    G p δ a + padicValNat p a.factorial = 1 + δ + 2 * (a / (p - 1)) := by
  have := val_add_digits hp a
  unfold G
  omega

theorem val_floor {p : ℕ} (hp : p.Prime) (a : ℕ) :
    padicValNat p a.factorial ≤ a / (p - 1) := by
  rw [← val_add_digits hp a]
  exact Nat.le_add_right _ _

#print axioms exponent_add
#print axioms val_floor

end GrossCrossings.Directional.LensGamma60
