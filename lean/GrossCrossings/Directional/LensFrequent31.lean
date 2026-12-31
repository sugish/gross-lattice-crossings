import Mathlib.Data.ENat.Basic

/-!
# Arbitrarily large jumps at arbitrarily large prime powers

The argument needs only p ≥ 3 and finiteness of the left endpoint.
It makes no monotonicity or global finiteness assumption on the sequence.
-/

namespace GrossCrossings.Directional.LensFrequent31

theorem frequently {p : ℕ} (hp : 3 ≤ p) (f : ℕ → ℕ∞)
    (hgap : ∀ a : ℕ, 1 ≤ a →
      f (p ^ a - 1) + ((2 * ((a / 2) * (p - 1)) + 4 : ℕ) : ℕ∞) ≤ f (p ^ a))
    (hfin : ∀ a : ℕ, 1 ≤ a → f (p ^ a - 1) ≠ ⊤) (N M : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ N < p ^ a ∧ f (p ^ a - 1) + M < f (p ^ a) := by
  let a := 2 * (N + M + 1)
  have ha : 1 ≤ a := by unfold a; omega
  have hN : N ≤ a := by unfold a; omega
  have hM : M < 2 * ((a / 2) * (p - 1)) + 4 := by
    have h := Nat.le_mul_of_pos_right (a / 2) (show 0 < p - 1 by omega)
    unfold a at *
    omega
  refine ⟨a, ha, hN.trans_lt (Nat.lt_pow_self (by omega)), ?_⟩
  apply lt_of_lt_of_le _ (hgap a ha)
  rw [← ENat.natCast_toNat (hfin a ha), ← Nat.cast_add, ← Nat.cast_add]
  exact ENat.natCast_lt_natCast.mpr (Nat.add_lt_add_left hM _)

#print axioms frequently

end GrossCrossings.Directional.LensFrequent31
