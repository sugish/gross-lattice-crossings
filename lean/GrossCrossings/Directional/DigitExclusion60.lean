import Mathlib.Data.Nat.Choose.Factorization

/-!
# Overlap of two excluded congruence classes

If two offsets occur at the same integer, their difference is divisible
by the smaller of the two powers. A positive gap below the second power
therefore forces the first exponent to be strictly smaller.
-/

namespace GrossCrossings.Directional.DigitExclusion60

/-- The actual gap suffices, even when the offsets are not reduced residues. -/
theorem exponent_lt_of_gap {p a b m n Z : ℕ}
    (hab : a < b) (hgap : b - a < p ^ n)
    (ha : p ^ m ∣ Z - a) (hb : p ^ n ∣ Z - b) (hZ : b ≤ Z) : m < n := by
  by_contra! hnm
  have hd := Nat.dvd_sub ((pow_dvd_pow p hnm).trans ha) hb
  rw [show Z - a - (Z - b) = b - a by omega] at hd
  exact hgap.not_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd)

/-- In the digit exclusion range, both offsets lie below the second modulus. -/
theorem exponent_lt {p a b m n Z : ℕ} (_hp : 2 ≤ p)
    (hab : a < b) (hbn : b < p ^ n)
    (ha : p ^ m ∣ Z - a) (hb : p ^ n ∣ Z - b) (hZ : b ≤ Z) : m < n :=
  exponent_lt_of_gap hab ((Nat.sub_le b a).trans_lt hbn) ha hb hZ

#print axioms exponent_lt_of_gap
#print axioms exponent_lt

end GrossCrossings.Directional.DigitExclusion60
