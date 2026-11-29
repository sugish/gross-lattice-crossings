import GrossCrossings.Family

/-! Coordinate content and simultaneous divisibility in an integral basis. -/

namespace GrossCrossings.PrimitiveContent

/-- A vector has content one exactly when no integer at least two divides
all three coordinates. This also excludes the zero vector. -/
theorem accepted_iff (x y z : ℤ) :
    Family.accepted true x y z ↔ ∀ (m : ℕ), 2 ≤ m →
      ¬ ((m : ℤ) ∣ x ∧ (m : ℤ) ∣ y ∧ (m : ℤ) ∣ z) := by
  let g := (x.natAbs.gcd y.natAbs).gcd z.natAbs
  have common (m : ℕ) :
      ((m : ℤ) ∣ x ∧ (m : ℤ) ∣ y ∧ (m : ℤ) ∣ z) ↔ m ∣ g := by
    simp only [g, Int.ofNat_dvd_left, Nat.dvd_gcd_iff, and_assoc]
  change (true = true → g = 1) ↔ _
  constructor
  · intro h m hm hdiv
    have hd := (common m).mp hdiv
    rw [h rfl] at hd
    have := Nat.dvd_one.mp hd
    omega
  · intro h _
    by_cases hz : g = 0
    · exact False.elim (h 2 (by decide) ((common 2).mpr (by simp [hz])))
    · by_contra hn
      exact h g (by omega) ((common g).mpr dvd_rfl)

end GrossCrossings.PrimitiveContent
