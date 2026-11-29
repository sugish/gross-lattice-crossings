import GrossCrossings.Residues

/-! Legendre symbols at the three odd primes dividing \(15p\). -/

namespace GrossCrossings.LocalSymbols

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem at_characteristic {p : ℕ} [Fact p.Prime] (hs : 59 ≤ p)
    (hr : p % 15 = 11 ∨ p % 15 = 14) : legendreSym p (-15) = -1 := by
  apply (legendreSym.eq_neg_one_iff p).mpr
  simpa using negFifteen_nonsquare (Fact.out : p.Prime) hs hr

theorem at_three {p : ℕ} (hr : p % 15 = 11 ∨ p % 15 = 14) :
    legendreSym 3 (-(p : ℤ)) = 1 := by
  have h : -(p : ℤ) % 3 = 1 := by omega
  rw [legendreSym.mod]
  simp only [Nat.cast_ofNat, h]
  exact legendreSym.at_one 3

theorem at_five {p : ℕ} (hr : p % 15 = 11 ∨ p % 15 = 14) :
    legendreSym 5 (-(p : ℤ)) = 1 := by
  have h : -(p : ℤ) % 5 = 4 ∨ -(p : ℤ) % 5 = 1 := by omega
  rw [legendreSym.mod]
  simp only [Nat.cast_ofNat]
  rcases h with h | h <;> rw [h] <;> norm_num

end GrossCrossings.LocalSymbols
