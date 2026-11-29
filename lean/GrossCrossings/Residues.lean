import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace GrossCrossings

/-- The norm form of discriminant −15 is anisotropic at the primes of both families. -/
theorem negFifteen_nonsquare {p : ℕ} (hp : p.Prime) (hsize : 59 ≤ p)
    (hfamily : p % 15 = 11 ∨ p % 15 = 14) : ¬ IsSquare (-15 : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have h15 : p % 60 % 15 = p % 15 := Nat.mod_mod_of_dvd _ (by decide)
  have h2 : p % 60 % 2 = p % 2 := Nat.mod_mod_of_dvd _ (by decide)
  have ho : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hr : p % 60 = 11 ∨ p % 60 = 29 ∨ p % 60 = 41 ∨ p % 60 = 59 := by
    have := Nat.mod_lt p (by decide : 0 < 60)
    omega
  have hchar : legendreSym p (-15) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right (-15) hodd]
    change jacobiSym (-15) (p % 60) = -1
    rcases hr with h | h | h | h <;> rw [h] <;> norm_num
  simpa using (legendreSym.eq_neg_one_iff p).mp hchar

/-- Vanishing of the binary norm modulo an inert prime forces both coordinates
to vanish. Completing the square gives the discriminant −15. -/
theorem binaryNorm_zero {K : Type*} [Field K] (hns : ¬ IsSquare (-15 : K))
    {x y : K} (h : x ^ 2 + x*y + 4*y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst y
    simp at h
    exact ⟨h, rfl⟩
  · exfalso
    apply hns
    refine ⟨(2*x+y)/y, ?_⟩
    field_simp
    linear_combination -4 * h

end GrossCrossings
