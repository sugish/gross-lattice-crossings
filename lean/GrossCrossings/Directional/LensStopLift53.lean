import GrossCrossings.Directional.LensStop53
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! # Integral lifting with the first signed list fixed

Each surviving mixed coefficient has its own index on the second list.
Its discrepancy is divisible by p², so only a multiple of p needs to
be added there. Both reduced-power tests see the original list.
-/

namespace GrossCrossings.Directional.LensStop53

open LensRelative52 LensContradiction47

variable {p Q K C P s : ℕ}

/-- Solving the integral equations needs no primality assumption.
The correction lives entirely in the second list and does not change
any of its residues, including those outside the mixed range. -/
theorem correct_second
    (hcong : ∀ i < width Q K, K.choose (Q-1-i) ≡
      p*C * (row P s i + row P s (i+1)) [MOD p^2]) :
    ∃ g : ℕ → ℤ, red p g = red p (signed C P s) ∧
      ∀ i < width Q K, Lift p (Q-1) K (signed C P s) g i := by
  have discrepancy (i : ℕ) :
      ∃ e : ℤ, i < width Q K →
        (K.choose (Q-1-i) : ℤ) - ((p*C * (row P s i + row P s (i+1)) : ℕ) : ℤ) =
          ((p^2 : ℕ) : ℤ) * e := by
    by_cases hi : i < width Q K
    · obtain ⟨e,he⟩ := (hcong i hi).symm.dvd
      exact ⟨e,fun _ => he⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose e he using discrepancy
  let g (i : ℕ) : ℤ := signed C P s i + (p : ℤ) * ((-1 : ℤ)^i * e i)
  refine ⟨g, ?_, ?_⟩
  · funext i
    unfold red g
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  · intro i hi
    unfold Lift g signed
    rw [sub_eq_iff_eq_add.mp (he i hi), pow_succ (-1 : ℤ) i]
    push_cast
    ring

/-- A joint lift preserving the reduced-power equations of both lists. -/
theorem lift (_hp : p.Prime)
    (hcong : ∀ i < width Q K, K.choose (Q-1-i) ≡
      p*C * (row P s i + row P s (i+1)) [MOD p^2])
    (hrow : Rows p Q K (signed C P s)) : Coefficients p Q K := by
  obtain ⟨g,hg,h⟩ := correct_second hcong
  refine ⟨signed C P s,g,hrow,?_,h⟩
  unfold Rows
  rw [hg]
  exact hrow

#print axioms correct_second
#print axioms lift

end GrossCrossings.Directional.LensStop53
