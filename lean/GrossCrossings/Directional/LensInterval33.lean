import GrossCrossings.Directional.LensPad33
import GrossCrossings.Directional.LensKoszul33
import GrossCrossings.Directional.LensComplement33
import GrossCrossings.Directional.LensFrameStable33
import GrossCrossings.Directional.LensPowers32

/-!
# The first interval of constant reduced TC for every odd prime

Everything through the jump at p is proved directly for the scalar quotient.
Only the assertion about arbitrarily late jumps retains the Euler data.
-/

namespace GrossCrossings.Directional.LensInterval33

open LensProfile31 LensRep33

variable {p : ℕ} [NeZero p]

theorem frame (hp : p.Prime) (ho : Odd p) : HasFrame p := by
  have h := realize_linear hp (LensKoszul33.koszul ho)
  obtain ⟨I, hI, a, ha⟩ := pad_common h
  exact LensFrameStable33.hasFrame (LensComplement33.complement a ha)

theorem initial (hp : p.Prime) (ho : Odd p) {m : ℕ} (hm : 2 * m < p) :
    T p m = ((4 * m + 1 : ℕ) : ℕ∞) := by
  apply LensPowers32.exact_of_binomial hp ho
  intro hd
  have h : p ∣ Nat.factorial (2 * m) := by
    rw [← Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2*m), Nat.mul_assoc]
    exact dvd_mul_of_dvd_left hd _
  exact (Nat.not_le.mpr hm) (hp.dvd_factorial.mp h)

theorem plateau (hp : p.Prime) (ho : Odd p) {m : ℕ}
    (hlo : (p - 1) / 2 ≤ m) (hhi : m ≤ p - 1) :
    T p m = ((2 * p - 1 : ℕ) : ℕ∞) :=
  profile hp ho (frame hp ho) (LensLower32.farber_grant hp ho) hlo hhi

theorem first_block (hp : p.Prime) (ho : Odd p) {m : ℕ} (hm : m < p) :
    T p m = ((min (4*m+1) (2*p-1) : ℕ) : ℕ∞) := by
  rcases lt_or_ge (2*m) p with h | h
  · rw [min_eq_left (by omega), initial hp ho h]
  · rw [min_eq_right (by omega)]
    exact plateau hp ho (by omega) (by omega)

theorem adjacent_equal (hp : p.Prime) (ho : Odd p) :
    T p (p - 2) = T p (p - 1) :=
  adjacent hp ho (frame hp ho) (LensLower32.farber_grant hp ho)

theorem not_strict (hp : p.Prime) (ho : Odd p) :
    ¬∀ m : ℕ, 1 ≤ m → T p (m - 1) < T p m := by
  intro h
  have := hp.two_le
  exact (ne_of_lt (h (p - 1) (by omega))) (adjacent_equal hp ho)

theorem next_jump (hp : p.Prime) (ho : Odd p) :
    T p (p - 1) + ((2 * p + 2 : ℕ) : ℕ∞) = T p p := by
  have := hp.two_le
  have ht := LensPowers32.at_powers hp ho 1
  rw [pow_one] at ht
  rw [plateau hp ho (by omega) le_rfl, ht, ← Nat.cast_add]
  congr 1
  omega

theorem flat_and_unbounded (hp : p.Prime) (ho : Odd p) (h : LensData31.Layers p) :
    T p (p - 2) = T p (p - 1) ∧
      ∀ N M : ℕ, ∃ a : ℕ, 1 ≤ a ∧ N < p ^ a ∧ T p (p ^ a - 1) + M < T p (p ^ a) :=
  ⟨adjacent_equal hp ho, LensPowers32.unbounded hp ho h⟩

#print axioms frame
#print axioms first_block
#print axioms plateau
#print axioms not_strict
#print axioms next_jump
#print axioms flat_and_unbounded

end GrossCrossings.Directional.LensInterval33
