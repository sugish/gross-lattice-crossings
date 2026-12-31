import GrossCrossings.Directional.LensLower32
import GrossCrossings.Directional.LensCeiling32
import GrossCrossings.Directional.LensJump31

/-!
# Values at powers and jumps from the preceding index

The equalities for all indices passing the binomial test, including powers,
have no topological hypotheses. The predecessor estimate still needs the
filtered Euler construction, explicitly recorded in LensData31.Layers.
-/

namespace GrossCrossings.Directional.LensPowers32

open LensProfile31 LensData31

variable {p : ℕ} [NeZero p]

theorem exact_of_binomial (hp : p.Prime) (ho : Odd p) {m : ℕ}
    (h : ¬p ∣ (2 * m).choose m) :
    T p m = ((4 * m + 1 : ℕ) : ℕ∞) :=
  le_antisymm (LensCeiling32.ceiling hp ho m) (LensLower32.farber_grant hp ho m m le_rfl h)

theorem at_powers (hp : p.Prime) (ho : Odd p) (a : ℕ) :
    T p (p ^ a) = ((4 * p ^ a + 1 : ℕ) : ℕ∞) := by
  apply exact_of_binomial hp ho
  apply LensPrime31.not_dvd_choose_pow hp _ a
  have := hp.two_le
  obtain ⟨j, hj⟩ := ho
  omega

theorem gap (hp : p.Prime) (ho : Odd p) (hD : Layers p) {a : ℕ} (ha : 1 ≤ a) :
    T p (p ^ a - 1) + ((2 * ((a / 2) * (p - 1)) + 4 : ℕ) : ℕ∞) ≤ T p (p ^ a) :=
  LensJump31.gap hp ho hD (LensLower32.farber_grant hp ho) ha

theorem unbounded (hp : p.Prime) (ho : Odd p) (hD : Layers p)
    (N M : ℕ) : ∃ a : ℕ, 1 ≤ a ∧ N < p ^ a ∧
      T p (p ^ a - 1) + M < T p (p ^ a) :=
  LensJump31.unbounded hp ho hD (LensLower32.farber_grant hp ho) N M

#print axioms exact_of_binomial
#print axioms at_powers
#print axioms gap
#print axioms unbounded

end GrossCrossings.Directional.LensPowers32
