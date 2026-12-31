import GrossCrossings.Directional.LensDiffPlan31
import GrossCrossings.Directional.LensLower32
import GrossCrossings.Directional.LensSampleMap31

/-!
# Jumps for odd prime-power cyclic orders

The order exponent `e` and the dimension exponent `a` are independent.
For the lower bound it suffices that the central binomial coefficient
is not divisible by `p`, so it is not divisible by `p^e` for any positive
`e`. The predecessor estimate requires a separate difference map.
-/

namespace GrossCrossings.Directional.LensOrder33

open LensProfile31
open LensData31 (Difference)

/-- The ceiling is attained at every power of the underlying prime. -/
theorem at_power {p e : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p) (he : 1 ≤ e) (a : ℕ) :
    T (p ^ e) (p ^ a) = ((4 * p ^ a + 1 : ℕ) : ℕ∞) := by
  have hpe : 1 < p ^ e := Nat.one_lt_pow (Nat.ne_of_gt he) hp.one_lt
  have hpa : 0 < p ^ a := Nat.pow_pos hp.pos
  apply le_antisymm
  · have h := LensDiffPlan31.from_difference_odd hpe ho.pow
      (by omega : p ^ a + 1 < 2 * p ^ a + 1) (LensSampleMap31.difference (p ^ e) (p ^ a))
    rw [show 2 * (2 * p ^ a + 1) - 1 = 4 * p ^ a + 1 by omega] at h
    exact h
  · apply LensLower32.farber_grant_cyclic (show Odd (p ^ e) from ho.pow) _ _ le_rfl
    intro hd
    have h3 : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨j, hj⟩ := ho
      omega
    exact LensPrime31.not_dvd_choose_pow hp h3 a ((dvd_pow_self p (Nat.ne_of_gt he)).trans hd)

/-- A difference map at the preceding dimension supplies the full additive gap. -/
theorem gap {p e a C : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p) (he : 1 ≤ e)
    (hc : C < p ^ a) (hd : Difference (p ^ e) (p ^ a) (2 * p ^ a - C)) :
    T (p ^ e) (p ^ a - 1) + ((2 * C + 2 : ℕ) : ℕ∞) ≤ T (p ^ e) (p ^ a) := by
  have hpe : 1 < p ^ e := Nat.one_lt_pow (Nat.ne_of_gt he) hp.one_lt
  have hprev : T (p ^ e) (p ^ a - 1) ≤ ((2 * (2 * p ^ a - C) - 1 : ℕ) : ℕ∞) := by
    unfold T
    rw [Nat.sub_add_cancel (Nat.pow_pos hp.pos)]
    exact LensDiffPlan31.from_difference_odd hpe ho.pow (by omega) hd
  refine le_trans (add_le_add hprev le_rfl) ?_
  rw [← Nat.cast_add, at_power hp ho he,
    show 2 * (2 * p ^ a - C) - 1 + (2 * C + 2) = 4 * p ^ a + 1 by omega]

#print axioms at_power
#print axioms gap

end GrossCrossings.Directional.LensOrder33
