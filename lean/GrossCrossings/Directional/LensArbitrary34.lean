import GrossCrossings.Directional.LensDiffPlan31
import GrossCrossings.Directional.LensLower32
import GrossCrossings.Directional.LensMultiple34

/-!
# Adjacent jumps at arbitrary odd cyclic orders

A cut at the preceding dimension bounds its reduced complexity by a
finite integer. A central binomial coefficient nonzero modulo the order
gives the lower bound at the next dimension. A single prime divisor of
the order suffices to find suitable multiples for any prescribed cut.
-/

namespace GrossCrossings.Directional.LensArbitrary34

open LensProfile31
open LensData31 (Difference)

private theorem previous {N q C : ℕ} [NeZero N] (hn : 1 < N) (ho : Odd N)
    (hc : C < q) (hd : Difference N q (2 * q - C)) :
    T N (q - 1) ≤ ((2 * (2 * q - C) - 1 : ℕ) : ℕ∞) := by
  unfold T
  rw [Nat.sub_add_cancel (show 1 ≤ q by omega)]
  exact LensDiffPlan31.from_difference_odd hn ho (by omega) hd

/-- A cut of size `C` forces a jump of at least `2 * C + 2`. -/
theorem gap {N q C : ℕ} [NeZero N] (hn : 1 < N) (ho : Odd N)
    (hbin : ¬N ∣ (2 * q).choose q) (hc : C < q) (hd : Difference N q (2 * q - C)) :
    T N (q - 1) + ((2 * C + 2 : ℕ) : ℕ∞) ≤ T N q := by
  refine le_trans (add_le_add (previous hn ho hc hd) le_rfl) ?_
  rw [← Nat.cast_add, show 2 * (2 * q - C) - 1 + (2 * C + 2) = 4 * q + 1 by omega]
  exact LensLower32.farber_grant_cyclic ho q q le_rfl hbin

/-- Cuts of every size along positive multiples yield arbitrarily large
adjacent jumps beyond every specified index. -/
theorem unbounded {N : ℕ} [NeZero N] (hn : 1 < N) (ho : Odd N)
    (hcut : ∀ C : ℕ, 2 ≤ C → ∃ R : ℕ, 0 < R ∧
      ∀ q : ℕ, R ∣ q → C < q → Difference N q (2 * q - C)) (L M : ℕ) :
    ∃ q : ℕ, L < q ∧ T N (q - 1) + M < T N q := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hop : Odd p := by
    obtain ⟨r, hr⟩ := hpn
    rw [hr] at ho
    exact (Nat.odd_mul.mp ho).1
  let C := L + M + 2
  obtain ⟨R, hr, hR⟩ := hcut C (by unfold C; omega)
  obtain ⟨q, hq, hmul, hbin⟩ :=
    LensMultiple34.exists_multiple hp hop ((C + 1) * R) (Nat.mul_pos (Nat.succ_pos C) hr)
  have hc : C < q := Nat.le_of_dvd hq ((dvd_mul_right (C + 1) R).trans hmul)
  have hd := hR q ((dvd_mul_left R (C + 1)).trans hmul) hc
  have hfin : T N (q - 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (previous hn ho hc hd)
  refine ⟨q, by unfold C at hc; omega, ?_⟩
  refine lt_of_lt_of_le ?_ (gap hn ho (fun h => hbin (hpn.trans h)) hc hd)
  apply (ENat.add_lt_add_iff_left hfin).mpr
  exact ENat.natCast_lt_natCast.mpr (by unfold C; omega)

#print axioms gap
#print axioms unbounded

end GrossCrossings.Directional.LensArbitrary34
