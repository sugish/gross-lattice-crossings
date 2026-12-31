import GrossCrossings.Directional.LensComparison31
import GrossCrossings.Directional.LensCoef31
import GrossCrossings.Directional.LensSeriesMax31

/-!
# The valuation test with independent truncation and power

Here `m` controls the reciprocal truncation, while `n` is the power in
the norm comparison. The identification of the additive order of `a-1`
with the prime power from the denominators is an explicit hypothesis.
-/

namespace GrossCrossings.Directional.LensRect31

open GrossCrossings.Directional.LensProj31 GrossCrossings.Directional.LensNorm31
open GrossCrossings.Directional.LensComparison31 GrossCrossings.Directional.LensCoef31
open GrossCrossings.Directional.LensSeries31 GrossCrossings.Directional.LensSeriesMax31

variable {R : Type*} [CommRing R] {p e d N m n : ℕ} {c : ℕ → ℚ}

/-- For a positive modulus divisible by an odd prime, compare the norm powers
by the valuation of the exponent, given a prime-power additive order. -/
theorem comparison_iff_val (hp : p.Prime) (ho : Odd p) (hN : 0 < N) (hd : p ∣ N)
    (hn : 0 < n) (a : R) (ha : a ^ N = 1) (hx : addOrderOf (a - 1) = p ^ d)
    (u : AddMonoidAlgebra R (ZMod N)) (hu : IsUnit u) :
    (1 + S N (a • η R N)) ^ n * u = (1 + S N (η R N)) ^ n * u ↔
      d ≤ padicValNat p n := by
  have hN2 : 2 ≤ N := hp.two_le.trans (Nat.le_of_dvd hN hd)
  exact (comparison_iff hN2 a ha n u hu).trans
    (coeff_nsmul_eq_zero_iff_val hp ho hx hN hd hn)

/-- The first `m-1` reciprocal coefficients determine the stated threshold
if their largest denominator exponent gives the additive order. -/
theorem comparison_iff_den_max (hp : p.Prime) (ho : Odd p) (he : 0 < e)
    (hN : N = p ^ e) (hm : 2 ≤ m) (hn : 0 < n) (hc : Reciprocal p e c)
    (a : R) (ha : a ^ N = 1)
    (hx : addOrderOf (a - 1) = p ^ ((Finset.range (m - 1)).sup
      (fun i => padicValNat p (c i).den)))
    (u : AddMonoidAlgebra R (ZMod N)) (hu : IsUnit u) :
    (1 + S N (a • η R N)) ^ n * u = (1 + S N (η R N)) ^ n * u ↔
      e + (m - 2) / (p - 1) ≤ padicValNat p n := by
  let : Fact p.Prime := ⟨hp⟩
  rw [reciprocal_den_max he hc (by omega : 0 < m - 1),
    show m - 1 - 1 = m - 2 by omega] at hx
  have hpos : 0 < N := hN.symm ▸ pow_pos hp.pos _
  have hd : p ∣ N := hN.symm ▸ dvd_pow_self p he.ne'
  exact comparison_iff_val hp ho hpos hd hn a ha hx u hu

/-- For `N = 3`, `m = 6`, `n = 9` the threshold is three and the valuation is two. -/
theorem threshold_fails_three :
    1 + (6 - 2) / (3 - 1) = (3 : ℕ) ∧ padicValNat 3 9 = 2 ∧
    ¬ (1 + (6 - 2) / (3 - 1) ≤ padicValNat 3 9) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hval : padicValNat 3 9 = 2 := padicValNat.prime_pow (p := 3) 2
  rw [hval]
  decide

/-- At this threshold the two ninth powers differ for every common unit
as soon as the additive order is `27`. -/
theorem comparison_fails_three (a : R) (ha : a ^ 3 = 1) (hx : addOrderOf (a - 1) = 27)
    (u : AddMonoidAlgebra R (ZMod 3)) (hu : IsUnit u) :
    (1 + S 3 (a • η R 3)) ^ 9 * u ≠ (1 + S 3 (η R 3)) ^ 9 * u := by
  intro heq
  exact threshold_fails_three.2.2
    ((comparison_iff_val (d := 3) Nat.prime_three ⟨1, rfl⟩ (by decide : 0 < 3)
      (dvd_refl _) (by decide : 0 < 9) a ha hx u hu).mp heq)

#print axioms comparison_iff_den_max
#print axioms comparison_fails_three

end GrossCrossings.Directional.LensRect31
