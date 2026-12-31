import GrossCrossings.Directional.LensNorm31
import Mathlib.GroupTheory.OrderOfElement

/-! Additive annihilation by the coefficient of the cyclic norm. -/

namespace GrossCrossings.Directional.LensCoef31

open GrossCrossings.Directional.LensNorm31

variable {R : Type*} [CommRing R] {x : R} {p d N n e : ℕ}

/-- Positivity is needed because the natural-number valuation assigns zero to zero. -/
theorem coeff_pos (hN : 0 < N) (hn : 0 < n) : 0 < coeff N n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ n =>
    rw [coeff_succ hN]
    exact Nat.succ_pos _

theorem nsmul_eq_zero_iff_val (hp : p.Prime) (hx : addOrderOf x = p ^ d) (hn : 0 < n) :
    n • x = 0 ↔ d ≤ padicValNat p n := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hx, padicValNat_dvd_iff_le hn.ne']

/-- A positive modulus divisible by the odd prime suffices for the valuation test. -/
theorem coeff_nsmul_eq_zero_iff_val (hp : p.Prime) (ho : Odd p)
    (hx : addOrderOf x = p ^ d) (hN : 0 < N) (hd : p ∣ N) (hn : 0 < n) :
    coeff N n • x = 0 ↔ d ≤ padicValNat p n := by
  rw [nsmul_eq_zero_iff_val hp hx (coeff_pos hN hn), padicValNat_coeff hp ho hN hd]

theorem coeff_nsmul_eq_zero_iff (hp : p.Prime) (ho : Odd p)
    (hx : addOrderOf x = p ^ d) (hN : 0 < N) (hd : p ∣ N) (hn : 0 < n) :
    coeff N n • x = 0 ↔ n • x = 0 :=
  (coeff_nsmul_eq_zero_iff_val hp ho hx hN hd hn).trans (nsmul_eq_zero_iff_val hp hx hn).symm

/-- For prime power modulus the two equivalences hold with the quotient taken in ℕ. -/
theorem prime_pow_iff (hp : p.Prime) (ho : Odd p) (he : 1 ≤ e)
    (hN : N = p ^ e) (hx : addOrderOf x = p ^ d) (hn : 0 < n) :
    ((((1 + N) ^ n - 1) / N) • x = 0 ↔ n • x = 0) ∧
      (n • x = 0 ↔ d ≤ padicValNat p n) := by
  subst N
  exact ⟨coeff_nsmul_eq_zero_iff hp ho hx (pow_pos hp.pos _) (dvd_pow_self p (by omega)) hn,
    nsmul_eq_zero_iff_val hp hx hn⟩

#print axioms prime_pow_iff

end GrossCrossings.Directional.LensCoef31
