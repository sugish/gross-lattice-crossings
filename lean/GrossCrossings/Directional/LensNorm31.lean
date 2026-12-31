import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring

/-! # Powers of the cyclic norm element

The coefficient is computed in the natural numbers before casting into the
ring. The formula therefore holds even when the group order is a zero divisor.
-/

namespace GrossCrossings.Directional.LensNorm31

open Finset

variable {R : Type*} [CommRing R] {N : ℕ} {w : R}

/-- The sum over a cyclic group evaluated at `w`. -/
def S (N : ℕ) (w : R) : R := ∑ i ∈ range N, w ^ i

theorem mul_S (h : w ^ N = 1) : w * S N w = S N w := by
  have he := mul_geom_sum w N
  rw [h, sub_self, sub_mul, one_mul] at he
  exact sub_eq_zero.mp he

theorem pow_mul_S (h : w ^ N = 1) (i : ℕ) : w ^ i * S N w = S N w := by
  induction i with
  | zero => rw [pow_zero, one_mul]
  | succ i ih => rw [pow_succ, mul_assoc, mul_S h, ih]

theorem S_sq (h : w ^ N = 1) : S N w ^ 2 = (N : R) * S N w := by
  calc
    _ = (∑ i ∈ range N, w ^ i) * S N w := sq _
    _ = ∑ _i ∈ range N, S N w := by simp only [sum_mul, pow_mul_S h]
    _ = (N : R) * S N w := by rw [sum_const, card_range, nsmul_eq_mul]

/-- The integer coefficient of the norm element. -/
def coeff (N n : ℕ) : ℕ := ((1 + N) ^ n - 1) / N

theorem pow_sub_one_eq (N n : ℕ) :
    (1 + N) ^ n - 1 = (∑ i ∈ range n, (1 + N) ^ i) * N := by
  rw [Nat.add_comm 1 N, ← geom_sum_mul_add N n, Nat.add_sub_cancel]

theorem coeff_eq_sum (hN : 0 < N) (n : ℕ) :
    coeff N n = ∑ i ∈ range n, (1 + N) ^ i := by
  rw [coeff, pow_sub_one_eq, Nat.mul_div_cancel _ hN]

theorem coeff_succ (hN : 0 < N) (n : ℕ) :
    coeff N (n + 1) = (1 + N) * coeff N n + 1 := by
  rw [coeff_eq_sum hN, coeff_eq_sum hN, geom_sum_succ]

/-- The quadratic relation alone determines all powers of `1 + s`. -/
theorem one_add_pow_of_sq (hN : 0 < N) {s : R} (hs : s ^ 2 = (N : R) * s) (n : ℕ) :
    (1 + s) ^ n = 1 + (coeff N n : R) * s := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [pow_succ, ih, coeff_succ hN, mul_add, mul_one, add_mul, one_mul,
      mul_assoc _ s s, ← sq s, hs]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    ring

theorem one_add_S_pow (hN : 0 < N) (h : w ^ N = 1) (n : ℕ) :
    (1 + S N w) ^ n = 1 + (coeff N n : R) * S N w :=
  one_add_pow_of_sq hN (S_sq h) n

/-- For every odd prime divisor of the order, the coefficient has
the same valuation as the exponent. Both sides are zero at `n = 0`
under the convention of `padicValNat`. -/
theorem padicValNat_coeff {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hN : 0 < N) (hd : p ∣ N) (n : ℕ) :
    padicValNat p (coeff N n) = padicValNat p n := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hn : n = 0
  · simp [hn, coeff]
  have hdiv : N ∣ (1 + N) ^ n - 1 := by
    rw [pow_sub_one_eq]
    exact dvd_mul_left _ _
  have hx : ¬p ∣ 1 + N := fun h => hp.not_dvd_one ((Nat.dvd_add_left hd).mp h)
  have hv := padicValNat.pow_sub_pow ho (show 1 < 1 + N by omega)
    (by simpa using hd) hx hn
  simp only [one_pow, Nat.add_sub_cancel_left] at hv
  rw [coeff, padicValNat.div_of_dvd hdiv, hv, Nat.add_sub_cancel_left]

theorem padicValNat_coeff_prime_pow {p e : ℕ} (hp : p.Prime) (ho : Odd p)
    (he : 1 ≤ e) (n : ℕ) :
    padicValNat p (coeff (p ^ e) n) = padicValNat p n :=
  padicValNat_coeff hp ho (pow_pos hp.pos _) (dvd_pow_self p (by omega)) n

#print axioms S_sq
#print axioms one_add_S_pow
#print axioms padicValNat_coeff_prime_pow

end GrossCrossings.Directional.LensNorm31
