import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Divisibility.Units
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-!
# Prime torsion and nilpotent elements

If `1 + x` is a `p`th root of unity and `x` is nilpotent, multiplying `x` by
`p` introduces at least `p - 1` additional factors of `x`. The argument
requires no characteristic assumption on the ring.
-/

namespace GrossCrossings.Directional.LensNil31

open Finset

variable {R : Type*} [CommRing R] {x : R} {p C L : ℕ}

/-- The linear term in the binomial expansion has a unit correction factor. -/
theorem pow_dvd_nsmul (hp : p.Prime) (hx : IsNilpotent x) (hu : (1 + x) ^ p = 1) :
    x ^ p ∣ p • x := by
  let f : ℕ → R := fun k => x ^ (k - 1) * ↑(p.choose k / p)
  have h1 : 1 ∈ Ioo 0 p := mem_Ioo.mpr ⟨zero_lt_one, hp.one_lt⟩
  have hf : f 1 = 1 := by simp [f, Nat.div_self hp.pos]
  have hd : x ∣ ∑ k ∈ (Ioo 0 p).erase 1, f k := by
    apply dvd_sum
    intro k hk
    obtain ⟨hne, hi⟩ := mem_erase.mp hk
    have hk0 := (mem_Ioo.mp hi).1
    exact dvd_mul_of_dvd_left (dvd_pow_self x (show k - 1 ≠ 0 by omega)) _
  obtain ⟨z, hz⟩ := hd
  have hsum : ∑ k ∈ Ioo 0 p, f k = 1 + x * z := by
    rw [← add_sum_erase _ _ h1, hf, hz]
  have hb : (x + 1) ^ p = x ^ p + 1 + (p : R) * x * (1 + x * z) := by
    rw [← hsum]
    simpa only [f, one_pow, mul_one] using add_pow_prime_eq hp x (1 : R)
  have hnil : IsNilpotent (x * z) := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩
  rw [nsmul_eq_mul]
  apply hnil.isUnit_one_add.dvd_mul_right.mp
  rw [add_comm 1 x, hb, add_comm (x ^ p) 1, add_assoc, add_eq_left] at hu
  refine ⟨-1, ?_⟩
  rw [mul_neg_one]
  exact eq_neg_of_add_eq_zero_right hu

/-- Iterated divisibility before imposing a bound on the nilpotence index. -/
theorem pow_dvd_pow_nsmul (hp : p.Prime) (hx : IsNilpotent x) (hu : (1 + x) ^ p = 1)
    (L : ℕ) : x ^ (1 + L * (p - 1)) ∣ (p ^ L : ℕ) • x := by
  obtain ⟨z, hz⟩ := pow_dvd_nsmul hp hx hu
  rw [nsmul_eq_mul] at hz
  rw [nsmul_eq_mul, Nat.cast_pow]
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨v * z, ?_⟩
    have he : 1 + (L + 1) * (p - 1) = p + L * (p - 1) := by
      rw [Nat.succ_mul]
      have := hp.pos
      omega
    rw [he, pow_add x, pow_succ' (p : R), mul_assoc, hv, pow_add x, pow_one]
    calc
      _ = ((p : R) * x) * (x ^ (L * (p - 1)) * v) := by ring
      _ = _ := by rw [hz]; ring

/-- Nilpotence bounds the additive order of a translated prime root of unity. -/
theorem pow_nsmul_eq_zero (hp : p.Prime) (hx : x ^ C = 0) (hu : (1 + x) ^ p = 1)
    (hC : C ≤ 1 + L * (p - 1)) : (p ^ L : ℕ) • x = 0 := by
  have hd := (pow_dvd_pow x hC).trans (pow_dvd_pow_nsmul hp ⟨C, hx⟩ hu L)
  simpa only [hx, zero_dvd_iff] using hd

/-- The mixed terms vanish as soon as the first summand is killed by `p`. -/
theorem add_pow_of_nsmul_eq_zero (hp : p.Prime) (hx : p • x = 0) (y : R) (L : ℕ) :
    (x + y) ^ (p ^ L) = x ^ (p ^ L) + y ^ (p ^ L) := by
  obtain ⟨z, hz⟩ := exists_add_pow_prime_pow_eq hp x y L
  rw [nsmul_eq_mul] at hx
  rw [hz, hx, zero_mul, zero_mul, add_zero]

end GrossCrossings.Directional.LensNil31
