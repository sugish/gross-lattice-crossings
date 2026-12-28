import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# A simultaneous unit value of a primitive binary form at odd modulus

A positive power of each diagonal coefficient acts as its support
indicator in every residue field. The resulting witnesses work for
non-squarefree moduli and also for modulus one.
-/

namespace GrossCrossings.Directional.ReturnUnit

variable {d : ℕ} [NeZero d]

/-- Finiteness gives one exponent simultaneously at every prime. -/
private theorem selector (a : ZMod d) :
    ∃ e : ZMod d, ∀ (p : ℕ) [Fact p.Prime] (f : ZMod d →+* ZMod p),
      (f a = 0 → f e = 0) ∧ (f a ≠ 0 → f e = 1) := by
  have hh : ∃ m n : ℕ, m < n ∧ a ^ m = a ^ n := by
    obtain ⟨m, n, hmn, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun t : ℕ => a ^ t)
    rcases hmn.lt_or_gt with h | h
    · exact ⟨m, n, h, he⟩
    · exact ⟨n, m, h, he.symm⟩
  obtain ⟨m, n, hmn, he⟩ := hh
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  refine ⟨a ^ (k + 1), ?_⟩
  intro p hp f
  rw [map_pow]
  constructor
  · intro h
    rw [h, pow_succ, mul_zero]
  · intro h
    have ht := congrArg f he
    simp only [map_pow, map_mul, pow_succ, pow_add] at ht
    apply mul_left_cancel₀ (pow_ne_zero m h)
    rw [pow_succ, ← mul_assoc, ← ht, mul_one]

private theorem unit_of_reductions (v : ZMod d)
    (h : ∀ (p : ℕ) [Fact p.Prime] (hp : p ∣ d),
      ZMod.castHom hp (ZMod p) v ≠ 0) : IsUnit v := by
  suffices hc : v.val.Coprime d by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime v.val d).mpr hc
  by_contra hn
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hn
  let _ : Fact p.Prime := ⟨hp⟩
  have hpd := hpg.trans (Nat.gcd_dvd_right v.val d)
  have hpv := hpg.trans (Nat.gcd_dvd_left v.val d)
  apply h p hpd
  have ht : ZMod.castHom hpd (ZMod p) (v.val : ZMod d) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact hpv
  rwa [ZMod.natCast_zmod_val] at ht

/-- Choose the second axis where a is nonzero, the first axis where only
b is nonzero, and their sum when both diagonal coefficients vanish. -/
theorem exists_unit (hd : Odd d) (a b u : ZMod d)
    (h : ∃ i j k : ZMod d, i * a + j * b + k * u = 1) :
    ∃ x y : ZMod d, IsUnit (b * x ^ 2 - 2 * u * x * y + a * y ^ 2) := by
  obtain ⟨i, j, k, hk⟩ := h
  obtain ⟨e, he⟩ := selector a
  obtain ⟨g, hg⟩ := selector b
  refine ⟨1 - e, 1 - (1 - e) * g, unit_of_reductions _ ?_⟩
  intro p hp hpd
  let f := ZMod.castHom hpd (ZMod p)
  change f _ ≠ 0
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one]
  by_cases ha : f a = 0
  · rw [(he p f).1 ha]
    by_cases hb : f b = 0
    · have hu : f u ≠ 0 := by
        intro hz
        have hi := congrArg f hk
        simp [ha, hb, hz] at hi
      have htwo : (2 : ZMod p) ≠ 0 := by
        intro ht
        have hdv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using ht)
        have hp2 := ((Nat.dvd_prime Nat.prime_two).mp hdv).resolve_left hp.out.ne_one
        have h2d : 2 ∣ d := hp2 ▸ hpd
        obtain ⟨q, hq⟩ := hd
        omega
      simp [ha, hb, (hg p f).1 hb, hu, htwo]
    · simpa [ha, (hg p f).2 hb] using hb
  · simpa [(he p f).2 ha] using ha

end GrossCrossings.Directional.ReturnUnit
