import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Ideal.Basic

/-! The first filtration step from the mixed terms of a prime-power expansion. -/

namespace GrossCrossings.Directional.LensLeading36

variable {R A : Type*} [CommRing R] [CommRing A]
variable {F : ℕ → Ideal R} {f : R →+* A} {X Y Z : R} {u v : A} {p b e : ℕ}

/-- Every mixed term in the reduction contains the factor p u v.
No characteristic condition is imposed on the whole target ring. -/
theorem leading_mixed (hp : p.Prime) (hf : ∀ x, f x = 0 → x ∈ F 1)
    (hz : f Z = (u + v) ^ (p ^ b)) (hx : f X = u ^ (p ^ b)) (hy : f Y = v ^ (p ^ b))
    (huv : ((p : A) * u * v) ^ e = 0) : (Z - X - Y) ^ e ∈ F 1 := by
  obtain ⟨w, hw⟩ := exists_add_pow_prime_pow_eq hp u v b
  apply hf
  rw [map_pow, map_sub, map_sub, hz, hx, hy, hw, sub_sub, add_sub_cancel_left,
    mul_pow, huv, zero_mul]

/-- It suffices that just the first input be killed by p^e. -/
theorem leading_pow (hp : p.Prime) (he : 0 < e) (hf : ∀ x, f x = 0 → x ∈ F 1)
    (hz : f Z = (u + v) ^ (p ^ b)) (hx : f X = u ^ (p ^ b)) (hy : f Y = v ^ (p ^ b))
    (hu : (p : A) ^ e * u = 0) : (Z - X - Y) ^ e ∈ F 1 := by
  apply leading_mixed hp hf hz hx hy
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [mul_pow, mul_pow, pow_succ' u, ← mul_assoc, hu, zero_mul, zero_mul]

theorem leading (hp : p.Prime) (hf : ∀ x, f x = 0 → x ∈ F 1)
    (hz : f Z = (u + v) ^ (p ^ b)) (hx : f X = u ^ (p ^ b)) (hy : f Y = v ^ (p ^ b))
    (hu : (p : A) * u = 0) : Z - X - Y ∈ F 1 := by
  simpa using leading_pow hp (Nat.zero_lt_one) hf hz hx hy (by simpa using hu)

#print axioms leading_mixed
#print axioms leading_pow
#print axioms leading

end GrossCrossings.Directional.LensLeading36
