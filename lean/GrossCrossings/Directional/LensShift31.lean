import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Ring

/-!
# A shifted three-term expansion in a commutative ring

After the two binomial expansions, the shifts enter the exponents of X
and Y only. The inner binomial coefficient still has unshifted indices.
-/

namespace GrossCrossings.Directional.LensShift31

variable {R : Type*} [CommRing R] {I : Ideal R} {X Y Z E : R} {k l j M D : ℕ}

/-- The form with the error term named separately. -/
theorem shift_mem_of_eq (hE : E = Z - X - Y) (hD : 0 < D) (hM : 0 < M)
    (he : k + l + j + 1 = 2 * M)
    (hX : X ^ (M * D) ∈ I) (hY : Y ^ (M * D) ∈ I) (hpow : E ^ D ∈ I)
    (ht : ∀ x y r : ℕ, 0 < r → r < D → x + k * D < M * D → y + l * D < M * D →
      (x + k * D) + (y + l * D) + r + 1 = 2 * (M * D) →
      ((x + y).choose x : R) * (X ^ (x + k * D) * Y ^ (y + l * D) * E ^ r) ∈ I) :
    X ^ (k * D) * Y ^ (l * D) * Z ^ ((j + 1) * D - 1) ∈ I := by
  have term (x y r : ℕ) (hs : (x + k * D) + (y + l * D) + r + 1 = 2 * (M * D)) :
      ((x + y).choose x : R) * (X ^ (x + k * D) * Y ^ (y + l * D) * E ^ r) ∈ I := by
    by_cases hx : M * D ≤ x + k * D
    · exact I.mul_mem_left _ (I.mul_mem_right _
        (I.mul_mem_right _ (I.pow_mem_of_pow_mem hX hx)))
    by_cases hy : M * D ≤ y + l * D
    · exact I.mul_mem_left _ (I.mul_mem_right _
        (I.mul_mem_left _ (I.pow_mem_of_pow_mem hY hy)))
    by_cases hr : D ≤ r
    · exact I.mul_mem_left _ (I.mul_mem_left _ (I.pow_mem_of_pow_mem hpow hr))
    exact ht x y r (by omega) (by omega) (by omega) (by omega) hs
  have hs := congrArg (fun t => t * D) he
  simp only [add_mul, one_mul, mul_assoc] at hs
  have hd : 0 < (j + 1) * D := Nat.mul_pos (Nat.succ_pos j) hD
  have hm : 0 < M * D := Nat.mul_pos hM hD
  let n := (j + 1) * D - 1
  have hn : k * D + l * D + n + 1 = 2 * (M * D) := by
    unfold n
    rw [add_mul, one_mul] at hd ⊢
    omega
  change X ^ (k * D) * Y ^ (l * D) * Z ^ n ∈ I
  rw [show Z = E + (X + Y) by rw [hE]; ring, add_pow, Finset.mul_sum]
  apply I.sum_mem
  intro r hr
  have hrn := Finset.mem_range.mp hr
  rw [add_pow, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply I.sum_mem
  intro x hx
  have hxn := Finset.mem_range.mp hx
  have hc := term x (n - r - x) r (by omega)
  rw [show x + (n - r - x) = n - r by omega, pow_add, pow_add] at hc
  convert I.mul_mem_left (n.choose r : R) hc using 1
  ring

/-- The shifted ideal membership test with error term Z - X - Y. -/
theorem shift_mem (hD : 0 < D) (hM : 0 < M) (he : k + l + j + 1 = 2 * M)
    (hX : X ^ (M * D) ∈ I) (hY : Y ^ (M * D) ∈ I) (hpow : (Z - X - Y) ^ D ∈ I)
    (ht : ∀ x y r : ℕ, 0 < r → r < D → x + k * D < M * D → y + l * D < M * D →
      (x + k * D) + (y + l * D) + r + 1 = 2 * (M * D) →
      ((x + y).choose x : R) *
        (X ^ (x + k * D) * Y ^ (y + l * D) * (Z - X - Y) ^ r) ∈ I) :
    X ^ (k * D) * Y ^ (l * D) * Z ^ ((j + 1) * D - 1) ∈ I :=
  shift_mem_of_eq rfl hD hM he hX hY hpow ht

#print axioms shift_mem

end GrossCrossings.Directional.LensShift31
