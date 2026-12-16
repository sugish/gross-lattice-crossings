import GrossCrossings.Directional.MarkedPlane
import Mathlib.Data.Nat.Prime.Int

/-!
# Consistency of the three pairing signs

A second triple need not be linearly independent. Only the divisibility
of its determinant is used. The argument also allows vanishing pairings.
-/

open Matrix
namespace GrossCrossings.Directional

namespace RigiditySign

private theorem signed {x a : ℤ} (h : x = a ∨ x = -a) :
    ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ x = i*a := by
  rcases h with rfl | rfl
  · exact ⟨1, Or.inl rfl, by ring⟩
  · exact ⟨-1, Or.inr rfl, by ring⟩

/-- Signs on the two edges incident to vertex zero suffice. If an edge
vanishes its sign can be chosen to control the remaining edge. -/
theorem match_three {x y z a b c : ℤ}
    (hx : x = a ∨ x = -a) (hy : y = b ∨ y = -b) (hz : z = c ∨ z = -c)
    (he : x*y*z = a*b*c) :
    ∃ i j : ℤ, (i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1) ∧
      x = i*a ∧ y = j*b ∧ z = i*j*c := by
  obtain ⟨i, hi, xi⟩ := signed hx
  obtain ⟨j, hj, yj⟩ := signed hy
  obtain ⟨k, hk, zk⟩ := signed hz
  by_cases ha : a = 0
  · refine ⟨j*k,j,?_,hj,?_,yj,?_⟩
    · rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> decide
    · rw [xi, ha, mul_zero, mul_zero]
    · rw [zk]
      rcases hj with rfl|rfl <;> ring
  by_cases hb : b = 0
  · refine ⟨i,i*k,hi,?_,xi,?_,?_⟩
    · rcases hi with rfl|rfl <;> rcases hk with rfl|rfl <;> decide
    · rw [yj, hb, mul_zero, mul_zero]
    · rw [zk]
      rcases hi with rfl|rfl <;> ring
  refine ⟨i,j,hi,hj,xi,yj,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  rw [xi, yj] at he
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> linarith only [he]

private theorem symm_entry {A : Mat} (ha : Aᵀ = A) (i j : Fin 3) :
    A i j = A j i := congrArg (fun B : Mat => B j i) ha

theorem symm_det {A : Mat} (ha : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 ^ 2 -
      A 1 1 * A 0 2 ^ 2 - A 2 2 * A 0 1 ^ 2 +
      2 * (A 0 1 * A 0 2 * A 1 2) := by
  rw [det_fin_three, symm_entry ha 1 0, symm_entry ha 2 0, symm_entry ha 2 1]
  ring

/-- Opposite nonzero products would make the determinant difference
four times a product of three nonzero integers of magnitude below p. -/
theorem product_eq {p : ℕ} {A B : Mat} (hp : p.Prime) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (hd : ∀ i, A i i = B i i) (hs : ∀ i j, A i j = B i j ∨ A i j = -B i j)
    (hsmall : ∀ i j, |B i j| < (p : ℤ))
    (da : 4*(p : ℤ) ∣ A.det) (db : 4*(p : ℤ) ∣ B.det) :
    A 0 1 * A 0 2 * A 1 2 = B 0 1 * B 0 2 * B 1 2 := by
  have sq (i j : Fin 3) : A i j ^ 2 = B i j ^ 2 := by
    rcases hs i j with h | h
    · rw [h]
    · rw [h]; ring
  have e : (A 0 1 * A 0 2 * A 1 2)^2 = (B 0 1 * B 0 2 * B 1 2)^2 := by
    simp only [mul_pow, sq]
  have e' : (A 0 1 * A 0 2 * A 1 2 - B 0 1 * B 0 2 * B 1 2) *
      (A 0 1 * A 0 2 * A 1 2 + B 0 1 * B 0 2 * B 1 2) = 0 := by
    linarith only [e]
  rcases mul_eq_zero.mp e' with eq | eq
  · exact sub_eq_zero.mp eq
  have diff : B.det - A.det = 4 * (B 0 1 * B 0 2 * B 1 2) := by
    rw [symm_det ha, symm_det hb, hd 0, hd 1, hd 2, sq, sq, sq]
    linarith only [eq]
  have h := dvd_sub db da
  rw [diff] at h
  have hv := (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp h
  have prime := Nat.prime_iff_prime_int.mp hp
  have zero (i j : Fin 3) (hh : (p : ℤ) ∣ B i j) : B i j = 0 := by
    have hh' := abs_lt.mp (hsmall i j)
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega)
  have hz : B 0 1 * B 0 2 * B 1 2 = 0 := by
    rcases prime.dvd_or_dvd hv with huv | hw
    · rcases prime.dvd_or_dvd huv with hu | hval
      · rw [zero 0 1 hu, zero_mul, zero_mul]
      · rw [zero 0 2 hval, mul_zero, zero_mul]
    · rw [zero 1 2 hw, mul_zero]
  rw [hz] at eq ⊢
  exact (add_zero _).symm.trans eq

set_option maxHeartbeats 500000 in
theorem conjugate {A B : Mat} (ha : Aᵀ = A) (hb : Bᵀ = B)
    (hd : ∀ i, A i i = B i i) {i j : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1)
    (h₁ : A 0 1 = i * B 0 1) (h₂ : A 0 2 = j * B 0 2)
    (h₃ : A 1 2 = i * j * B 1 2) :
    ∃ D : Mat, A = Dᵀ * B * D := by
  refine ⟨!![1,0,0;0,i,0;0,0,j], ?_⟩
  have hii : i*i = 1 := by rcases hi with rfl|rfl <;> decide
  have hjj : j*j = 1 := by rcases hj with rfl|rfl <;> decide
  have e₁ := congrArg (fun n : ℤ => n * B 1 1) hii
  have e₂ := congrArg (fun n : ℤ => n * B 2 2) hjj
  ext a b
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>
    rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.cons_val, Matrix.of_apply, mul_zero, zero_mul, one_mul, mul_one,
      zero_add, add_zero, symm_entry ha 1 0, symm_entry ha 2 0, symm_entry ha 2 1,
      symm_entry hb 1 0, symm_entry hb 2 0, symm_entry hb 2 1, hd, h₁, h₂, h₃] <;>
    first | ring1 | linarith only [e₁, e₂]

end RigiditySign

/-- Align three short pairings with the given diagonal by changing the
signs of the last two basis vectors. -/
theorem rigidity_sign {p : ℕ} {A B : Mat} (hp : p.Prime) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (hd : ∀ i, A i i = B i i) (hs : ∀ i j, A i j = B i j ∨ A i j = -B i j)
    (hsmall : ∀ i j, |B i j| < (p : ℤ))
    (da : 4*(p : ℤ) ∣ A.det) (db : 4*(p : ℤ) ∣ B.det) :
    ∃ D : Mat, A = Dᵀ * B * D := by
  have e := RigiditySign.product_eq hp ha hb hd hs hsmall da db
  obtain ⟨i,j,hi,hj,h₁,h₂,h₃⟩ :=
    RigiditySign.match_three (hs 0 1) (hs 0 2) (hs 1 2) e
  exact RigiditySign.conjugate ha hb hd hi hj h₁ h₂ h₃

end GrossCrossings.Directional
