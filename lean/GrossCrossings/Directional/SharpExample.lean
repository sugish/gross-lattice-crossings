import GrossCrossings.Directional.PlaneBound
import Mathlib.Data.Nat.Prime.Basic

/-!
The threshold is sharp already for explicit even ternary matrices.
When p = 24a - 1 is prime these give the usual Clifford inputs.
Existence of such primes, the Clifford correspondence and the translation
to maximal orders are outside this file.
-/
open Matrix
namespace GrossCrossings.Directional

def left (a : ℤ) : Mat := polar 6 a 0 1 1 0
def right (a : ℤ) : Mat := polar 6 (a+1) 0 1 5 0

/-- The right adjugate cannot represent the last diagonal entry 4a
of the left one. The condition on divisibility deals with z = 0. -/
theorem missed_norm {a : ℤ} (ha : 1 ≤ a) (h6 : ¬ ∃ u : ℤ, a = 6*u^2) (x y z : ℤ) :
    24*x^2 + (24*a-1)*y^2 - 20*x*z + (4*a+4)*z^2 ≠ 4*a := by
  intro h
  have identity : (12*x-5*z)^2 + (24*a-1)*(z^2+6*y^2) = 24*a := by
    linarith only [h]
  have bound : z^2 + 6*y^2 ≤ 1 := by
    by_contra! hl
    have ht : 2 ≤ z^2 + 6*y^2 := by omega
    have hp : 0 ≤ 24*a-1 := by omega
    nlinarith only [ha, identity, sq_nonneg (12*x-5*z), mul_le_mul_of_nonneg_left ht hp]
  have hy : y^2 = 0 := by
    have := sq_nonneg z
    have := sq_nonneg y
    omega
  rw [hy] at h bound
  by_cases hz : z^2 = 0
  · have hz' : z = 0 := by nlinarith
    apply h6
    refine ⟨x, ?_⟩
    rw [hz'] at h
    linarith only [h]
  have hz' : z^2 = 1 := by have := sq_nonneg z; omega
  rw [hz'] at h
  by_cases hx : x = 0
  · rw [hx] at h
    linarith only [h]
  have hpos : 0 < x^2 := sq_pos_of_ne_zero hx
  have h1 : 1 ≤ x^2 := by omega
  nlinarith only [h1, h, hz', sq_nonneg (x-z)]

theorem different {a : ℤ} (ha : 1 ≤ a) (h6 : ¬ ∃ u : ℤ, a = 6*u^2) :
    ¬ ∃ Q : Mat, (left a).adjugate = Qᵀ * (right a).adjugate * Q := by
  rintro ⟨Q, he⟩
  have entry := congrArg (fun T : Mat => T 2 2) he
  simp only [left, right, polar, Matrix.adjugate_fin_three, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, Matrix.cons_val, Matrix.of_apply] at entry
  apply missed_norm ha h6 (Q 0 2) (Q 1 2) (Q 2 2)
  linarith only [entry]

/-- Both polar matrices have determinant 2p. The same coordinate
plane in their adjugates has Gram determinant 24p, despite inequivalence. -/
theorem sharp {a : ℤ} (ha : 1 ≤ a) (h6 : ¬ ∃ u : ℤ, a = 6*u^2) :
    (left a).det = 2*(24*a-1) ∧ (right a).det = 2*(24*a-1) ∧
    markedGram (right a) = markedGram (left a) ∧
    area (right a) = 24*(24*a-1) ∧
    ¬ ∃ Q : Mat, Q.det = 1 ∧ (left a).adjugate = Qᵀ * (right a).adjugate * Q := by
  have detL : (left a).det = 2*(24*a-1) := by
    simp only [left, polar, Matrix.det_fin_three, Matrix.cons_val, Matrix.of_apply]
    ring
  have detR : (right a).det = 2*(24*a-1) := by
    simp only [right, polar, Matrix.det_fin_three, Matrix.cons_val, Matrix.of_apply]
    ring
  refine ⟨detL, detR, ?_, ?_, ?_⟩
  · rw [left, right, entries, entries]
    congr 1
    ring
  · unfold right at detR ⊢
    rw [area_polar, detR]
    ring
  · rintro ⟨Q,_,he⟩
    exact different ha h6 ⟨Q,he⟩

/-- The only obstruction would force the factorization (12|u|-1)(12|u|+1). -/
theorem sharp_prime {p : ℕ} (hp : p.Prime) (hr : p % 24 = 23) :
    ∃ a : ℤ, 1 ≤ a ∧ (p : ℤ) = 24*a-1 ∧
      (left a).det = 2*(p : ℤ) ∧ (right a).det = 2*(p : ℤ) ∧
      markedGram (right a) = markedGram (left a) ∧
      area (right a) = 24*(p : ℤ) ∧
      ¬ ∃ Q : Mat, Q.det = 1 ∧ (left a).adjugate = Qᵀ * (right a).adjugate * Q := by
  let a : ℤ := ((p : ℤ)+1)/24
  have ha : 1 ≤ a := by unfold a; omega
  have he : (p : ℤ) = 24*a-1 := by unfold a; omega
  have h6 : ¬ ∃ u : ℤ, a = 6*u^2 := by
    rintro ⟨u, hu⟩
    have hu0 : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu; omega
    have hpos : 1 ≤ u.natAbs := by omega
    have factor : p = (12*u.natAbs - 1)*(12*u.natAbs + 1) := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_mul, Int.ofNat_sub (by omega)]
      push_cast
      rw [he, hu]
      nlinarith [sq_abs u]
    have hd : 12*u.natAbs - 1 ∣ p := ⟨12*u.natAbs + 1, factor⟩
    have hlt : 12*u.natAbs - 1 < p := by
      rw [factor]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
        (show 1 < 12*u.natAbs+1 by omega) (show 0 < 12*u.natAbs-1 by omega)
    rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega
  refine ⟨a, ha, he, ?_⟩
  rw [he]
  exact sharp ha h6

end GrossCrossings.Directional
