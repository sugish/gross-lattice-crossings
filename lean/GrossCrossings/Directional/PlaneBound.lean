import GrossCrossings.Directional.MarkedPlane
import GrossCrossings.Directional.ExtendedSign

/-! A lower bound for a common marked plane in two inequivalent adjugates.
The basis extensions are inputs. We work with arbitrary positive odd p. -/

open Matrix
namespace GrossCrossings.Directional

/-- At k = 4 the odd determinant quotient rules out even glue. -/
theorem glue_odd {p a b c x y : ℤ} (hp : ¬ 2 ∣ p)
    (h : (polar 4 a b c x y).det = 2*p) : ¬ (2 ∣ x ∧ 2 ∣ y) := by
  rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
  apply hp
  unfold polar at h
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.cons_val, Matrix.of_apply] at h
  exact ⟨8*a*c - 2*a*v^2 - 2*b^2 + 2*b*u*v - 2*c*u^2, by linarith only [h]⟩

theorem marked_area_eq {M N : Mat} (h : markedGram M = markedGram N) :
    area M = area N := by
  unfold markedGram at h
  rw [Prod.mk.injEq, Prod.mk.injEq] at h
  unfold area
  rw [h.1, h.2.1, h.2.2]

/-- In bases extending the marked plane, a positive plane determinant
below 24p forces a unimodular isometry of the two full Gram matrices. -/
theorem plane_bound {p k l a b c x y A B C z w : ℤ}
    (hp : 0 < p) (hodd : ¬ 2 ∣ p)
    (hM : (polar k a b c x y).det = 2*p)
    (hN : (polar l A B C z w).det = 2*p)
    (h : markedGram (polar k a b c x y) = markedGram (polar l A B C z w))
    (hpos : 0 < area (polar k a b c x y))
    (hne : ¬ ∃ Q : Mat, Q.det = 1 ∧
       (polar l A B C z w).adjugate = Qᵀ * (polar k a b c x y).adjugate * Q) :
    24*p ≤ area (polar k a b c x y) := by
  have he := marked_area_eq h
  rw [area_polar, area_polar, hM, hN] at he
  have hkl : k = l := by
    have he' := mul_right_cancel₀ (show 2*p ≠ 0 by omega) he
    omega
  subst l
  rw [area_polar, hM] at hpos ⊢
  by_contra hbad
  have hk : 1 ≤ k ∧ k ≤ 5 := by
    constructor
    · by_contra! hs
      have h0 : k ≤ 0 := by omega
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hp.le]
    · by_contra! hs
      have h6 : 6 ≤ k := by omega
      nlinarith [mul_le_mul_of_nonneg_right h6 hp.le]
  apply hne
  apply gram_of_sign hk.1 _ h
  intro r t hx hy hxy
  by_cases hs : k ≤ 3
  · exact plane_sign ⟨hk.1, hs⟩ hx hy hxy
  · have parity : k = 4 → ¬(2 ∣ x ∧ 2 ∣ y) := by
      rintro rfl
      exact glue_odd hodd hM
    exact extended_sign ⟨by omega, hk.2⟩ parity hx hy hxy

end GrossCrossings.Directional
