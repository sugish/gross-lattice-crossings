import GrossCrossings.Directional.PlaneSign
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A common marked primitive plane in adjugate coordinates.
In both lattices the two vectors must already extend to a basis.
Their common Gram matrix is the leading block of the adjugate.
The lower right polar entry is 2k on each side. No positivity is needed.
-/
open Matrix
namespace GrossCrossings.Directional

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def polar (k a b c x y : ℤ) : Mat :=
  !![2*a, b, x; b, 2*c, y; x, y, 2*k]

def markedGram (M : Mat) : ℤ × ℤ × ℤ :=
  (M.adjugate 1 1, M.adjugate 0 0, M.adjugate 0 1)

theorem entries (k a b c x y : ℤ) :
    markedGram (polar k a b c x y) =
      (2*a*(2*k)-x*x, 2*c*(2*k)-y*y, -(b*(2*k))+x*y) := by
  unfold markedGram
  rw [Matrix.adjugate_fin_three]
  rfl

/-- Determinant of the marked plane in the adjugate. -/
def area (M : Mat) : ℤ :=
  M.adjugate 0 0 * M.adjugate 1 1 - M.adjugate 0 1 ^ 2

theorem area_polar (k a b c x y : ℤ) :
    area (polar k a b c x y) = 2*k*(polar k a b c x y).det := by
  unfold area polar
  rw [Matrix.adjugate_fin_three, Matrix.det_fin_three]
  simp only [Matrix.cons_val, Matrix.of_apply]
  ring

/-- A common sign on the two residues is enough to build the basis change. -/
def SignRule (k x y : ℤ) : Prop :=
  ∀ {z w : ℤ}, 4*k ∣ x^2-z^2 → 4*k ∣ y^2-w^2 → 2*k ∣ x*y-z*w →
    (2*k ∣ z-x ∧ 2*k ∣ w-y) ∨ (2*k ∣ z+x ∧ 2*k ∣ w+y)

theorem polar_of_sign {k a b c x y A B C z w : ℤ}
    (hk : 1 ≤ k) (sign : SignRule k x y)
    (h : markedGram (polar k a b c x y) = markedGram (polar k A B C z w)) :
    ∃ P : Mat, P.det = 1 ∧
      polar k A B C z w = Pᵀ * polar k a b c x y * P := by
  rw [entries, entries, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hx : 4*k ∣ x^2-z^2 := ⟨a-A, by linarith only [h₁]⟩
  have hy : 4*k ∣ y^2-w^2 := ⟨c-C, by linarith only [h₂]⟩
  have hxy : 2*k ∣ x*y-z*w := ⟨b-B, by linarith only [h₃]⟩
  have lift : ∃ s u v : ℤ, (s = 1 ∨ s = -1) ∧
      z = s*x+2*k*u ∧ w = s*y+2*k*v := by
    rcases sign hx hy hxy with ⟨⟨u,hu⟩,⟨v,hv⟩⟩ | ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    · exact ⟨1,u,v,Or.inl rfl,by linarith only [hu],by linarith only [hv]⟩
    · exact ⟨-1,u,v,Or.inr rfl,by linarith only [hu],by linarith only [hv]⟩
  obtain ⟨s,u,v,hs,rfl,rfl⟩ := lift
  have hk' : 2*k ≠ 0 := by omega
  have ha : 2*A = 2*a + 2*s*x*u + 2*k*u^2 := by
    apply mul_left_cancel₀ hk'
    rcases hs with rfl | rfl <;> linarith only [h₁]
  have hc : 2*C = 2*c + 2*s*y*v + 2*k*v^2 := by
    apply mul_left_cancel₀ hk'
    rcases hs with rfl | rfl <;> linarith only [h₂]
  have hb : B = b + s*x*v + s*y*u + 2*k*u*v := by
    apply mul_left_cancel₀ hk'
    rcases hs with rfl | rfl <;> linarith only [h₃]
  refine ⟨!![s,0,0;0,s,0;u,v,1], ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp only [Matrix.cons_val, Matrix.of_apply]
    rcases hs with rfl | rfl <;> ring
  · unfold polar
    rw [ha,hb,hc]
    have index (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    ext i j
    rcases index i with rfl | rfl | rfl <;>
      rcases index j with rfl | rfl | rfl <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val, Matrix.of_apply] <;>
      rcases hs with rfl | rfl <;> ring

/-- The Gross Gram matrices themselves are integrally equivalent. -/
theorem gram_of_sign {k a b c x y A B C z w : ℤ}
    (hk : 1 ≤ k) (sign : SignRule k x y)
    (h : markedGram (polar k a b c x y) = markedGram (polar k A B C z w)) :
    ∃ Q : Mat, Q.det = 1 ∧
      (polar k A B C z w).adjugate = Qᵀ * (polar k a b c x y).adjugate * Q := by
  obtain ⟨P,hp,he⟩ := polar_of_sign hk sign h
  refine ⟨P.adjugateᵀ, ?_, ?_⟩
  · rw [Matrix.det_transpose, Matrix.det_adjugate, hp, one_pow]
  · rw [he, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      ← Matrix.adjugate_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Indices at most three need no hypothesis on the ambient determinant. -/
theorem gram_congruent {k a b c x y A B C z w : ℤ}
    (hk : 1 ≤ k ∧ k ≤ 3)
    (h : markedGram (polar k a b c x y) = markedGram (polar k A B C z w)) :
    ∃ Q : Mat, Q.det = 1 ∧
      (polar k A B C z w).adjugate = Qᵀ * (polar k a b c x y).adjugate * Q :=
  gram_of_sign hk.1 (fun {_ _} => plane_sign hk) h

end GrossCrossings.Directional
