import GrossCrossings.Directional.LensMVRecover58

/-! # Integral edge coefficients of related representatives

When k = Q the source has no term of degree Q-1 and its X-multiple
has no constant term. Both coefficients are visible in the window.
-/

namespace GrossCrossings.Directional.LensMV58

open Polynomial LensMV57 LensPoly56

theorem edge {p Q k : ℕ} {U V : Pair} (hQ : 0 < Q) (h : Related p Q k U V) :
    Edge Q k U V := by
  intro hk
  subst k
  obtain ⟨H,hH,h₁,h₂⟩ := h
  constructor
  · have he := h₁ (Q-1) (by omega) (by omega) le_rfl
    rw [coeff_sub,coeff_C_mul,hH (Q-1) (by omega),mul_zero] at he
    exact sub_eq_zero.mp he
  · have he := h₂ 0 hQ (by omega) (Nat.zero_le _)
    rw [coeff_sub,coeff_neg,coeff_C_mul] at he
    apply sub_eq_zero.mp
    rw [he]
    simp

#print axioms edge

end GrossCrossings.Directional.LensMV58
