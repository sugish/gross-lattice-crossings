import Mathlib.Data.Nat.Basic

/-! # A uniform size cutoff for the digit test

For all p ≥ 3, one can take the first admissible exponent to be 7
as a sufficient bound. No primality hypothesis is required here.
-/

namespace GrossCrossings.Directional.LensBounds46

variable {p A : ℕ}

private theorem witness (hp : 3 ≤ p) (hA : 7 ≤ A) :
    ∃ L : ℕ, 1 + (p^2-1)*A < p^(L+1) ∧ 2*L+1 ≤ A := by
  induction A using Nat.strong_induction_on with
  | h A ih =>
    by_cases hA' : A ≤ 8
    · refine ⟨3, ?_, by omega⟩
      have h9 : 9 ≤ p^2 := Nat.pow_le_pow_left hp 2
      have hle := Nat.mul_le_mul_left (p^2-1) hA'
      have hmul := Nat.mul_le_mul_right (p^2) h9
      rw [show 3+1 = (2+2 : ℕ) by rfl, Nat.pow_add]
      omega
    · obtain ⟨L,hL,h2⟩ := ih (A-2) (by omega) (by omega)
      refine ⟨L+1,?_,by omega⟩
      rw [Nat.pow_succ p (L+1), Nat.mul_comm (p^(L+1)) p]
      have h3 := Nat.mul_le_mul_right (p^(L+1)) hp
      have h2' := Nat.mul_le_mul_left (p^2-1) (show 2 ≤ A-2 by omega)
      have hmul : (p^2-1)*A = (p^2-1)*(A-2)+(p^2-1)*2 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega

theorem bounds (hp : 3 ≤ p) (hA : 7 ≤ A) :
    ∃ L : ℕ, 1 + (p^2-1)*A < p^(L+1) ∧ 2*L+1 ≤ A ∧ (p^2-1)*A ≤ p^A-2 := by
  obtain ⟨L,hL,h2⟩ := witness hp hA
  have hsize := Nat.pow_le_pow_right (show 0 < p by omega) (show L+1 ≤ A by omega)
  exact ⟨L,hL,h2,by omega⟩

#print axioms bounds

end GrossCrossings.Directional.LensBounds46
