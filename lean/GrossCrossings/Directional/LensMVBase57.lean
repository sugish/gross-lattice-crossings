import GrossCrossings.Directional.LensPolySub56

/-! # Change of representatives in the two Thom summands

On setting y = 1 in homogeneous coordinates the incoming map sends
H to (p H, -p X H). The coefficient window records the two truncations.
-/

namespace GrossCrossings.Directional.LensMV57

open Polynomial LensPoly56

abbrev Pair := Polynomial ℤ × Polynomial ℤ

def Source (k : ℕ) (H : Polynomial ℤ) : Prop :=
  ∀ n, k ≤ n+1 → H.coeff n = 0

def Related (p Q k : ℕ) (U V : Pair) : Prop :=
  ∃ H : Polynomial ℤ, Source k H ∧
    Agrees Q (k-1) (U.1-V.1) (C (p:ℤ) * H) ∧
    Agrees Q (k-1) (U.2-V.2) (-(C (p:ℤ) * (X*H)))

def Same (p Q k : ℕ) (F G : Polynomial ℤ) : Prop :=
  ∀ n, n < Q → k-1 < n+Q → n ≤ k-1 → (F.coeff n : ZMod p) = (G.coeff n : ZMod p)

/-- Reducing the same integral representative modulo p in each summand
is independent of the incoming Mayer–Vietoris ambiguity. -/
theorem reduced {p Q k : ℕ} {U V : Pair} (h : Related p Q k U V) :
    Same p Q k U.1 V.1 ∧ Same p Q k U.2 V.2 := by
  obtain ⟨H,_,h₁,h₂⟩ := h
  constructor
  · intro n hn hd hk
    have he := h₁ n hn hd hk
    rw [coeff_sub, coeff_C_mul] at he
    apply sub_eq_zero.mp
    rw [← Int.cast_sub, he]
    simp
  · intro n hn hd hk
    have he := h₂ n hn hd hk
    rw [coeff_sub, coeff_neg, coeff_C_mul] at he
    apply sub_eq_zero.mp
    rw [← Int.cast_sub, he]
    simp

#print axioms reduced

end GrossCrossings.Directional.LensMV57
