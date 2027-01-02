import GrossCrossings.Directional.LensMVBase57

/-! # Forgetting a change of representatives

When Q ≤ k every surviving output exponent is positive. At exponent
n+1, the first component contributes its change at n and the second
its change at n+1. Both indices survive at degree k-1, so the two
corrections cancel coefficient by coefficient.
-/

namespace GrossCrossings.Directional.LensMV57

open Polynomial LensPoly56

variable {p Q k : ℕ} {U V : Pair}

/-- The mixed polynomial is unchanged in the surviving coefficient window. -/
theorem forget (h : Related p Q k U V) (hk : Q ≤ k) :
    Agrees Q k (C (p:ℤ)*(X*U.1+U.2)) (C (p:ℤ)*(X*V.1+V.2)) := by
  obtain ⟨H,_,h₁,h₂⟩ := h
  intro n hn hs hd
  cases n with
  | zero => omega
  | succ n =>
    have ha := h₁ n (by omega) (by omega) (by omega)
    have hb := h₂ (n+1) hn (by omega) (by omega)
    rw [coeff_sub, coeff_C_mul] at ha
    rw [coeff_sub, coeff_neg, coeff_C_mul, coeff_X_mul] at hb
    rw [coeff_C_mul, coeff_C_mul, coeff_add, coeff_add, coeff_X_mul, coeff_X_mul]
    apply congrArg (fun z : ℤ => (p : ℤ) * z)
    omega

/-- Either representative satisfies the mixed equation precisely when the other does. -/
theorem mixed_iff (h : Related p Q k U V) (hk : Q ≤ k) :
    Agrees Q k (C (p:ℤ)*(X*U.1+U.2)) ((X+1)^k) ↔
      Agrees Q k (C (p:ℤ)*(X*V.1+V.2)) ((X+1)^k) :=
  ⟨fun hu n hn hs hd => (forget h hk n hn hs hd).symm.trans (hu n hn hs hd),
   fun hv n hn hs hd => (forget h hk n hn hs hd).trans (hv n hn hs hd)⟩

#print axioms forget
#print axioms mixed_iff

end GrossCrossings.Directional.LensMV57
