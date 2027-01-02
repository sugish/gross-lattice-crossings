import GrossCrossings.Directional.LensPolyBase56

/-! # No integral row solution below the truncation

The index Q-1 occurs in the mixed equations when k<Q. Its binomial
coefficient is one. This argument concerns existence only and does
not identify the individual polynomial rows in that range.
-/

namespace GrossCrossings.Directional.LensPoly56

open LensRelative52 LensContradiction47 LensStop53

theorem system_below {p Q k : ℕ} (hp : p.Prime) (hk : k < Q) : ¬ System p Q k := by
  rintro ⟨f,g,_,_,h⟩
  have he := h (Q-1) (by unfold width; omega)
  rw [Lift, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at he
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := congrArg (fun u : ℤ => (u : ZMod p)) he
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one] at hz
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hz.symm

#print axioms system_below

end GrossCrossings.Directional.LensPoly56
