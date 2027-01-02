import GrossCrossings.Directional.LensOpt46

/-! # Valuation of the final window of a factorial -/

namespace GrossCrossings.Directional.LensGamma60

theorem factorial_window {p Z t : ℕ} (hp : p.Prime) (ht : t ≤ Z) :
    padicValNat p Z.factorial = padicValNat p (Z-t).factorial +
      ∑ b ∈ Finset.range t, padicValNat p (Z-b) := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have hfac : (Z-t).factorial = (Z-t) * (Z-(t+1)).factorial := by
      have he : Z-t = (Z-(t+1))+1 := by omega
      rw [he, Nat.factorial_succ]
    rw [ih (by omega), hfac, padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
      Finset.sum_range_succ]
    omega

#print axioms factorial_window

end GrossCrossings.Directional.LensGamma60
