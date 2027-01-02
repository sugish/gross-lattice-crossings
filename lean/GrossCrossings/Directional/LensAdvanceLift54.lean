import GrossCrossings.Directional.LensAdvance54
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The integral mixed equation advances by Pascal's rule

The signed difference subtracts the adjacent equation. Its opposite
sign turns the two unsigned binomial coefficients into a Pascal sum.
-/

namespace GrossCrossings.Directional.LensAdvance54

open LensRelative52 LensContradiction47

theorem step_lift {p Q k : ℕ} {f g : ℕ → ℤ} (hQ : 0 < Q) (hk : Q ≤ k)
    (h : ∀ i < width Q k, Lift p (Q-1) k f g i) :
    ∀ i < width Q (k+1), Lift p (Q-1) (k+1) (step f) (step g) i := by
  intro i hi
  unfold width at hi
  have h₀ := h i (by unfold width; omega)
  have h₁ := h (i+1) (by unfold width; omega)
  have hc : (k+1).choose (Q-1-i) =
      k.choose (Q-1-(i+1)) + k.choose (Q-1-i) := by
    rw [← Nat.sub_add_cancel hQ] at hi hk
    rw [show Q-1-i = Q-1-(i+1)+1 by omega]
    exact Nat.choose_succ_succ' _ _
  unfold Lift at h₀ h₁ ⊢
  unfold step
  rw [hc, Nat.cast_add]
  rw [pow_succ] at h₁
  linear_combination h₀ - h₁

#print axioms step_lift

end GrossCrossings.Directional.LensAdvance54
