import GrossCrossings.Directional.LensPolyBase56
import Mathlib.Tactic.Ring

/-! # The mixed polynomial equation and its integral rows

For k at least Q, every surviving exponent n is positive. At n=Q-1-i
the factor X moves the first list to i+1, reversing its sign. There
is no constant coefficient to check separately in this range.
-/

namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset LensRelative52 LensContradiction47

variable {Q k : ℕ} {F G : Polynomial ℤ} {f g : ℕ → ℤ}

private theorem mixed_at (hf : Rel Q F f) (hg : Rel Q G g) (p i : ℕ) (hi : i+1 < Q) :
    (C (p:ℤ) * (X*F+G)).coeff (Q-1-i) = ((X+1)^k : Polynomial ℤ).coeff (Q-1-i) ↔
      Lift p (Q-1) k f g i := by
  have hx : (X*F).coeff (Q-1-i) = F.coeff (Q-1-(i+1)) := by
    rw [show Q-1-i = Q-1-(i+1)+1 by omega, coeff_X_mul]
  have hsign : (-1:ℤ)^i * (-1:ℤ)^i = 1 := by
    rw [← mul_pow]
    simp
  have hflip (u v : ℤ) : (-1:ℤ)^i * u = v ↔ u = (-1:ℤ)^i * v := by
    constructor
    · intro he
      rw [← he, ← mul_assoc, hsign, one_mul]
    · intro he
      rw [he, ← mul_assoc, hsign, one_mul]
  rw [coeff_C_mul, coeff_add, hx, hf (i+1) hi, hg i (by omega), coeff_X_add_one_pow,
    pow_succ (-1:ℤ) i, Lift, ← hflip]
  exact iff_of_eq (congrArg (fun u : ℤ => u = (k.choose (Q-1-i) : ℤ)) (by ring))

/-- Polynomial and row formulations agree on exactly the surviving terms. -/
theorem mixed (hf : Rel Q F f) (hg : Rel Q G g) (p : ℕ) (hk : Q ≤ k) :
    Agrees Q k (C (p:ℤ) * (X*F+G)) ((X+1)^k) ↔
      ∀ i < width Q k, Lift p (Q-1) k f g i := by
  constructor
  · intro h i hi
    unfold width at hi
    exact (mixed_at hf hg p i (by omega)).mp (h _ (by omega) (by omega) (by omega))
  · intro h n hn hsurv _
    have hi : Q-1-n < width Q k := by unfold width; omega
    have he := (mixed_at hf hg p (Q-1-n) (by omega)).mpr (h _ hi)
    rw [show Q-1-(Q-1-n) = n by omega] at he
    exact he

#print axioms mixed

end GrossCrossings.Directional.LensPoly56
