import GrossCrossings.Directional.LensDual46
import Mathlib.Algebra.Polynomial.Coeff

/-! # Polynomial tests for the mixed presentation

The coefficient at X^j pairs with coordinate d-j. This dehomogenization
makes the Pascal substitution ordinary translation in one variable.
-/

noncomputable section
namespace GrossCrossings.Directional.LensDirect46

open Polynomial LensDual46 Finset

variable {d : ℕ}

def D (p : ℕ) : ℤ[X] := X - X^p

def pairing (f : Vec d) : ℤ[X] →ₗ[ℤ] ℤ :=
  ∑ i : Fin (d+1), f i • Polynomial.lcoeff ℤ (d-i.val)

def levels (p : ℕ) (f : Vec d) : Prop :=
  ∀ k j : ℕ, (p^2-1)*k+j ≤ d →
    (p:ℤ)^(k+1) ∣ pairing f (D p ^ ((p-1)*k) * X^j)

theorem pairing_apply (f : Vec d) (P : ℤ[X]) :
    pairing f P = ∑ i : Fin (d+1), f i * P.coeff (d-i.val) := by
  rw [pairing, LinearMap.sum_apply]
  rfl

theorem pairing_X (f : Vec d) {j : ℕ} (hj : j ≤ d) :
    pairing f (X^j) = f ⟨d-j,by omega⟩ := by
  rw [pairing_apply, sum_eq_single (⟨d-j,by omega⟩ : Fin (d+1))]
  · simp [coeff_X_pow, show d-(d-j)=j by omega]
  · intro i _ hi
    have hn : d-i.val ≠ j := by
      intro he
      exact hi (Fin.ext (by simp only; omega))
    simp [coeff_X_pow, hn]
  · simp

#print axioms pairing_X

end GrossCrossings.Directional.LensDirect46
