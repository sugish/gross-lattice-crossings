import GrossCrossings.Directional.LensSphere31
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs

/-! # Families intertwining two sums of scalar characters -/

namespace GrossCrossings.Directional.LensRep33
open LensSphere31 Polynomial

noncomputable section
variable {I J : Type}

def act (a : I → ℕ) (z : ℂ) (v : I → ℂ) : I → ℂ := fun i => z ^ a i * v i

def mark [Fintype I] (a : I → ℕ) : ℤ[X] := ∑ i, X ^ a i

def Rel (p : ℕ) [NeZero p] (a : I → ℕ) (b : J → ℕ) : Prop :=
  ∃ U : S p → ((I → ℂ) ≃ₗ[ℂ] (J → ℂ)),
    Continuous (fun t : S p × (I → ℂ) => U t.1 t.2) ∧
      ∀ (w : C p) x v, U (w • x) (act a (w.val : ℂ) v) = act b (w.val : ℂ) (U x v)

def Realizes (p : ℕ) [NeZero p] (P : ℤ[X]) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (a : I → ℕ) (b : J → ℕ),
    Rel p a b ∧ mark b - mark a = P

end
end GrossCrossings.Directional.LensRep33
