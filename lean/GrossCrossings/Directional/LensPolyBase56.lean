import GrossCrossings.Directional.LensAdvanceSelected54
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Polynomial coordinates for the signed coefficient equations

At homogeneous degree d the coefficient of X^n represents x^n y^(d-n).
Agreement only tests monomials surviving the two truncations x^Q = y^Q = 0.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPoly56

open Polynomial Finset

def pack (Q : ℕ) (f : ℕ → ℤ) : Polynomial ℤ :=
  ∑ i ∈ range Q, monomial (Q-1-i) ((-1:ℤ)^i * f i)

def unpack (Q : ℕ) (F : Polynomial ℤ) (i : ℕ) : ℤ :=
  (-1:ℤ)^i * F.coeff (Q-1-i)

def power (p Q k a : ℕ) (F : Polynomial ℤ) : Polynomial (ZMod p) :=
  ∑ n ∈ range Q, ∑ j ∈ range (a+1), monomial (n+(p-1)*j)
    ((F.coeff n : ZMod p) * (n.choose j : ZMod p) * ((k-1-n).choose (a-j) : ZMod p))

def times (p a : ℕ) (F : Polynomial ℤ) : Polynomial (ZMod p) :=
  (X+1)^((p-1)*a) * F.map (Int.castRingHom (ZMod p))

def Agrees {R : Type} [Semiring R] (Q d : ℕ) (F G : Polynomial R) : Prop :=
  ∀ n, n < Q → d < n+Q → n ≤ d → F.coeff n = G.coeff n

def Rel (Q : ℕ) (F : Polynomial ℤ) (f : ℕ → ℤ) : Prop :=
  ∀ i < Q, F.coeff (Q-1-i) = (-1:ℤ)^i * f i

end GrossCrossings.Directional.LensPoly56
