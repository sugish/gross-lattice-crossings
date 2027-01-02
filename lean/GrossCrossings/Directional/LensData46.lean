import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Arithmetic data of the coefficient test at a prime power minus one. -/
namespace GrossCrossings.Directional.LensData46

open Finset

def chi (p i : ℕ) : ℕ := i / (p-1) - i / (p-1) / p

def t (p i : ℕ) : ℕ := (i / (p-1) - 1) - (i / (p-1) - 1) / p

def R (p i j : ℕ) : ℕ := i + 1 - (p-1) * t p i + (p-1)*j

def B (Q r : ℕ) : ℕ := (2*Q-r-1).choose (Q-r)

def C (p A i : ℕ) : ℤ :=
  ∑ j ∈ range (t p i + 1), (-1 : ℤ)^j * ((t p i).choose j : ℤ) * (B (p^A) (R p i j) : ℤ)

def V (p i : ℕ) : ℕ := ∑ j ∈ range (t p i + 1), padicValNat p (R p i j)

def E (p i : ℕ) : ℕ := V p i - padicValNat p (t p i).factorial

def e (p k : ℕ) : ℕ := k - padicValNat p ((p-1)*k).factorial

def head (p A d : ℕ) : Prop :=
  ∃ i : ℕ, i + i/p ≤ d ∧ ¬ (p : ℤ)^(i / (p*(p-1)) + 1) ∣ C p A i

def full (p A d : ℕ) : Prop :=
  ∃ i : ℕ, i ≤ d ∧ ¬ (p : ℤ)^(min (i / (p*(p-1))) ((d-i)/(p-1)) + 1) ∣ C p A i

end GrossCrossings.Directional.LensData46
