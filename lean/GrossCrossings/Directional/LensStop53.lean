import GrossCrossings.Directional.LensRelative52

/-! # Data for the upper side of the reduced-power obstruction -/
namespace GrossCrossings.Directional.LensStop53

open Finset LensRelative52

/-- The unsigned coefficient left after removing both base powers. -/
def row (P s i : ℕ) : ℕ := if i < P then s.choose (P-1-i) else 0

def signed (C P s i : ℕ) : ℤ := (-1:ℤ)^i * (C:ℤ) * (row P s i:ℤ)

/-- The two sums are the coefficients of a reduced power and its required
multiple after removing the alternating sign. The left uses even p-1. -/
def left (p Q P s a i : ℕ) : ZMod p :=
  ∑ j ∈ range (a+1), (row P s (i+(p-1)*j) : ZMod p) *
    ((Q-1-(i+(p-1)*j)).choose j : ZMod p) *
    ((Q-P+s+1+i+(p-1)*j-P).choose (a-j) : ZMod p)

def right (p P s a i : ℕ) : ZMod p :=
  ∑ j ∈ range ((p-1)*a+1), (row P s (i+j) : ZMod p) *
    (((p-1)*a).choose j : ZMod p)

/-- A stronger sufficient system, before taking the first and sparse rows. -/
def Vanish (p Q P s : ℕ) : Prop :=
  ∀ a i : ℕ, 1 ≤ a → i + (p-1)*a ≤ 2*P-2-s →
    left p Q P s a i = 0 ∧ right p P s a i = 0

end GrossCrossings.Directional.LensStop53
