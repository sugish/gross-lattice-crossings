import GrossCrossings.Directional.LensStop53

/-! # A coefficient step for multiplication by x+y -/
namespace GrossCrossings.Directional.LensAdvance54
open Finset LensRelative52 LensContradiction47

def step (f : ℕ → ℤ) (i : ℕ) : ℤ := f i - f (i+1)

def lhs (p Q b : ℕ) (f : ℕ → ℤ) (a i : ℕ) : ZMod p :=
  ∑ j ∈ range (a+1), red p f (i+(p-1)*j) *
      ((Q-1-(i+(p-1)*j)).choose j : ZMod p) *
      ((b+i+(p-1)*j).choose (a-j) : ZMod p)

def rhs (p : ℕ) (f : ℕ → ℤ) (a i : ℕ) : ZMod p :=
  ∑ j ∈ range ((p-1)*a+1), (-1 : ZMod p)^j * red p f (i+j) *
      (((p-1)*a).choose j : ZMod p)

def plus (p Q b : ℕ) (f : ℕ → ℤ) (a i : ℕ) : ZMod p :=
  ∑ j ∈ range (a+1), red p f (i+(p-1)*j) *
      ((Q-1-(i+(p-1)*j)).choose j : ZMod p) *
      ((b+1+i+(p-1)*j).choose (a-j) : ZMod p)

def minus (p Q b : ℕ) (f : ℕ → ℤ) (a i : ℕ) : ZMod p :=
  ∑ j ∈ range (a+1), red p f (i+(p-1)*j+1) *
      ((Q-1-(i+(p-1)*j)).choose j : ZMod p) *
      ((b+1+i+(p-1)*j).choose (a-j) : ZMod p)

end GrossCrossings.Directional.LensAdvance54
