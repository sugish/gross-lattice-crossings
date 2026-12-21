import GrossCrossings.Directional.LawShortLabels

/-!
# Projected layers of a short label

Both signs are retained. In a lift, T is an actual integer; in the
primitive binary row, only its congruence modulo the axis matters.
-/

namespace GrossCrossings.Directional.LongAxis

def proj (A : ShortLabel) (x y : ℤ) : ℤ :=
  let (k,W,b,_,_) := A
  b*x^2-W*x*y+k*y^2

def rowShift (A : ShortLabel) (x y : ℤ) : ℤ :=
  let (k,W,b,v,u) := A
  (W*u-2*b*v)*x+(W*v-2*k*u)*y

def lifted (A : ShortLabel) (d m T : ℤ) : Prop :=
  ∃ x y z : ℤ, proj A x y = m ∧ T = d*z + rowShift A x y ∧ sixPrimitive (x,y,z)

def primitiveRow (A : ShortLabel) (d m T : ℤ) : Prop :=
  ∃ x y : ℤ, proj A x y = m ∧ T ≡ rowShift A x y [ZMOD d] ∧
    Nat.gcd x.natAbs y.natAbs = 1

end GrossCrossings.Directional.LongAxis
