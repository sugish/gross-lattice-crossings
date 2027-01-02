import GrossCrossings.Directional.LensConeBase59

/-! # Quotient model for the two disk factors and the associated vector space

At positive radius only pth roots of unity preserve the chosen disk
coordinate. At zero radius the whole circle acts in that factor.
-/

namespace GrossCrossings.Directional.LensCone59

open LensSphere31

def Move (p : ℕ) [NeZero p] {n : ℕ} (z z' : Dom n) (a b : ℂ) : Prop :=
  z.1 = z'.1 ∧ z.2.1 = z'.2.1 ∧ ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
  (z.1 = 0 ∨ ∃ c : C p, a = (c.val : ℂ)) ∧
  (z.2.1 = 0 ∨ ∃ c : C p, b = (c.val : ℂ)) ∧
  z'.2.2.1.val = a • z.2.2.1.val ∧ z'.2.2.2.val = b • z.2.2.2.val

def baseRel (p : ℕ) [NeZero p] {n : ℕ} (z z' : Dom n) : Prop :=
  ∃ a b, Move p z z' a b

def fiberRel (p : ℕ) [NeZero p] {n K : ℕ} (w w' : Dom n × E K) : Prop :=
  ∃ a b, Move p w.1 w'.1 a b ∧ w'.2 = (a*b) • w.2

abbrev Disk (p n : ℕ) [NeZero p] := Quot (baseRel p (n := n))

abbrev Total (p n K : ℕ) [NeZero p] := Quot (fiberRel p (n := n) (K := K))

end GrossCrossings.Directional.LensCone59
