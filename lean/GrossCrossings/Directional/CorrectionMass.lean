import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Distribution of the seven-term correction

The input is the formula for E = 2 N(p) - h(-96p)/8 verified separately
in check_correction.py. A pattern specifies a unit modulo 24 and the six
Legendre signs (p/q) for q = 5, 7, 11, 13, 17, 19 in that order.
True denotes +1. The counts and both moments below use kernel reduction.

The identification with Gross lattices and the use of CRT and the prime
number theorem for fixed arithmetic progressions to give these patterns
equal prime density are external to this finite calculation.
-/

namespace GrossCrossings.Directional.CorrectionMass

abbrev Pattern := Fin 8 × Bool × Bool × Bool × Bool × Bool × Bool

/-- The two units in each successive interval of length six. -/
def residue (i : Fin 8) : ℕ := 6 * (i.val / 2) + 4 * (i.val % 2) + 1

theorem unit_list :
    (List.finRange 8).map residue =
      (List.range 24).filter (fun r => r.gcd 24 == 1) := by decide +kernel

def square (q r : ℕ) : Bool := (List.range q).any (fun x => x*x % q == r)

theorem local_balance :
    ∀ q ∈ ([5,7,11,13,17,19] : List ℕ), Nat.Prime q ∧
      2 * ((List.range' 1 (q-1)).filter (square q)).length = q-1 := by
  decide +kernel

/-- The d = 160 term uses the same sign at 5 as the d = 95 term. -/
theorem test_160 :
    ∀ r ∈ List.range 40,
      (r % 8 = 1 ∧ square 5 (r % 5) = false) ↔ r = 17 ∨ r = 33 := by
  decide +kernel

def indicator (b : Bool) : ℤ := if b then 1 else 0

/-- Terms in order of d = 8, 24, 95, 96, 119, 143, 160. -/
def correction (s : Pattern) : ℤ :=
  let (i,q5,q7,q11,q13,q17,q19) := s
  let r := residue i
  (-indicator (r % 8 == 5 || r % 8 == 7)) +
    indicator (r == 17 || r == 23) +
    2 * (indicator (q5 && !q19) +
         indicator (r == 17 || r == 19) +
         indicator (q7 && !q17) +
         indicator (q11 && !q13) +
         indicator (r % 8 == 1 && !q5))

def count (e : ℤ) : ℕ :=
  (Finset.univ.filter (fun s : Pattern => correction s = e)).card

theorem all_patterns : Fintype.card Pattern = 512 := by decide +kernel

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem support : ∀ s : Pattern, -1 ≤ correction s ∧ correction s ≤ 9 := by
  decide +kernel

theorem distribution :
    ([-1,0,1,2,3,4,5,6,7,8,9] : List ℤ).map count =
      [81,63,81,114,36,64,36,14,19,1,3] := by decide +kernel

/-- The mean of E is 2 under the uniform measure. -/
theorem mean :
    (∑ s : Pattern, correction s) = 2 * (Fintype.card Pattern : ℤ) := by
  decide +kernel

/-- The centered second moment of E is 5 under the same measure. -/
theorem variance :
    (∑ s : Pattern, (correction s - 2) * (correction s - 2)) =
      5 * (Fintype.card Pattern : ℤ) := by
  decide +kernel

end GrossCrossings.Directional.CorrectionMass
