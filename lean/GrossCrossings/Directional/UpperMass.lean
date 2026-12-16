import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic

/-!
# First matching row among the eight slopes above one quarter

The inputs to the finite model are the eight eligibility conditions in
'rows' and the rule that the largest eligible slope wins. The identification
of these rows with the geometric problem is external. So are CRT and the
prime number theorem in arithmetic progressions, used to turn uniformly
weighted sign counts into prime densities. The local balance, the ordering
and all counts below use kernel reduction.
-/

namespace GrossCrossings.Directional.UpperMass

/-- The signs of (p/q) at q = 3, 5, 7, 11, 13, 23, 31, 47.
True means the positive sign. Primes dividing the modulus are excluded. -/
abbrev Signs := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

/-- Each row is ((d,a),eligible), with slope 4a/d. -/
def rows (s : Signs) : List ((ℕ × ℕ) × Bool) :=
  let (q3,q5,q7,q11,q13,q23,q31,q47) := s
  [((23,2), !q23),
   ((39,3), !q3 && q13),
   ((55,4), q5 && !q11),
   ((44,3), !q11),
   ((15,1), !q3 && q5),
   ((31,2), !q31),
   ((47,3), !q47),
   ((63,4), !q3 && !q7)]

def labels : List (ℕ × ℕ) :=
  [(23,2),(39,3),(55,4),(44,3),(15,1),(31,2),(47,3),(63,4)]

theorem order_check (s : Signs) :
    (rows s).map Prod.fst = labels ∧
    labels.Pairwise (fun i j => i.2 * j.1 > j.2 * i.1) ∧
    (∀ i ∈ labels, 0 < i.1 ∧ 16 * i.2 > i.1) := by
  exact ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- The output is none when all eight tests fail. -/
def selected (s : Signs) : Option (ℕ × ℕ) :=
  ((rows s).find? Prod.snd).map Prod.fst

def count (x : Option (ℕ × ℕ)) : ℕ :=
  (Finset.univ.filter (fun s : Signs => selected s = x)).card

theorem all_patterns : Fintype.card Signs = 256 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem row_counts :
    labels.map (fun i => count (some i)) = [128,32,24,24,8,20,10,1] := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem unselected : count none = 9 := by decide +kernel

/-- Nonzero residues, classified by a search for a square root.
No sign table or modular-power output is supplied. -/
def squareCount (q : ℕ) : ℕ :=
  ((List.range' 1 (q-1)).filter (fun r =>
    (List.range q).any (fun x => x*x % q == r))).length

set_option maxHeartbeats 2000000 in
theorem local_balance :
    ∀ q ∈ ([3,5,7,11,13,23,31,47] : List ℕ), Nat.Prime q ∧ 2 * squareCount q = q-1 := by
  decide +kernel

end GrossCrossings.Directional.UpperMass
