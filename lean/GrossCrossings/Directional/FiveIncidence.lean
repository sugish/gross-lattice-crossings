import GrossCrossings.Directional.FiveLines

/-!
# Five types of full-rank subsets and their incidence coefficients

A line occurs once in each list. A plane is recorded as the list of all
lines on it, in the common order inherited from the ambient configuration.
Thus erasing duplicates identifies a plane even when several pairs span it.
The three equations are pointwise identities on rank-three configurations.
No basis count is taken with multiplicity, and no Haar mean is assumed.
-/

namespace GrossCrossings.Directional.Five

inductive Shape where
  | B | T | Q | D | K
  deriving DecidableEq, Repr

open Shape

def models : List Shape := [B, T, Q, D, K]

def model : Shape → List Vec
  | B => axes
  | T => (1,-1,0) :: axes
  | Q => (1,1,1) :: axes
  | D => (1,-1,0) :: (1,0,-1) :: axes
  | K => (1,-1,0) :: (1,0,-1) :: (0,1,-1) :: axes

def independent : List Vec → Bool
  | [x,y,z] => det x y z != 0
  | _ => false

def full (s : List Vec) : Bool := (s.sublistsLen 3).any independent

/-- Distinguish the two four-line types by the existence of a dependent
triple. Only full-rank subsets of the admissible configurations are used. -/
def shape (s : List Vec) : Shape :=
  match s.length with
  | 3 => B
  | 4 => if (s.sublistsLen 3).all independent then Q else T
  | 5 => D
  | _ => K

def fullSets (s : List Vec) : List (List Vec) := s.sublists.filter full

def count (s : List Vec) (k : Shape) : ℕ :=
  ((fullSets s).filter (fun t => decide (shape t = k))).length

def row : Shape → List ℕ
  | B => [1,0,0,0,0]
  | T => [3,1,0,0,0]
  | Q => [4,0,1,0,0]
  | D => [8,4,1,1,0]
  | K => [16,12,3,6,1]

def plane (s : List Vec) : List Vec → List Vec
  | [u,v] => s.filter fun x => det u v x == 0
  | _ => []

def planes (s : List Vec) := ((s.sublistsLen 2).map (plane s)).eraseDups

def planeExcess (s : List Vec) : ℕ := ((planes s).map (fun p => p.length - 1)).sum

def table : Shape → ℕ × ℕ × ℕ
  | B => (3,3,3)
  | T => (4,4,5)
  | Q => (4,6,6)
  | D => (5,6,8)
  | K => (6,7,11)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem incidence :
    ∀ s ∈ configs, models.map (count s) = row (shape s) ∧
      (s.length, (planes s).length, planeExcess s) = table (shape s) := by
  decide +kernel

/-- Pointwise coefficients for the first, second and third successive minima.
The proper-flat contribution in the first equation is the line count minus
the sum of the plane excesses. -/
theorem corrections {s : List Vec} (hs : s ∈ configs) :
    (s.length : ℤ) - planeExcess s + count s B - count s T - count s Q + count s D -
      count s K = 1 ∧
    ((planes s).length : ℤ) - 2*count s B + 3*count s T + 3*count s Q - 4*count s D +
      5*count s K = 1 ∧
    (count s B : ℤ) - 2*count s T - 3*count s Q + 4*count s D - 6*count s K = 1 := by
  obtain ⟨hr, ht⟩ := incidence s hs
  cases h : shape s <;> simp [h, row, table, models] at hr ht <;> omega

end GrossCrossings.Directional.Five
