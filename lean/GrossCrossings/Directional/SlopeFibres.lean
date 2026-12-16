import GrossCrossings.Directional.HeadMass

/-!
# Unit residues supporting the 39 slopes at or above 7/40

Use exactly the finite event input and sign model of HeadMass.
Run its first-hit calculation separately on each unit class. Each
positive jump records the slope via x ↦ (x+1)/(6x). A row at time
(0,0) records all survivors, measured in the original units of 2^-28.
The lattice reduction, prime distribution and attainability of the
geometric bounds are separate questions.
-/

namespace GrossCrossings.Directional.HeadMass

/-- The supports in slope-fibres.md, in the order of the atom table. -/
def fibres : List ((ℕ × ℕ) × List ℕ) :=
  [((8,23),units), ((4,13),[5,11,17,23]), ((16,55),units),
   ((3,11),units), ((4,15),[5,11,17,23]), ((8,31),units),
   ((12,47),units), ((16,63),[5,11,17,23]), ((5,21),[7,19]),
   ((16,71),units), ((3,14),[5,11,13]), ((7,33),[17]),
   ((4,19),[1,7,13,19,23]), ((5,24),[19]), ((8,39),[1,7,13]),
   ((12,59),[1,7,13,23]), ((16,79),[1,7,13,23]), ((24,119),[1,23]),
   ((1,5),[7]), ((28,143),[23]), ((32,167),[1,7,13]),
   ((36,191),[1,7,13]), ((8,43),[1,13]), ((44,239),[1,7,13]),
   ((17,93),[7]), ((48,263),[1,13]), ((52,287),[1]),
   ((20,111),[1,13]), ((56,311),[1,13]), ((9,50),[13]),
   ((12,67),[1]), ((23,129),[1,13]), ((64,359),[1,13]),
   ((68,383),[1,13]), ((11,62),[13]), ((3,17),[1]),
   ((76,431),[1]), ((84,479),[1]), ((7,40),[1])]

/-- Keep a positivity indicator for each jump and the exact final mass. -/
def supportTrace (a : ℕ) : List Row :=
  (replay batches [(a, [])]).map fun r =>
    (r.1, if r.1.2 = 0 then r.2 else min 1 r.2)

/-- Convert the residue table to the first-hit times already checked
against the fractions by all_fractions. -/
def expectedTrace (a : ℕ) : List Row :=
  ((expected.zip fibres).filterMap fun r =>
    if r.2.2.contains a then some (r.1.1, 1) else none) ++
    [((0,0), if a = 1 then 3 else 0)]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
/-- Replay by residue, including the three surviving mass units at 1
and the absence of survivors at all seven other residues. -/
theorem fibre_support :
    ∀ a ∈ units, supportTrace a = expectedTrace a := by decide +kernel

set_option maxRecDepth 12000 in
/-- The two tables align, without missing, repeated or extra entries. -/
theorem fibre_alignment :
    fibres.length = expected.length ∧ fibres.map Prod.fst = fractions.map Prod.fst ∧
    (fibres.map Prod.fst).Nodup ∧
    (∀ r ∈ fibres, r.2 ≠ [] ∧ units.filter r.2.contains = r.2) := by decide +kernel

/-- The smaller bound is available precisely when some supporting
residue is three modulo four. -/
def allowsSmall (as : List ℕ) : Bool := as.any fun a => a % 4 == 3

set_option maxRecDepth 12000 in
theorem fibre_counts :
    (fibres.map fun r => r.2.length).sum = 119 ∧
    (units.map fun a => (fibres.filter fun r => r.2.contains a).length) =
      [27,10,16,10,23,10,9,14] ∧
    (fibres.filter fun r => allowsSmall r.2).length = 23 ∧
    (fibres.filter fun r => !allowsSmall r.2).length = 16 := by decide +kernel

/-- Sum full atom masses, not just contributions from residues one
modulo four. The residual row belongs entirely to the second group. -/
def restrictedMass (rows : List Row) : ℕ :=
  ((rows.zip fibres).map fun r => if allowsSmall r.2.2 then 0 else r.1.2).sum +
    ((rows.drop fibres.length).map Prod.snd).sum

set_option maxRecDepth 12000 in
theorem restricted_mass :
    restrictedMass (replay batches start) * 524288 = 281 * 2 ^ 28 := by
  rw [first_hit_masses]
  decide +kernel

end GrossCrossings.Directional.HeadMass
