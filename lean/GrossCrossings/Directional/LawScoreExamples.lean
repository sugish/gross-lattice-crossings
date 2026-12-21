import GrossCrossings.Directional.LawScore

/-!
# Kernel checks of scores from the full label enumeration

The first vector is indexed by residues 0 through 22, including the
nonunit 0. The second check uses a composite axis with 1,155 labels.
-/

namespace GrossCrossings.Directional.LongAxis

set_option maxHeartbeats 8000000 in
theorem scores23 :
    (List.range 23).map (fun i => score 23 (i:ℤ)) =
      [2,0,0,0,0,2,0,2,0,0,2,2,0,0,2,2,0,2,0,2,2,2,2] := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem score287 :
    (enumerate 287).length = 1155 ∧ score 287 11 = 13 := by
  decide +kernel

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.scores23
#print axioms GrossCrossings.Directional.LongAxis.score287
