import GrossCrossings.Directional.LawWinner
import GrossCrossings.Directional.LawLabelEnum

/-!
# A computable test for the short-axis obstruction

All ordered pairs for a given axis and residue are tested. The input
label list is generated from the determinant and the centering bounds.
-/

namespace GrossCrossings.Directional.LongAxis

def score (d r : ℤ) : ℕ :=
  winner d ((enumerate d).filter fun A => labelResidue A d == r%d)

theorem score_mod (d r : ℤ) : score d (r%d) = score d r := by
  simp only [score, Int.emod_emod]

theorem score_iff {r d : ℤ} {x : ℝ} (hd : 3 ≤ d) (hd' : d < 300) (hx : 20 < x) :
    (∃ A ∈ labels (r%d) d, ∃ B ∈ labels (r%d) d, ∃ m,
      FirstRow A B d m ∧ (d:ℝ) < (24*(m:ℝ)-d)*x) ↔
      (d:ℝ) < (24*(score d r:ℝ)-d)*x := by
  unfold score
  apply winner_iff hd hd' hx
  intro A
  rw [List.mem_filter, beq_iff_eq, mem_enumerate hd hd']

theorem rowHit_iff_score {p : ℕ} {x : ℝ} (hx : 20 < x) :
    RowHit p x ↔ ∃ d : ℤ, 3 ≤ d ∧ d < 300 ∧
      (d:ℝ) < (24*(score d (p:ℤ):ℝ)-d)*x := by
  constructor
  · rintro ⟨d,A,B,m,hd,hd',hA,hB,hm,hx'⟩
    exact ⟨d,hd,hd',(score_iff hd hd' hx).mp ⟨A,hA,B,hB,m,hm,hx'⟩⟩
  · rintro ⟨d,hd,hd',hs⟩
    obtain ⟨A,hA,B,hB,m,hm,hx'⟩ := (score_iff hd hd' hx).mpr hs
    exact ⟨d,A,B,m,hd,hd',hA,hB,hm,hx'⟩

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.score_mod
#print axioms GrossCrossings.Directional.LongAxis.score_iff
#print axioms GrossCrossings.Directional.LongAxis.rowHit_iff_score
