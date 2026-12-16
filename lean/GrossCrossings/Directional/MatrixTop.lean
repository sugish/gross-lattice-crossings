import GrossCrossings.Directional.MatrixSharp
import GrossCrossings.Directional.TopCriterion

/-!
# The eleven corrections of the matrix maximum
-/

namespace GrossCrossings.Directional

theorem matrix_top_iff {p : ℕ} [Fact (Nat.Prime 23)] (hp : p.Prime) (hg : 138240 ≤ p) :
    8*p ≤ 23*matrixMaximum p ↔ legendreSym 23 (p:ℤ) = -1 := by
  apply sharp_legendre hp hg ((matrix_cover hp hg).covers hp.pos)
  exact (lt_or_ge (23*matrixMaximum p) (8*p)).imp_right (matrix_square hp hg)

theorem matrix_eleven :
    (List.range 11).map (fun i => correctionClass (i+1)) =
      [20,11,19,21,17,7,14,15,10,22,5] ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ 11 →
      (∀ p ≥ 138240, p.Prime → (23*matrixMaximum p = 8*p+t^2 ↔ p % 23 = correctionClass t)) ∧
      Set.Infinite {p : ℕ | p.Prime ∧ p % 23 = correctionClass t ∧ 23*matrixMaximum p = 8*p+t^2}  :=
  all_eleven_corrections (B := matrixMaximum) fun _ hg hp _ ht hr => matrix_at_root hp hg ht hr

end GrossCrossings.Directional
