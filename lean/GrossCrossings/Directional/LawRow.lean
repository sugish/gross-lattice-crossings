import GrossCrossings.Directional.LawLayerDef

/-!
# The first discrepancy in primitive projected rows

The inequality is strict. A limiting coefficient exactly equal to the
cutoff cannot survive a fixed positive margin as the prime tends to infinity.
-/

namespace GrossCrossings.Directional.LongAxis

/-- A discrepancy on a primitive binary row strictly below half height. -/
def RowDiff (A B : ShortLabel) (d m : ℤ) : Prop :=
  0 < m ∧ 8*m < d ∧ ∃ T : ℤ, primitiveRow A d m T ∧ ¬primitiveRow B d m T

/-- The first discrepancy in the prescribed direction. -/
def FirstRow (A B : ShortLabel) (d m : ℤ) : Prop :=
  RowDiff A B d m ∧ ∀ j, RowDiff A B d j → m ≤ j

/-- The short-axis obstruction, depending on the prime only through residues. -/
def RowHit (p : ℕ) (x : ℝ) : Prop :=
  ∃ (d : ℤ) (A B : ShortLabel) (m : ℤ), 3 ≤ d ∧ d < 300 ∧
    A ∈ labels ((p:ℤ)%d) d ∧ B ∈ labels ((p:ℤ)%d) d ∧
    FirstRow A B d m ∧ (d:ℝ) < (24*(m:ℝ)-d)*x

theorem RowDiff.first {A B : ShortLabel} {d m : ℤ} (h : RowDiff A B d m) :
    ∃ j : ℤ, FirstRow A B d j := by
  classical
  have ex : ∃ j : ℕ, RowDiff A B d j :=
    ⟨m.toNat,by rw [Int.toNat_of_nonneg h.1.le]; exact h⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  intro j hj
  have hj' := hj.1
  have hle := Nat.find_min' ex (m := j.toNat)
    (by rw [Int.toNat_of_nonneg hj'.le]; exact hj)
  omega

end GrossCrossings.Directional.LongAxis
