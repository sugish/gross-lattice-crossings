import GrossCrossings.Directional.LensResidualVector38
import GrossCrossings.Directional.LensFace38
import GrossCrossings.Directional.LensSliceDims38

/-! The region for the remaining homotopy can be fixed in advance. It
is a union of coordinate products, with no choice of cellular diagonal
in the residual step. -/

namespace GrossCrossings.Directional.LensZero38

open LensSphere31 LensResidualVector38
open LensFace38 (face)

def region (q r : ℕ) : Set (S q × S q) :=
  {z | ∃ i : ℕ, i ≤ r ∧ z.1 ∈ face i ∧ z.2 ∈ face (r-i)}

theorem mem_iff {q r : ℕ} (x y : S q) :
    (x,y) ∈ region q r ↔ r ≤ first x + first y := by
  change (∃ i : ℕ, i ≤ r ∧ (∀ a : Fin q, a.val < i → x.val a = 0) ∧
    ∀ a : Fin q, a.val < r-i → y.val a = 0) ↔ _
  simp only [← le_first_iff]
  constructor
  · rintro ⟨i, hi, hx, hy⟩
    omega
  · intro h
    exact ⟨r-first y, by omega, by omega, by omega⟩

theorem zero_set (q r : ℕ) : region q r = {z : S q × S q | v r z = 0} := by
  ext ⟨x,y⟩
  exact (mem_iff x y).trans (v_eq_zero_iff r x y).symm

theorem closed (q r : ℕ) : IsClosed (region q r) := by
  rw [zero_set]
  exact isClosed_eq (continuous_v q r) continuous_const

theorem stable (p q r : ℕ) [NeZero p] (a b : C p) (x y : S q)
    (h : (x,y) ∈ region q r) : (a • x,b • y) ∈ region q r := by
  obtain ⟨i,hi,hx,hy⟩ := h
  exact ⟨i,hi,LensFace38.stable _ a hx,LensFace38.stable _ b hy⟩

/-- Exact arithmetic excess over the dimension of the smallest product
of tail-coordinate faces containing a point in the fixed region. -/
theorem dimension {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    let C := b*(p-1)
    let P := p^b
    let q := p^(2*C+b)
    let r := P-C
    let t := 2*p^(2*C)-1
    ∀ x y : S q, (x,y) ∈ region q r →
      (2*(q-first x)-1) + (2*(q-first y)-1) + 2*(first x+first y-r) = 2*(t*P)+(2*C-2) := by
  intro C P q r t x y h
  exact LensSliceDims38.deficit hp hb _ _ ((mem_iff x y).mp h) (first_lt x) (first_lt y)

#print axioms zero_set
#print axioms dimension

end GrossCrossings.Directional.LensZero38
