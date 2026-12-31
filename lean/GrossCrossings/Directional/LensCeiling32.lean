import GrossCrossings.Directional.LensCircle31
import GrossCrossings.Directional.LensSampleMap31
import GrossCrossings.Directional.LensDiffPlan31

/-!
# Sharp universal ceiling for ordinary TC of odd prime lens spaces

Use the products of evaluations of two polynomials of degree at most m
at 2m+1 distinct arguments. In dimension one we use the scalar frame.
-/

namespace GrossCrossings.Directional.LensCeiling32

open LensProfile31

variable {p : ℕ} [NeZero p]

theorem ceiling (hp : p.Prime) (ho : Odd p) (m : ℕ) :
    T p m ≤ ((4 * m + 1 : ℕ) : ℕ∞) := by
  by_cases hm : m = 0
  · subst m
    simpa using LensCircle31.upper hp ho
  have h := LensDiffPlan31.from_difference hp ho (by omega : m + 1 < 2 * m + 1)
    (LensSampleMap31.difference p m)
  rw [show 2 * (2 * m + 1) - 1 = 4 * m + 1 by omega] at h
  exact h

theorem finite (hp : p.Prime) (ho : Odd p) (m : ℕ) : T p m ≠ ⊤ :=
  (lt_of_le_of_lt (ceiling hp ho m) (WithTop.coe_lt_top _)).ne

#print axioms ceiling

end GrossCrossings.Directional.LensCeiling32
