import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Continuity at the two cuts for the marked minima

The cut boundaries only involve the lengths. For the coordinates the
pointwise lemmas also work off an exceptional set of ties. The mark
need not be continuous outside the interior of the conditioning set.
-/

namespace GrossCrossings.Directional.ThreeMarkContinuity

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] {s t U : Ω → ℝ} {b : ℝ} {w : Ω}

/-- Ratio, product and mark on the product region. -/
def productCoords (s t U : Ω → ℝ) : Fin 3 → Ω → ℝ :=
  ![fun ω => (s ω / t ω) ^ 2, fun ω => (s ω * t ω ^ 2) ^ 2, U]

/-- Ratio, rescaled second length and mark on the second-length region. -/
def secondCoords (s t U : Ω → ℝ) (b : ℝ) : Fin 3 → Ω → ℝ :=
  ![fun ω => (s ω / t ω) ^ 4, fun ω => (t ω / b) ^ 6, U]

theorem product_closed (hs : Continuous s) (ht : Continuous t) :
    IsClosed {ω | s ω * t ω ^ 2 ≤ 1} :=
  isClosed_le (hs.mul (ht.pow 2)) continuous_const

theorem product_frontier (hs : Continuous s) (ht : Continuous t) :
    frontier {ω | s ω * t ω ^ 2 ≤ 1} ⊆ {ω | s ω * t ω ^ 2 = 1} :=
  frontier_le_subset_eq (hs.mul (ht.pow 2)) continuous_const

theorem second_closed (ht : Continuous t) (b : ℝ) :
    IsClosed {ω | t ω ≤ b} :=
  isClosed_le ht continuous_const

theorem second_frontier (ht : Continuous t) (b : ℝ) :
    frontier {ω | t ω ≤ b} ⊆ {ω | t ω = b} :=
  frontier_le_subset_eq ht continuous_const

theorem product_at_point (hs : ContinuousAt s w) (ht : ContinuousAt t w)
    (hpos : 0 < t w) (hU : ContinuousAt U w) :
    ∀ i, ContinuousAt (productCoords s t U i) w := by
  intro i
  fin_cases i
  · exact (hs.div₀ ht hpos.ne').pow 2
  · exact (hs.mul (ht.pow 2)).pow 2
  · exact hU

theorem second_at_point (hs : ContinuousAt s w) (ht : ContinuousAt t w)
    (hpos : 0 < t w) (hb : 0 < b) (hU : ContinuousAt U w) :
    ∀ i, ContinuousAt (secondCoords s t U b i) w := by
  intro i
  fin_cases i
  · exact (hs.div₀ ht hpos.ne').pow 4
  · exact (ht.div₀ (show ContinuousAt (fun _ : Ω => b) w from continuousAt_const) hb.ne').pow 6
  · exact hU

theorem product_at (hs : Continuous s) (ht : Continuous t) (hpos : ∀ ω, 0 < t ω)
    (hU : ∀ ω ∈ interior {v | s v * t v ^ 2 ≤ 1}, ContinuousAt U ω) :
    ∀ ω ∈ interior {v | s v * t v ^ 2 ≤ 1}, ∀ i, ContinuousAt (productCoords s t U i) ω :=
  fun ω hω => product_at_point hs.continuousAt ht.continuousAt (hpos ω) (hU ω hω)

theorem second_at (hs : Continuous s) (ht : Continuous t) (hpos : ∀ ω, 0 < t ω)
    (hb : 0 < b) (hU : ∀ ω ∈ interior {v | t v ≤ b}, ContinuousAt U ω) :
    ∀ ω ∈ interior {v | t v ≤ b}, ∀ i, ContinuousAt (secondCoords s t U b i) ω :=
  fun ω hω => second_at_point hs.continuousAt ht.continuousAt (hpos ω) hb (hU ω hω)

end

end GrossCrossings.Directional.ThreeMarkContinuity
