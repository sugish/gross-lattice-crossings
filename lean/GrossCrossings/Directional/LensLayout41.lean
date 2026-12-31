import GrossCrossings.Directional.LensRealize40
import GrossCrossings.Directional.LensBudget40

/-! # Separating dimensions from the local representatives

The same layout can be used with different families of labels. The total
dimension inequality in the chart follows from the three list bounds.
-/

noncomputable section

namespace GrossCrossings.Directional.LensLayout41

open LensSphere31 LensZero38 LensSupport38 LensFormal40 LensRecipes40 LensRealize40
open LensLocalPath40 LensLocalSlot40 LensNormalize39

variable {p b d w q : ℕ} [NeZero p]

/-- Dimension data on the union of coordinate faces. -/
structure Layout (p b d w q : ℕ) [NeZero p] where
  dims : ↥(region q (p^b-b*(p-1))) → Fin (2*p^d-1) → ℕ × ℕ
  closed : ∀ i k, IsClosed {z | dim dims i z ≤ k}
  fixed : ∀ u v z i, dim dims i (act (stable p q (p^b-b*(p-1))) u v z) = dim dims i z
  budget : ∀ z, Budget (p^d) (2*p^b) w (List.ofFn (dims z))

theorem Layout.small (L : Layout p b d w q) (z : ↥(region q (p^b-b*(p-1)))) :
    (∑ i, dim L.dims i z) ≤ (2*p^d-1)*(2*p^b)+w :=
  LensBudget40.bound L.dims L.budget z

/-- The local representative relation on a fixed layout. -/
structure Labels (L : Layout p b d w q) where
  rep : Fin (2*p^d-1) → A₀ → (↥(region q (p^b-b*(p-1))) → E (p^b) × ℝ) → Prop
  exists_rep : ∀ i a, ∃ f, rep i a f
  cont : ∀ i a f, rep i a f → ContinuousOn f {z | dim L.dims i z ≤ 2*p^b+w+1}
  unit : ∀ i a f, rep i a f → ∀ z, dim L.dims i z ≤ 2*p^b+w+1 → normSq (f z) = 1
  low : ∀ i a f, rep i a f → ∀ z, dim L.dims i z < 2*p^b → f z = (0,-1)
  equiv : ∀ i a f, rep i a f → ∀ u v z, dim L.dims i z ≤ 2*p^b+w+1 →
    f (act (stable p q (p^b-b*(p-1))) u v z) = (((u⁻¹*v).val : ℂ) • (f z).1, (f z).2)

def Layout.chart (L : Layout p b d w q) (ls : Labels L) :
    Chart A₀ (p^b) (2*p^d-1) (2*p^b) w (stable p q (p^b-b*(p-1))) where
  dims := L.dims
  small := L.small
  closed := L.closed
  fixed := L.fixed
  rep := ls.rep
  exists_rep := ls.exists_rep
  cont := ls.cont
  unit := ls.unit
  low := ls.low
  equiv := ls.equiv

/-- Remaining geometric inputs for the chosen layout. -/
structure Data (L : Layout p b d w q) where
  labels : Labels L
  paths : (L.chart labels).Paths
  wedges : (L.chart labels).Wedges
  swaps : (L.chart labels).Swaps
  north : (L.chart labels).ExtendsNorth LensFormal40.Z
  left : ∀ i, i ≤ w+1 → ∀ k : ℤ,
    (L.chart labels).available (k • ((p^i : ℕ) • X)) (2*p^b+i) 0 (2*p^b+i)
  right : (L.chart labels).available Y 0 (2*p^b) (2*p^b)
  extra : ∀ v : A₀, (p : ℤ) ∣ v.1 → (p : ℤ) ∣ v.2.1 →
    (L.chart labels).available v 0 0 (2*p^b+1)

def Data.toLocal {L : Layout p b d w q} (D : Data L) : Local p b d w q where
  chart := L.chart D.labels
  budget := L.budget
  paths := D.paths
  wedges := D.wedges
  swaps := D.swaps
  north := D.north
  left := D.left
  right := D.right
  extra := D.extra

#print axioms Layout.small
#print axioms Layout.chart
#print axioms Data.toLocal

end GrossCrossings.Directional.LensLayout41
