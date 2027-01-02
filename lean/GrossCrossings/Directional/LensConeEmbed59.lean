import GrossCrossings.Directional.LensConeSeparate59

/-! # A closed embedding of the product of radial disks

Both factors use the same finite coordinate sets for their rank-one
projectors and radial tensor powers. The target carries the product
topology. Compactness of the quotient suffices for closedness.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCone59

abbrev Coordinates (p n : ℕ) :=
  (ℝ × ℝ) × (Fin n → Fin n → ℂ × ℂ) × ((Fin p → Fin n) → ℂ × ℂ)

variable (p n : ℕ) [NeZero p]

def coordinates (u : Disk p n) : Coordinates p n :=
  ((left p n u, right p n u),
    (fun i j => (projLeft p i j u, projRight p i j u)),
    (fun σ => (diskLeft σ u, diskRight σ u)))

theorem continuous_coordinates : Continuous (coordinates p n) := by
  refine ((continuous_left p n).prodMk (continuous_right p n)).prodMk
    (Continuous.prodMk ?_ ?_)
  · exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_projLeft p i j).prodMk (continuous_projRight p i j)
  · exact continuous_pi fun σ =>
      (continuous_diskLeft σ).prodMk (continuous_diskRight σ)

theorem injective_coordinates : Function.Injective (coordinates p n) := by
  intro u v h
  exact separate u v (congrArg (fun w => w.1.1) h) (congrArg (fun w => w.1.2) h)
    (fun i j => congrArg (fun w => (w.2.1 i j).1) h)
    (fun i j => congrArg (fun w => (w.2.1 i j).2) h)
    (fun σ => congrArg (fun w => (w.2.2 σ).1) h)
    (fun σ => congrArg (fun w => (w.2.2 σ).2) h)

theorem closed_embedding : Topology.IsClosedEmbedding (coordinates p n) :=
  (continuous_coordinates p n).isClosedEmbedding (injective_coordinates p n)

#print axioms closed_embedding

end GrossCrossings.Directional.LensCone59
