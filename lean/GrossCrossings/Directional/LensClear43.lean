import GrossCrossings.Directional.LensSphere31
import GrossCrossings.Directional.LensApprox31
import GrossCrossings.Directional.LensOrbitBatch40

/-! # Ambient approximation with simultaneous avoidance

A continuous vector map on a compact embedded space admits arbitrarily
close ambient smooth approximations avoiding the prescribed pairs of
zeros. Half the error budget is reserved for the finite perturbation.
-/

namespace GrossCrossings.Directional.LensClear43

open LensSphere31 Metric
open scoped ContDiff

variable {Z U W ι : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Finite ι] {n : ℕ}

/-- Tietze extension, approximation on the embedded compact set and
simultaneous avoidance in the ambient space. -/
theorem approx (j : Z → W) (hj : Topology.IsClosedEmbedding j)
    (F : Z → E n) (hF : Continuous F) (C : ι → LensOrbitBatch40.Chart U W)
    (hd : Module.finrank ℝ U < 2 * Module.finrank ℝ (E n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : W → E n, ContDiff ℝ 1 h ∧ (∀ z, dist (h (j z)) (F z) < ε) ∧
      ∀ i, (C i).Clear h := by
  obtain ⟨u, hu⟩ := ContinuousMap.exists_extension hj ⟨F, hF⟩
  have hK : IsCompact (Set.range j) := isCompact_range hj.continuous
  have hhalf : 0 < ε / 2 := half_pos hε
  have hcl : u ∈ closure {g : C(W, E n) | ContDiff ℝ ∞ g} :=
    ContinuousMap.dense_setOfPred_contDiff u
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at hcl
  obtain ⟨g, hg, hdist⟩ := hcl (Set.range j, ε / 2) ⟨hK, hhalf⟩
  change ContDiff ℝ ∞ g at hg
  change ∀ x ∈ Set.range j, dist (g x) (u x) < ε / 2 at hdist
  obtain ⟨h, hh, hnear, hclear⟩ :=
    LensOrbitBatch40.perturb hd g (hg.of_le (by simp)) C (Set.range j) hK (ε / 2) hhalf
  refine ⟨h, hh, fun z => ?_, hclear⟩
  have hz : j z ∈ Set.range j := ⟨z, rfl⟩
  have huz : u (j z) = F z := DFunLike.congr_fun hu z
  rw [← huz]
  exact (dist_triangle _ (g (j z)) _).trans_lt
    ((add_lt_add (hnear _ hz) (hdist _ hz)).trans_eq (add_halves ε))

#print axioms approx

end GrossCrossings.Directional.LensClear43
