import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Complex.Tietze

/-!
# Smooth approximation on the unit sphere

Extend the map by Tietze and use smooth density for uniform convergence
on compact subsets, with the sphere as the compact set.
-/

namespace GrossCrossings.Directional.LensApprox31

open Metric
open scoped ContDiff

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A continuous map on the unit sphere admits an ambient C¹ approximation
with pointwise error strictly less than one. -/
theorem exists_contDiff_approx (f : ↥(sphere (0 : E) 1) → F) (hf : Continuous f) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ ∀ x : ↥(sphere (0 : E) 1), dist (g x) (f x) < 1 := by
  let := FiniteDimensional.complete ℝ F
  obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere ⟨f, hf⟩
  have hd : u ∈ closure {g : C(E, F) | ContDiff ℝ ∞ g} :=
    ContinuousMap.dense_setOfPred_contDiff u
  rw [mem_closure_iff_nhds_basis
    (nhds_basis_uniformity uniformity_basis_dist.compactConvergenceUniformity)] at hd
  obtain ⟨g, hg, hdist⟩ := hd (sphere (0 : E) 1, 1) ⟨isCompact_sphere _ _, one_pos⟩
  change ContDiff ℝ ∞ g at hg
  change ∀ x ∈ sphere (0 : E) 1, dist (g x) (u x) < 1 at hdist
  refine ⟨g, hg.of_le (by simp), fun x ↦ ?_⟩
  have hux : u x = f x := DFunLike.congr_fun hu x
  rw [← hux]
  exact hdist x x.property

end GrossCrossings.Directional.LensApprox31
