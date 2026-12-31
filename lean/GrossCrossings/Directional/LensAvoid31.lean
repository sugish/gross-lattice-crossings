import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # A unit vector outside all lines through a smooth image -/

namespace GrossCrossings.Directional.LensAvoid31

/-- Adding a scalar parameter costs one dimension. The resulting range contains
zero and is closed under scaling, so its complement meets the unit sphere. -/
theorem exists_unit_avoiding_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E + 1 < Module.finrank ℝ F)
    (g : E → F) (hg : ContDiff ℝ 1 g) :
    ∃ y : F, ‖y‖ = 1 ∧ ∀ x : E, ∀ t : ℝ, t • g x ≠ y := by
  let f : ℝ × E → F := fun z => z.1 • g z.2
  have hf : ContDiff ℝ 1 f := ContDiff.smul contDiff_fst (hg.comp contDiff_snd)
  have hd : Module.finrank ℝ (ℝ × E) < Module.finrank ℝ F := by
    rw [Module.finrank_prod, Module.finrank_self, Nat.add_comm]
    exact hdim
  obtain ⟨v, hv⟩ := (hf.dense_compl_range_of_finrank_lt_finrank hd).nonempty
  have hv0 : v ≠ 0 := by
    intro h
    exact hv ⟨(0, 0), by simp [f, h]⟩
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ hn]
  · intro x t ht
    apply hv
    refine ⟨(‖v‖ * t, x), ?_⟩
    change (‖v‖ * t) • g x = v
    rw [mul_smul, ht, smul_inv_smul₀ hn]

end GrossCrossings.Directional.LensAvoid31
