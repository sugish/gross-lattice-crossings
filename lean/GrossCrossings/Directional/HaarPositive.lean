import GrossCrossings.Directional.HaarCone

/-! # The cone measure is nonzero in every positive dimension -/

namespace GrossCrossings.Directional.HaarCone

open MeasureTheory Set
open scoped ENNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (e : OrthonormalBasis (Fin n) ℝ E)

/-- The strict determinant interval contains a neighborhood of the
orthonormal frame scaled by one half. -/
theorem surface_univ_pos (hn : 0 < n) : 0 < surface e Set.univ := by
  rw [surface_apply e MeasurableSet.univ]
  refine pos_iff_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hn.ne') (ne_of_gt ?_))
  have hopen : IsOpen (D e ⁻¹' Ioo 0 1) := isOpen_Ioo.preimage (continuous_D e)
  have hmem : ((1 / 2 : ℝ) • ⇑e.toBasis) ∈ D e ⁻¹' Ioo 0 1 := by
    have he : D e e.toBasis = 1 := e.toBasis.det_self
    rw [mem_preimage, D_smul, he, mul_one, mem_Ioo]
    exact ⟨pow_pos (by norm_num) n,
      pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'⟩
  refine lt_of_lt_of_le (hopen.measure_pos volume ⟨_, hmem⟩) (measure_mono ?_)
  exact fun _ h => ⟨h.1, h.2.le, Set.mem_univ _⟩

theorem surface_ne_zero (hn : 0 < n) : surface e ≠ 0 := by
  intro h
  have hp := surface_univ_pos e hn
  rw [h, Measure.coe_zero, Pi.zero_apply] at hp
  exact lt_irrefl _ hp

end GrossCrossings.Directional.HaarCone
