import GrossCrossings.Directional.LensSphere31

/-! # Radial normalization of complex linear frames -/

noncomputable section

namespace GrossCrossings.Directional.LensRadial42

open LensSphere31

variable {k : ℕ}

/-- Retain the direction of the image and the length of the input. -/
def radial (T : E k ≃ₗ[ℂ] E k) (v : E k) : E k :=
  (‖v‖ / ‖T v‖ : ℝ) • T v

@[simp] theorem radial_zero (T : E k ≃ₗ[ℂ] E k) : radial T 0 = 0 := by
  simp [radial]

@[simp] theorem norm_radial (T : E k ≃ₗ[ℂ] E k) (v : E k) :
    ‖radial T v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hT : ‖T v‖ ≠ 0 := norm_ne_zero_iff.mpr (T.map_ne_zero_iff.mpr hv)
  rw [radial, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ hT]

/-- At a zero vector, continuity follows from the norm identity alone. -/
theorem continuous_radial {X : Type*} [TopologicalSpace X] {T : X → (E k ≃ₗ[ℂ] E k)}
    (hc : Continuous (fun z : X × E k => T z.1 z.2)) :
    Continuous (fun z : X × E k => radial (T z.1) z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.2 = 0
  · rw [ContinuousAt, hz, radial_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_radial, hz, norm_zero] using
      (continuous_snd.norm.continuousAt (x := z)).tendsto
  · have hn : ‖T z.1 z.2‖ ≠ 0 := norm_ne_zero_iff.mpr ((T z.1).map_ne_zero_iff.mpr hz)
    exact (continuous_snd.norm.continuousAt.div hc.norm.continuousAt hn).smul hc.continuousAt

theorem radial_smul {u : ℂ} (hu : ‖u‖ = 1) {A B : E k ≃ₗ[ℂ] E k}
    (he : ∀ v, B v = u • A v) (v : E k) :
    radial B v = u • radial A v := by
  rw [radial, radial, he, norm_smul, hu, one_mul, smul_comm]

theorem radial_symm (T : E k ≃ₗ[ℂ] E k) (v : E k) :
    radial T.symm (radial T v) = v := by
  by_cases hv : v = 0
  · simp [hv]
  let c := ‖v‖ / ‖T v‖
  have hnv := norm_pos_iff.mpr hv
  have hc : 0 < c := div_pos hnv (norm_pos_iff.mpr (T.map_ne_zero_iff.mpr hv))
  have ht : T.symm (radial T v) = c • v := by
    change (T.symm.restrictScalars ℝ) (c • T v) = c • v
    rw [map_smul]
    exact congrArg (c • ·) (T.symm_apply_apply v)
  rw [radial, norm_radial, ht, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
    div_mul_eq_mul_div, mul_comm ‖v‖ c, div_self (mul_pos hc hnv).ne', one_smul]

#print axioms norm_radial
#print axioms continuous_radial
#print axioms radial_smul
#print axioms radial_symm

end GrossCrossings.Directional.LensRadial42
