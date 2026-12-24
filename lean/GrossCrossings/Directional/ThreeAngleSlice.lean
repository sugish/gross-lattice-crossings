import GrossCrossings.Directional.ThreeSectionVolume

/-!
# Angular cut of the second-vector section

For a positive cut, scale the first vector and subtract the unwanted
inner part of the resulting ordinary section. Its boundary sphere has
zero volume. Right continuity of the explicit bound at zero also gives
the degenerate angle, without dividing by a zero scale.
-/

namespace GrossCrossings.Directional.ThreeAngleSlice

open MeasureTheory Metric Set Real Filter Topology ThreeSectionVolume
open scoped InnerProductSpace ENNReal

noncomputable section

private def cut (x : E) (b c : ℝ) : Set E :=
  {y | ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ 2 * |⟪x,y⟫_ℝ| ≤ c * ‖x‖^2}

variable {x : E} {b c : ℝ}

private theorem scaled_norm (x : E) (hc : 0 < c) :
    ‖c • x‖ = c * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]

private theorem scaled_cut (x y : E) (hc : 0 < c) :
    2 * |⟪c • x,y⟫_ℝ| ≤ ‖c • x‖^2 ↔ 2 * |⟪x,y⟫_ℝ| ≤ c * ‖x‖^2 := by
  rw [real_inner_smul_left, abs_mul, abs_of_pos hc, scaled_norm x hc, mul_pow,
    mul_left_comm, sq c, mul_assoc, mul_le_mul_iff_right₀ hc]

private theorem cut_ae (x : E) (b : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    cut x b c =ᵐ[volume] (slice (c • x) b \ slice (c • x) ‖x‖ : Set E) := by
  have hn : ∀ᵐ y : E, ‖y‖ ≠ ‖x‖ := by
    apply ae_iff.mpr
    apply measure_mono_null _ (Measure.addHaar_sphere volume (0 : E) ‖x‖)
    intro y hy
    rw [mem_sphere, dist_zero_right]
    exact not_not.mp hy
  have hs : ‖c • x‖ ≤ ‖x‖ := by
    rw [scaled_norm x hc]
    exact mul_le_of_le_one_left (norm_nonneg _) hc1
  filter_upwards [hn] with y hy
  apply propext
  change y ∈ cut x b c ↔ y ∈ slice (c • x) b \ slice (c • x) ‖x‖
  simp only [cut, slice, Set.mem_sdiff, mem_ofPred_eq, scaled_cut x y hc]
  constructor
  · rintro ⟨hxy,hyb,hcut⟩
    exact ⟨⟨hs.trans hxy,hyb,hcut⟩,fun h => hy (le_antisymm h.2.1 hxy)⟩
  · rintro ⟨⟨hxy,hyb,hcut⟩,hn'⟩
    exact ⟨(lt_of_not_ge fun hyx => hn' ⟨hxy,hyx,hcut⟩).le,hyb,hcut⟩

private theorem volume_cut_pos (hx : 0 < ‖x‖) (hb : ‖x‖ ≤ b) (hc : 0 < c) (hc1 : c ≤ 1) :
    volume (cut x b c) = ENNReal.ofReal (π * c * ‖x‖ * (b^2 - ‖x‖^2)) := by
  have hs : ‖c • x‖ ≤ ‖x‖ := by
    rw [scaled_norm x hc]
    exact mul_le_of_le_one_left hx.le hc1
  have hp : 0 < ‖c • x‖ := (scaled_norm x hc).symm ▸ mul_pos hc hx
  have hsub : slice (c • x) ‖x‖ ⊆ slice (c • x) b :=
    fun _ h => ⟨h.1,h.2.1.trans hb,h.2.2⟩
  have hfin : volume (slice (c • x) ‖x‖) ≠ ∞ := by
    rw [ThreeSectionVolume.volume_slice hp hs]
    exact ENNReal.ofReal_ne_top
  have hnn : 0 ≤ π * ‖c • x‖ * (‖x‖^2 - ‖c • x‖^2) :=
    mul_nonneg (mul_nonneg pi_pos.le hp.le) (sub_nonneg.mpr (pow_le_pow_left₀ hp.le hs 2))
  rw [measure_congr (cut_ae x b hc hc1),
    measure_sdiff hsub (measurableSet_slice _ _).nullMeasurableSet hfin,
    ThreeSectionVolume.volume_slice hp (hs.trans hb), ThreeSectionVolume.volume_slice hp hs,
    ← ENNReal.ofReal_sub _ hnn, scaled_norm x hc]
  congr 1
  ring

private theorem volume_cut_zero (hx : 0 < ‖x‖) (hb : ‖x‖ ≤ b) :
    volume (cut x b 0) = 0 := by
  let f := fun c : ℝ => ENNReal.ofReal (π * c * ‖x‖ * (b^2 - ‖x‖^2))
  have hf : Continuous f := ENNReal.continuous_ofReal.comp
    (show Continuous (fun c : ℝ => π * c * ‖x‖ * (b^2 - ‖x‖^2)) by fun_prop)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have he : f 0 = 0 := by simp [f]
    simpa only [he] using (hf.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  apply le_zero_iff.mp
  apply ge_of_tendsto ht
  have hu : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hu] with c hc hc1
  change 0 < c at hc
  change volume (cut x b 0) ≤ ENNReal.ofReal _
  rw [← volume_cut_pos hx hb hc hc1]
  exact measure_mono fun _ h =>
    ⟨h.1,h.2.1,h.2.2.trans (mul_le_mul_of_nonneg_right hc.le (sq_nonneg _))⟩

/-- Euclidean volume for the entire closed angle range, including zero. -/
theorem volume_slice (hx : 0 < ‖x‖) (hb : ‖x‖ ≤ b) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    volume {y : E | ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ 2 * |⟪x,y⟫_ℝ| ≤ c * ‖x‖^2} =
      ENNReal.ofReal (π * c * ‖x‖ * (b^2 - ‖x‖^2)) := by
  rcases hc.eq_or_lt with he | h
  · subst c
    change volume (cut x b 0) = _
    simp [volume_cut_zero hx hb]
  · exact volume_cut_pos hx hb h hc1

end

end GrossCrossings.Directional.ThreeAngleSlice
