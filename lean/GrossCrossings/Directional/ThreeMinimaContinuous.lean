import GrossCrossings.Directional.ThreeMinimaBounds
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Continuity of both successive minima under a varying basis

We assume operator-norm continuity of the forward maps. At a base point
only its own inverse is used to measure the relative displacement. No
continuous choice of shortest vectors or continuity of a family of
inverse maps is needed. The pointwise result applies in a local chart.
-/

namespace GrossCrossings.Directional.ThreeMinimaContinuous

open Filter ThreeSaturation
open scoped Topology

noncomputable section

abbrev Space := ThreeReduced.Space

/-- Operator distance of a relative deformation from the identity. -/
def displacement (T : Space ≃L[ℝ] Space) : ℝ :=
  ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ Space‖

theorem norm_error (T : Space ≃L[ℝ] Space) (v : Space) :
    |‖T v‖ - ‖v‖| ≤ displacement T * ‖v‖ :=
  (abs_norm_sub_norm_le _ _).trans
    ((T.toContinuousLinearMap - ContinuousLinearMap.id ℝ Space).le_opNorm v)

variable {L M : Submodule ℤ Space} {x y x' y' : Space}

/-- One operator distance controls both relative errors. The reverse
bound follows by applying the frame estimate in the other direction
when the displacement is below one, and by nonnegativity otherwise. -/
theorem squeeze (h : Frame L x y) (h' : Frame M x' y') (T : Space ≃L[ℝ] Space)
    (hmap : ∀ v, v ∈ L ↔ T v ∈ M) :
    ((1 - displacement T) * ‖x‖ ≤ ‖x'‖ ∧ ‖x'‖ ≤ (1 + displacement T) * ‖x‖) ∧
    ((1 - displacement T) * ‖y‖ ≤ ‖y'‖ ∧ ‖y'‖ ≤ (1 + displacement T) * ‖y‖) := by
  have hd : 0 ≤ displacement T := norm_nonneg _
  have hu (v : Space) : ‖T v‖ ≤ (1 + displacement T) * ‖v‖ := by
    linarith only [(abs_le.mp (norm_error T v)).2]
  obtain ⟨hx, hy⟩ := ThreeMinimaBounds.bounds h h' T.toLinearEquiv
    (fun v hv => (hmap v).mp hv) (add_nonneg zero_le_one hd) hu
  by_cases ht : 0 < 1 - displacement T
  · have hl (v : Space) : ‖T.symm v‖ ≤ (1 - displacement T)⁻¹ * ‖v‖ := by
      rw [le_inv_mul_iff₀ ht]
      have he := (abs_le.mp (norm_error T (T.symm v))).1
      rw [T.apply_symm_apply] at he
      linarith only [he]
    have hback (v : Space) (hv : v ∈ M) : T.symm v ∈ L :=
      (hmap _).mpr (by rwa [T.apply_symm_apply])
    have he := ThreeMinimaBounds.bounds h' h T.symm.toLinearEquiv hback
      (inv_nonneg.mpr ht.le) hl
    exact ⟨⟨(le_inv_mul_iff₀ ht).mp he.1, hx⟩, ⟨(le_inv_mul_iff₀ ht).mp he.2, hy⟩⟩
  · have hl (u v : Space) : (1 - displacement T) * ‖u‖ ≤ ‖v‖ :=
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp ht) (norm_nonneg _)).trans (norm_nonneg _)
    exact ⟨⟨hl x x', hx⟩, ⟨hl y y', hy⟩⟩

variable {Ω : Type*} [TopologicalSpace Ω] {e : Ω → Space ≃L[ℝ] Space}
    {Λ : Ω → Submodule ℤ Space} {f g : Ω → Space} {ω₀ : Ω}

/-- The inverse in the perturbation is fixed at the base point. -/
theorem displacement_tendsto
    (he : ContinuousAt (fun ω => (e ω).toContinuousLinearMap) ω₀) :
    Tendsto (fun ω => displacement ((e ω₀).symm.trans (e ω))) (𝓝 ω₀) (𝓝 0) := by
  have hc : ContinuousAt (fun ω => (e ω).toContinuousLinearMap.comp
      (e ω₀).symm.toContinuousLinearMap) ω₀ := he.clm_comp continuousAt_const
  have hd := (hc.sub (continuousAt_const (y := ContinuousLinearMap.id ℝ Space))).norm.tendsto
  change Tendsto (fun ω => ‖(e ω).toContinuousLinearMap.comp
      (e ω₀).symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ Space‖) (𝓝 ω₀)
    (𝓝 ‖(e ω₀).toContinuousLinearMap.comp
      (e ω₀).symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ Space‖) at hd
  rw [ContinuousLinearEquiv.coe_comp_coe_symm, sub_self, norm_zero] at hd
  exact hd

private theorem sandwiched {d u : Ω → ℝ} (hd : Tendsto d (𝓝 ω₀) (𝓝 0))
    (hs : ∀ᶠ ω in 𝓝 ω₀, (1 - d ω) * u ω₀ ≤ u ω ∧ u ω ≤ (1 + d ω) * u ω₀) :
    ContinuousAt u ω₀ := by
  have hl : Tendsto (fun ω => (1 - d ω) * u ω₀) (𝓝 ω₀) (𝓝 (u ω₀)) := by
    simpa using (hd.const_sub 1).mul_const (u ω₀)
  have hu : Tendsto (fun ω => (1 + d ω) * u ω₀) (𝓝 ω₀) (𝓝 (u ω₀)) := by
    simpa using (hd.const_add 1).mul_const (u ω₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

/-- Local basis changes suffice. The minimizing frame is allowed to jump
at ties, and its selection is not assumed to be measurable. -/
theorem continuousAt_lengths
    (he : ContinuousAt (fun ω => (e ω).toContinuousLinearMap) ω₀)
    (hΛ : ∀ᶠ ω in 𝓝 ω₀, ∀ v, v ∈ Λ ω ↔ (e ω).symm v ∈ L)
    (hframe : ∀ᶠ ω in 𝓝 ω₀, Frame (Λ ω) (f ω) (g ω)) :
    ContinuousAt (fun ω => ‖f ω‖) ω₀ ∧ ContinuousAt (fun ω => ‖g ω‖) ω₀ := by
  have hd := displacement_tendsto he
  have h := (hΛ.and hframe).mono fun ω hw =>
    squeeze hframe.self_of_nhds hw.2 ((e ω₀).symm.trans (e ω)) (fun v => by
      rw [hΛ.self_of_nhds v, hw.1, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.symm_apply_apply])
  exact ⟨sandwiched hd (h.mono fun _ hω => hω.1), sandwiched hd (h.mono fun _ hω => hω.2)⟩

/-- Global form for a continuous family of deformations of a fixed lattice. -/
theorem continuous_lengths
    (he : Continuous (fun ω => (e ω).toContinuousLinearMap))
    (hΛ : ∀ ω v, v ∈ Λ ω ↔ (e ω).symm v ∈ L)
    (hframe : ∀ ω, Frame (Λ ω) (f ω) (g ω)) :
    Continuous (fun ω => ‖f ω‖) ∧ Continuous (fun ω => ‖g ω‖) := by
  have hc (ω : Ω) := continuousAt_lengths (ω₀ := ω) he.continuousAt
    (Eventually.of_forall hΛ) (Eventually.of_forall hframe)
  exact ⟨continuous_iff_continuousAt.mpr (fun ω => (hc ω).1),
    continuous_iff_continuousAt.mpr (fun ω => (hc ω).2)⟩

end

end GrossCrossings.Directional.ThreeMinimaContinuous
