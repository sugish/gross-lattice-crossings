import GrossCrossings.Directional.PlaneExcessVolume
import GrossCrossings.Directional.HaarPairMean

/-! # The marked-companion mean and the factor from independent signs

This file separates the incidence identity from its measure-theoretic
consequences. The four-to-one count is needed only almost everywhere.
-/
namespace GrossCrossings.Directional.PlaneExcess
open MeasureTheory ThreeZetaIntensity ThreeFrameRealization ThreeIncidence HaarUnfold
open HaarGroup (surfaceSL)
open scoped ENNReal Real
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Λ : Ω → Lattice)
    (hm : ThreeNull.FrameMean μ (primitive ∘ Λ) primitiveIntensity) {b : ℝ}

include hm in
theorem signed_mean (hb : 0 ≤ b) :
    Measurable (fun ω => Measure.count (primitive (Λ ω) ∩ test b)) ∧
      (∫⁻ ω, Measure.count (primitive (Λ ω) ∩ test b) ∂μ) =
        ENNReal.ofReal (11 * b^6 / (3 * zetaThree)) := by
  obtain ⟨hmeas,hmean⟩ := hm (test b) (measurable_test b)
  refine ⟨hmeas,?_⟩
  simp only [Function.comp_apply,test_volume hb,primitiveIntensity,zetaTwo_eq] at hmean
  rw [hmean,← ENNReal.ofReal_mul (by have := zetaThree_pos; positivity)]
  congr 1
  have hz := zetaThree_pos
  field_simp
  ring

include hm in
theorem quarter_mean (hb : 0 ≤ b)
    (hfin : ∀ ω, (primitive (Λ ω) ∩ test b).Finite) :
    Integrable (fun ω => ((primitive (Λ ω) ∩ test b).ncard : ℝ) / 4) μ ∧
      (∫ ω, ((primitive (Λ ω) ∩ test b).ncard : ℝ) / 4 ∂μ) =
        11 * (b^3)^2 / (12 * zetaThree) := by
  let F := fun ω => Measure.count (primitive (Λ ω) ∩ test b)
  obtain ⟨hF,hmean⟩ := signed_mean Λ hm hb
  have hc (ω : Ω) : F ω = ((primitive (Λ ω) ∩ test b).ncard : ℝ≥0∞) := by
    rw [show F ω = _ from Measure.count_apply_finite _ (hfin ω),
      Set.ncard_eq_toFinset_card _ (hfin ω)]
  have hr : (fun ω => ((primitive (Λ ω) ∩ test b).ncard : ℝ) / 4) =
      fun ω => (F ω).toReal / 4 := by
    funext ω
    rw [hc,ENNReal.toReal_natCast]
  have ht : ∀ᵐ ω ∂μ, F ω < ∞ := Filter.Eventually.of_forall fun ω => by
    rw [hc]
    exact ENNReal.natCast_lt_top _
  change Measurable F at hF
  change (∫⁻ ω, F ω ∂μ) = _ at hmean
  have hne : (∫⁻ ω, F ω ∂μ) ≠ ∞ := hmean.trans_ne ENNReal.ofReal_ne_top
  have hz := zetaThree_pos
  rw [hr]
  have hI : Integrable (fun ω => (F ω).toReal) μ := by
    refine ⟨hF.ennreal_toReal.aestronglyMeasurable,?_⟩
    change (∫⁻ ω, ‖(F ω).toReal‖ₑ ∂μ) < ∞
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (lt_top_iff_ne_top.mpr hne)
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine ⟨hI.div_const 4,?_⟩
  rw [integral_div, integral_toReal hF.aemeasurable ht,hmean,ENNReal.toReal_ofReal (by positivity)]
  ring

include hm in
/-- The incidence equality may fail on shear and length ties. -/
theorem excess_mean (hb : 0 ≤ b) (N : Ω → ℕ)
    (hfin : ∀ ω, (primitive (Λ ω) ∩ test b).Finite)
    (hcount : ∀ᵐ ω ∂μ, (primitive (Λ ω) ∩ test b).ncard = 4 * N ω) :
    Integrable (fun ω => (N ω : ℝ)) μ ∧
      (∫ ω, (N ω : ℝ) ∂μ) = 11 * (b^3)^2 / (12 * zetaThree) := by
  obtain ⟨hI,hM⟩ := quarter_mean Λ hm hb hfin
  have he : (fun ω => ((primitive (Λ ω) ∩ test b).ncard : ℝ) / 4) =ᵐ[μ]
      (fun ω => (N ω : ℝ)) := by
    filter_upwards [hcount] with ω h
    simp only [h,Nat.cast_mul,Nat.cast_ofNat]
    ring
  exact ⟨hI.congr he,(integral_congr_ae he).symm.trans hM⟩

variable [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}

theorem haar_mean (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3))
    (hb : 0 ≤ b) (N : G 3 → ℕ)
    (hfin : ∀ g, (primitive (lattice g) ∩ test b).Finite)
    (hcount : ∀ᵐ g ∂HaarLaw.probability D, (primitive (lattice g) ∩ test b).ncard = 4 * N g) :
    Integrable (fun g => (N g : ℝ)) (HaarLaw.probability D) ∧
      (∫ g, (N g : ℝ) ∂HaarLaw.probability D) = 11 * (b^3)^2 / (12 * zetaThree) :=
  excess_mean lattice (HaarPair.frameMean hD) hb N hfin hcount

end
end GrossCrossings.Directional.PlaneExcess
