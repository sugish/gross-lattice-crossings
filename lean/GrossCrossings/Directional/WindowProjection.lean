import GrossCrossings.Directional.WindowOrthogonal
import GrossCrossings.Directional.WindowDensitySlice
import GrossCrossings.Directional.WindowRadialBeta
import GrossCrossings.Directional.WindowBetaShape
import GrossCrossings.Directional.WindowBetaLaw

/-! # The squared length of the projection of a uniform point of the ball -/

namespace GrossCrossings.Directional.WindowProjection
open MeasureTheory ProbabilityTheory Metric Set Module WindowBetaShape
open scoped InnerProductSpace ENNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def unitVolume (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  volume.restrict (ball 0 1)

instance : IsFiniteMeasure (unitVolume E) := by
  constructor
  rw [unitVolume, Measure.restrict_apply_univ]
  exact measure_ball_lt_top

def uniformBall (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  ((unitVolume E) univ)⁻¹ • unitVolume E

theorem total_pos : 0 < unitVolume E univ := by
  rw [unitVolume, Measure.restrict_apply_univ]
  exact measure_ball_pos _ _ zero_lt_one

instance : IsProbabilityMeasure (uniformBall E) := by
  constructor
  rw [uniformBall, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel total_pos.ne' (measure_ne_top _ _)]

def square (U : Submodule ℝ E) (x : E) := ‖U.orthogonalProjectionOnto x‖ ^ 2

theorem tests (U : Submodule ℝ E) [Nontrivial U] (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x, g (square U x) ∂unitVolume E) = (unitVolume E).real univ *
      ∫ u, g u ∂betaMeasure ((finrank ℝ U : ℝ) / 2) ((finrank ℝ Uᗮ : ℝ) / 2 + 1) := by
  have : IsProbabilityMeasure
      (betaMeasure ((finrank ℝ U : ℝ) / 2) ((finrank ℝ Uᗮ : ℝ) / 2 + 1)) :=
    isProbabilityMeasureBeta (half_pos (Nat.cast_pos.mpr finrank_pos)) (by positivity)
  have raw (f : ℝ → ℝ) (hf : Continuous f) :
      (∫ x, f (square U x) ∂unitVolume E) =
        (volume.real (ball (0 : Uᗮ) 1) * ((finrank ℝ U : ℝ) * volume.real (ball (0 : U) 1) *
        (beta ((finrank ℝ U : ℝ) / 2) ((finrank ℝ Uᗮ : ℝ) / 2 + 1) / 2))) *
        ∫ u, f u ∂betaMeasure ((finrank ℝ U : ℝ) / 2) ((finrank ℝ Uᗮ : ℝ) / 2 + 1) := by
    have hp := WindowOrthogonal.projection_integral U (fun y => f (‖y‖ ^ 2))
    refine hp.trans ?_
    refine (WindowDensitySlice.open_integral (volume : Measure U) (volume : Measure Uᗮ) f hf).trans ?_
    rw [WindowRadialBeta.open_integral, mul_assoc (volume.real _)]
  have he := raw (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at he
  rw [raw g hg, he]

theorem law (U : Submodule ℝ E) [Nontrivial U] :
    (uniformBall E).map (square U) =
      betaMeasure ((finrank ℝ U : ℝ) / 2) ((finrank ℝ Uᗮ : ℝ) / 2 + 1) := by
  have hm : Measurable (square U) :=
    (U.orthogonalProjectionOnto.continuous.norm.pow 2).measurable
  rw [uniformBall, Measure.map_smul,
    WindowBetaLaw.map_eq hm (half_pos (Nat.cast_pos.mpr finrank_pos)) (by positivity) (tests U),
    smul_smul, ENNReal.inv_mul_cancel total_pos.ne' (measure_ne_top _ _), one_smul]

theorem prior_law {n : ℕ} (hdim : finrank ℝ E = n) (f : Fin n → E) (i : Fin n)
    (hi : LinearIndependent ℝ (fun j : Set.Iio i => f j)) :
    (uniformBall E).map (square (WindowQR.prior f i)ᗮ) =
      betaMeasure (first n i) (second i) := by
  have hd := WindowQR.residual_dimension f i hdim hi
  have : Nontrivial (WindowQR.prior f i)ᗮ :=
    finrank_pos_iff.mp (hd.symm ▸ Nat.sub_pos_of_lt i.isLt)
  obtain ⟨ha,hb⟩ := parameters f i hdim hi
  rw [law, Submodule.orthogonal_orthogonal, ha, hb]

end
end GrossCrossings.Directional.WindowProjection
