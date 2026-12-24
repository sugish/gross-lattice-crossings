import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Volume in orthogonal coordinates

The product measure below is the ordinary product of the two intrinsic
Lebesgue measures. The Euclidean ball becomes a sum-of-squares region.
-/

namespace GrossCrossings.Directional.WindowOrthogonal

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (U : Submodule ℝ E)

def coordinates : E ≃ᵐ (U × Uᗮ) :=
  U.orthogonalDecomposition.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

theorem coordinates_apply (v : E) :
    coordinates U v = (U.orthogonalProjectionOnto v, Uᗮ.orthogonalProjectionOnto v) := by
  change WithLp.ofLp (U.orthogonalDecomposition v) = _
  rw [Submodule.orthogonalDecomposition_apply]

theorem coordinates_preserving :
    MeasurePreserving (coordinates U) volume (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp U Uᗮ).comp U.orthogonalDecomposition.measurePreserving

theorem ball_preimage :
    (coordinates U) ⁻¹' {p : U × Uᗮ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1} =
      Metric.ball (0 : E) 1 := by
  ext v
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, coordinates_apply, Metric.mem_ball,
    dist_zero_right, ← U.norm_sq_eq_add_norm_sq_projection v]
  simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg v) (zero_le_one : (0 : ℝ) ≤ 1))

theorem ball_integral (f : U × Uᗮ → ℝ) :
    (∫ v in Metric.ball (0 : E) 1,
      f (U.orthogonalProjectionOnto v, Uᗮ.orthogonalProjectionOnto v)) =
      ∫ p in {p : U × Uᗮ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}, f p := by
  rw [← ball_preimage U]
  have H := (coordinates_preserving U).setIntegral_preimage_emb
    (coordinates U).measurableEmbedding f {p : U × Uᗮ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}
  simp only [coordinates_apply] at H
  exact H

theorem projection_integral (g : U → ℝ) :
    (∫ v in Metric.ball (0 : E) 1, g (U.orthogonalProjectionOnto v)) =
      ∫ p in {p : U × Uᗮ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}, g p.1 :=
  ball_integral U (fun p => g p.1)

end

end GrossCrossings.Directional.WindowOrthogonal
