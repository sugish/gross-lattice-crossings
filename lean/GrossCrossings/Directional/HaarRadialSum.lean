import GrossCrossings.Directional.HaarNonzero
import GrossCrossings.Directional.HaarPrimitive
import GrossCrossings.Directional.HaarZeta

/-!
# From primitive to all nonzero columns

The positive content scales the closed-ball radius. Both signs are retained
in the primitive sum, and the sum over contents contributes exactly ζ(n).
The integral is nonnegative, so no finite mass assumption on the matrix
measure is needed.
-/

noncomputable section

namespace GrossCrossings.Directional.HaarRadialSum

open MeasureTheory WindowBasis HaarUnfold
open scoped ENNReal

variable {n : ℕ}

def primitiveSum (R : ℝ) (g : G n) : ℝ≥0∞ :=
  ∑' w : {w : Fin n → ℤ // HaarPrimitive.Primitive w},
    (Metric.closedBall (0 : E n) R).indicator 1
      (WithLp.toLp 2 (g.val.mulVec (fun i => (w.val i : ℝ))))

theorem change_radius (g : G n) (w : Fin n → ℤ) (k : ℕ+) (R : ℝ) :
    (Metric.closedBall (0 : E n) R).indicator (1 : E n → ℝ≥0∞)
      (WithLp.toLp 2 (g.val.mulVec (fun i => (((k : ℕ) • w) i : ℝ)))) =
    (Metric.closedBall (0 : E n) (R / (k : ℝ))).indicator 1
      (WithLp.toLp 2 (g.val.mulVec (fun i => (w i : ℝ)))) := by
  have hk : 0 < (k : ℝ) := by positivity
  have he : (HaarNonzero.coordinates g ((k : ℕ) • w) : E n) =
      (k : ℝ) • (HaarNonzero.coordinates g w : E n) := by
    rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    rfl
  rw [← HaarNonzero.coordinates_apply, ← HaarNonzero.coordinates_apply, he]
  simp only [Set.indicator, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos hk, le_div_iff₀ hk, mul_comm (k : ℝ), Pi.one_apply]

/-- Decomposition before integration, including points on the boundary. -/
theorem decompose (g : G n) (m : ℕ) :
    (Nat.card {x : lattice g // x ≠ 0 ∧ ‖(x : E n)‖ ≤ (m : ℝ)} : ℝ≥0∞) =
      ∑' k : ℕ+, primitiveSum ((m : ℝ) / (k : ℝ)) g := by
  rw [HaarNonzero.count_orbit, HaarPrimitive.tsum (fun v : Fin n → ℤ =>
    (Metric.closedBall (0 : E n) (m : ℝ)).indicator 1
      (WithLp.toLp 2 (g.val.mulVec (fun i => (v i : ℝ)))))]
  refine tsum_congr fun k => ?_
  unfold primitiveSum
  exact tsum_congr fun w => change_radius g w.val k m

variable [MeasurableSpace (G n)] [BorelSpace (G n)]

theorem measurable_primitive (R : ℝ) : Measurable (primitiveSum (n := n) R) := by
  unfold primitiveSum
  exact Measurable.tsum fun w =>
    (measurable_one.indicator measurableSet_closedBall).comp
      (HaarNonzero.continuous_action w.val).measurable

/-- The primitive mean at every positive radius determines the nonzero
mean at integer radii. Neither normalization nor invariance of μ is assumed. -/
theorem integrate (μ : Measure (G n)) (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ R : ℝ, 0 < R →
      (∫⁻ g, ∑' w : {w : Fin n → ℤ // HaarPrimitive.Primitive w},
        (Metric.closedBall (0 : E n) R).indicator 1
          (WithLp.toLp 2 (g.val.mulVec (fun i => (w.val i : ℝ)))) ∂μ) =
        ENNReal.ofReal (C * R ^ n))
    (m : ℕ) (hm : 1 ≤ m) :
    (∫⁻ g, (Nat.card {x : lattice g // x ≠ 0 ∧ ‖(x : E n)‖ ≤ (m : ℝ)} : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal ((C * (riemannZeta (n : ℂ)).re) * (m : ℝ) ^ n) := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  simp_rw [decompose]
  rw [lintegral_tsum, ← HaarZeta.radial hn hC hm'.le]
  · exact tsum_congr fun k => h _ (div_pos hm' (by positivity : 0 < (k : ℝ)))
  · exact fun k => (measurable_primitive _).aemeasurable

end GrossCrossings.Directional.HaarRadialSum
