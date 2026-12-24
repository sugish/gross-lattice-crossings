import GrossCrossings.Directional.HaarTransversal
import GrossCrossings.Directional.HaarStabilizer
import GrossCrossings.Directional.HaarCompletion
import GrossCrossings.Directional.HaarPrimitive
import GrossCrossings.Directional.HaarNonzero

/-!
# The first-column integral as an actual sum over primitive vectors

In dimension at least two, each primitive integral vector occurs as the
first column of a determinant-one integral matrix. The stabilizer removes
exactly the freedom to choose the remaining columns. Signs are retained.
-/

noncomputable section

namespace GrossCrossings.Directional.HaarColumn

open MeasureTheory Filter HaarUnfold HaarStabilizer WindowBasis
open scoped ENNReal

variable {n : ℕ}

/-- The completion theorem removes the surjectivity input to the
first-column bijection. -/
def primitiveEquiv (hn : 1 ≤ n) :
    (Γ (n+1) ⧸ H n) ≃ {w : Fin (n+1) → ℤ // HaarPrimitive.Primitive w} :=
  (HaarStabilizer.equiv (complete_of_int
    (fun v hv => HaarCompletion.exists_first (by omega : 2 ≤ n+1) v hv))).trans
    (Equiv.subtypeEquivRight fun w => (HaarPrimitive.primitive_iff w).symm)

theorem first_column (g : G (n+1)) (γ : Γ (n+1)) :
    columns (g * γ.val) 0 =
      WithLp.toLp 2 (g.val.mulVec (fun i => (firstCol γ i : ℝ))) := by
  simp_rw [firstCol_cast]
  rfl

theorem fixed (g : G (n+1)) (h : H n) :
    columns (g * h.val.val) 0 = columns g 0 := by
  change WithLp.toLp 2 (g.val.mulVec (fun i => h.val.val i 0)) = _
  rw [(mem_H_iff h.val).mp h.property,axis,Matrix.mulVec_single_one]
  rfl

theorem column_sum (hn : 1 ≤ n) (g : G (n+1)) (f : E (n+1) → ℝ≥0∞) :
    (∑' c : Γ (n+1) ⧸ H n, f (columns (g * c.out.val) 0)) =
      ∑' w : {w : Fin (n+1) → ℤ // HaarPrimitive.Primitive w},
        f (WithLp.toLp 2 (g.val.mulVec (fun i => (w.val i : ℝ)))) := by
  rw [← (primitiveEquiv hn).tsum_eq (fun w =>
    f (WithLp.toLp 2 (g.val.mulVec (fun i => (w.val i : ℝ)))))]
  exact tsum_congr fun c => congrArg f (first_column g c.out)

variable [MeasurableSpace (G (n+1))] [BorelSpace (G (n+1))]
    {μ : Measure (G (n+1))} [μ.IsMulRightInvariant] {D T : Set (G (n+1))}

theorem measurable_sum {f : E (n+1) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun g : G (n+1) =>
      ∑' w : {w : Fin (n+1) → ℤ // HaarPrimitive.Primitive w},
        f (WithLp.toLp 2 (g.val.mulVec (fun i => (w.val i : ℝ))))) :=
  Measurable.tsum fun w => hf.comp (HaarNonzero.continuous_action w.val).measurable

/-- Unfold a nonnegative measurable function of the first column. -/
theorem average (hn : 1 ≤ n)
    (hD : IsFundamentalDomain (Γ (n+1)).op D μ)
    (ht : IsFundamentalDomain ((H n).map (Γ (n+1)).subtype).op T μ)
    {f : E (n+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g in T, f (columns g 0) ∂μ) =
      ∫⁻ g in D, ∑' w : {w : Fin (n+1) → ℤ // HaarPrimitive.Primitive w},
        f (WithLp.toLp 2 (g.val.mulVec (fun i => (w.val i : ℝ)))) ∂μ := by
  have hc : Continuous (fun g : G (n+1) => columns g 0) := by
    have h : Continuous (fun g : G (n+1) => fun i => g i 0) :=
      continuous_pi fun i => by fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp h
  refine (HaarTransversal.integral_changes hD ht (hf.comp hc.measurable)
    (fun g h => congrArg f (fixed g h))).trans ?_
  exact lintegral_congr_ae (Eventually.of_forall fun g => column_sum hn g f)

/-- The closed ball includes all points on its boundary. The identity
also accommodates zero or negative radii. -/
theorem closedBall (hn : 1 ≤ n)
    (hD : IsFundamentalDomain (Γ (n+1)).op D μ)
    (ht : IsFundamentalDomain ((H n).map (Γ (n+1)).subtype).op T μ)
    (R : ℝ) :
    (∫⁻ g in T, (Metric.closedBall (0 : E (n+1)) R).indicator 1 (columns g 0) ∂μ) =
      ∫⁻ g in D, ∑' w : {w : Fin (n+1) → ℤ // HaarPrimitive.Primitive w},
        (Metric.closedBall (0 : E (n+1)) R).indicator 1
          (WithLp.toLp 2 (g.val.mulVec (fun i => (w.val i : ℝ)))) ∂μ :=
  average hn hD ht (measurable_one.indicator measurableSet_closedBall)

end GrossCrossings.Directional.HaarColumn
