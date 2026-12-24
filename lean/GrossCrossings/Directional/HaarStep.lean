import GrossCrossings.Directional.HaarColumn
import GrossCrossings.Directional.HaarRadialSum
import GrossCrossings.Directional.HaarMeanMass

/-!
# One step in the quotient-volume recurrence

An unnormalized first-column integral on a stabilizer domain gives the
primitive count on a full fundamental domain. Summing positive multiples
contributes the zeta factor. The nonzero lattice-point mean then recovers
the mass of the full fundamental domain, including its finiteness.
-/

namespace GrossCrossings.Directional.HaarStep

open MeasureTheory Module Metric WindowBasis HaarUnfold HaarStabilizer
open scoped ENNReal

variable {n : ℕ} [MeasurableSpace (G (n + 1))] [BorelSpace (G (n + 1))]
  {μ : Measure (G (n + 1))} [μ.IsMulRightInvariant] {D T : Set (G (n + 1))}

/-- An intensity `C` on first columns gives total mass `C ζ(n + 1)`. -/
theorem mass (hn : 1 ≤ n)
    (hD : IsFundamentalDomain (Γ (n + 1)).op D μ)
    (ht : IsFundamentalDomain ((H n).map (Γ (n + 1)).subtype).op T μ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ R : ℝ, 0 < R →
      (∫⁻ g in T, (closedBall (0 : E (n + 1)) R).indicator 1 (columns g 0) ∂μ) =
        ENNReal.ofReal C * volume (closedBall (0 : E (n + 1)) R)) :
    μ D = ENNReal.ofReal (C * (riemannZeta ((n : ℂ) + 1)).re) := by
  let κ := volume.real (closedBall (0 : E (n + 1)) 1)
  have hκ : ENNReal.ofReal κ = volume (closedBall (0 : E (n + 1)) 1) :=
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne
  have hk : 0 ≤ κ := ENNReal.toReal_nonneg
  have hd : finrank ℝ (E (n + 1)) = n + 1 :=
    finrank_euclideanSpace.trans (Fintype.card_fin _)
  have hp : ∀ R : ℝ, 0 < R →
      (∫⁻ g in D, HaarRadialSum.primitiveSum R g ∂μ) =
        ENNReal.ofReal ((C * κ) * R ^ (n + 1)) := by
    intro R hR
    unfold HaarRadialSum.primitiveSum
    rw [← HaarColumn.closedBall hn hD ht R, h R hR,
      volume.addHaar_closedBall' _ hR.le, hd, ← hκ,
      ← ENNReal.ofReal_mul (pow_nonneg hR.le _), ← ENNReal.ofReal_mul hC]
    congr 1
    ring
  rw [← Measure.restrict_apply_univ]
  refine HaarMeanMass.mass (μ.restrict D) (Nat.succ_pos _) ?_
  intro m hm
  have hi := HaarRadialSum.integrate (μ.restrict D) (Nat.succ_le_succ hn)
    (mul_nonneg hC hk) hp m hm
  rw [show ((↑(n + 1) : ℂ)) = (n : ℂ) + 1 by simp,
    mul_right_comm C κ (riemannZeta ((n : ℂ) + 1)).re] at hi
  exact hi

/-- The induction step for the product of real zeta values. -/
theorem zeta (hn : 1 ≤ n)
    (hD : IsFundamentalDomain (Γ (n + 1)).op D μ)
    (ht : IsFundamentalDomain ((H n).map (Γ (n + 1)).subtype).op T μ)
    (h : ∀ R : ℝ, 0 < R →
      (∫⁻ g in T, (closedBall (0 : E (n + 1)) R).indicator 1 (columns g 0) ∂μ) =
        ENNReal.ofReal (HaarZeta.Z n) * volume (closedBall (0 : E (n + 1)) R)) :
    μ D = ENNReal.ofReal (HaarZeta.Z (n + 1)) := by
  rw [HaarZeta.Z_succ hn]
  exact mass hn hD ht (HaarZeta.Z_pos n).le h

end GrossCrossings.Directional.HaarStep
