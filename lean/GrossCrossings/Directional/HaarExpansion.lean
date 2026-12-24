import GrossCrossings.Directional.HaarLaw
import GrossCrossings.Directional.HaarProfileError

/-! # The first correction with its quadratic remainder for Haar lattices -/
namespace GrossCrossings.Directional.HaarLaw
open MeasureTheory Filter WindowDensity HaarUnfold Asymptotics
open HaarGroup (surfaceSL)
open scoped Topology Real
noncomputable section

/-- The implied constant may depend on the dimension. -/
theorem expansion {n : ℕ} [NeZero n] [MeasurableSpace (G n)] [BorelSpace (G n)]
    {D : Set (G n)} (hD : IsFundamentalDomain (Γ n).op D (surfaceSL n)) :
    (fun z : ℝ => F D z / z ^ exponent n - edgeConstant n * (1 + z * firstZ n))
      =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) := by
  refine (HaarProfileError.profile_error (NeZero.pos n) (edgeConstant n)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_eq hD] with z hz
  rw [hz]

/-- In dimension three the volume coordinate is z = b³ - 1. -/
theorem three [MeasurableSpace (G 3)] [BorelSpace (G 3)] {D : Set (G 3)}
    (hD : IsFundamentalDomain (Γ 3).op D (surfaceSL 3)) :
    (fun z : ℝ => F D z / z ^ (7/2 : ℝ) -
      64 * Real.sqrt 2 * π / (105 * (riemannZeta 3).re) * (1 - 41 / 36 * z))
      =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) := by
  have h := expansion hD
  rw [edgeConstant_three, WindowEdge.firstZ_three, show exponent 3 = 7/2 by norm_num [exponent]] at h
  refine h.congr ?_ (fun _ => rfl)
  intro z
  ring

/-- Existence and the concrete expansion together, with no chosen-domain
input. The probability is the normalized cone Haar measure. -/
theorem three_exists [MeasurableSpace (G 3)] [BorelSpace (G 3)] :
    ∃ D : Set (G 3), MeasurableSet D ∧ IsFundamentalDomain (Γ 3).op D (surfaceSL 3) ∧
      IsProbabilityMeasure (probability D) ∧
      (fun z : ℝ => F D z / z ^ (7/2 : ℝ) -
        64 * Real.sqrt 2 * π / (105 * (riemannZeta 3).re) * (1 - 41 / 36 * z))
        =O[𝓝[>] 0] (fun z : ℝ => z ^ 2) := by
  obtain ⟨D,hm,hD⟩ := HaarAverage.domain 3
  exact ⟨D,hm,hD,isProbability hD,three hD⟩

end
end GrossCrossings.Directional.HaarLaw
