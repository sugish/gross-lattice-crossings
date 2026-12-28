import GrossCrossings.Directional.WindowMultiplicity
import GrossCrossings.Directional.WindowDensityMoment
import GrossCrossings.Directional.WindowDensityLog

/-!
# From the expected number of short oriented bases to the rank probability

The remaining identity is a first moment on the determinant-one slice.
It is stated explicitly, without any hypothesis about the probability
of the event itself, its multiplicity, or its asymptotic expansion.
-/
namespace GrossCrossings.Directional.WindowEdge
open MeasureTheory Filter WindowBasis WindowMultiplicity WindowDensity
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (Λ : Ω → Submodule ℤ (E n)) [∀ ω, DiscreteTopology (Λ ω)]
    [∀ ω, IsZLattice ℝ (Λ ω)] (e : OrthonormalBasis (Fin n) ℝ (E n))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ ω ∂μ, ZLattice.covolume (Λ ω) = 1)
    (b : ℝ → ℝ) (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), b z ^ n = 1 + z)
    (hm : ∀ᶠ z in 𝓝[>] (0 : ℝ), MeasurableSet {ω | full (Λ ω) (b z)})
    (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ),
      (∫ ω, (Nat.card (slice (Λ ω) e (b z)) : ℝ) ∂μ) =
        ballFactor n ^ n * (1 + z) ^ n *
          sliceDensity (flat n) (2 * Real.log (1 + z)) /
          (∏ j ∈ Finset.range (n - 1), (riemannZeta ((j : ℂ) + 2)).re))

include e hu hb hm hs

theorem probability :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), μ.real {ω | full (Λ ω) (b z)} =
      profile (weighted (flat n)) (edgeConstant n) z := by
  have ht : (0 : ℝ) < 2 / Real.sqrt 3 - 1 := by
    rw [sub_pos, lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  filter_upwards [self_mem_nhdsWithin, hb, hm, hs, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with z hz0 hz hme hI hlt
  have hsmall : b z ^ n < 2 / Real.sqrt 3 := by
    rw [hz]
    change z < 2 / Real.sqrt 3 - 1 at hlt
    linarith
  have hc : (2 ^ (n - 1) * n.factorial : ℝ) ≠ 0 := by positivity
  have hpos : 0 < z := hz0
  have hl : 0 < Real.log (1 + z) := Real.log_pos (by linarith)
  rw [← normalize_density _ hpos.le, ← density_eq (NeZero.pos n) (flat n) (flat_simplex n)
    (by positivity : 0 < 2 * Real.log (1 + z)), basisDen, mul_comm (2 ^ (n - 1) * n.factorial : ℝ), ← div_div, ← hI,
    WindowMultiplicity.integral Λ e hsmall μ hu hme, mul_div_cancel_right₀ _ hc]

theorem full_limit :
    Tendsto (fun z : ℝ => μ.real {ω | full (Λ ω) (b z)} / z ^ exponent n)
      (𝓝[>] 0) (𝓝 (edgeConstant n)) := by
  have := flat_probability (NeZero.pos n)
  have hw : ∀ᵐ w ∂weighted (flat n), simplex w :=
    (withDensity_absolutelyContinuous (flat n) _).ae_le (flat_simplex n)
  apply (profile_limit _ hw (edgeConstant n)).congr'
  filter_upwards [probability Λ e μ hu b hb hm hs] with z h
  rw [h]

theorem second_term :
    Tendsto (fun z : ℝ => (μ.real {ω | full (Λ ω) (b z)} / z ^ exponent n - edgeConstant n) / z)
      (𝓝[>] 0) (𝓝 (edgeConstant n * firstZ n)) := by
  have hn := NeZero.pos n
  have := flat_probability hn
  have hw : ∀ᵐ w ∂weighted (flat n), simplex w :=
    (withDensity_absolutelyContinuous (flat n) _).ae_le (flat_simplex n)
  apply (profile_slope _ hn hw (flat_moment hn) (edgeConstant n)).congr'
  filter_upwards [probability Λ e μ hu b hb hm hs] with z h
  rw [h]

omit e hu hb hm hs in
theorem firstZ_three : firstZ 3 = -41/36 := by norm_num [firstZ]

end GrossCrossings.Directional.WindowEdge
