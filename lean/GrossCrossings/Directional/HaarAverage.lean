import GrossCrossings.Directional.HaarDensity
import GrossCrossings.Directional.HaarBelow
import GrossCrossings.Directional.HaarDomain
import GrossCrossings.Directional.HaarEdge
import GrossCrossings.Directional.HaarGroupCone

/-! # The oriented-frame mean for the cone Haar measure

The mean is first proved for the unnormalized Haar measure on an actual
fundamental domain. The probability statements isolate the single
arithmetic normalization of that domain.
-/
namespace GrossCrossings.Directional.HaarAverage
open MeasureTheory Set Filter WindowBasis WindowDensity WindowMultiplicity HaarUnfold
open HaarGroup (surfaceSL)
open scoped Topology ENNReal

noncomputable section
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {D : Set (G n)}

theorem domain (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] :
    ∃ D : Set (G n), MeasurableSet D ∧ IsFundamentalDomain (Γ n).op D (surfaceSL n) := by
  obtain ⟨D,hm,h⟩ := HaarDomain.exists_domain n
  exact ⟨D,hm,h _⟩

theorem short_mass (hn : 0 < n) {b : ℝ} (hb : 0 < b) (ha : 1 < b^n) :
    (surfaceSL n).real (short n b) =
      ballFactor n ^ n * (b^n)^n * sliceDensity (flat n) (2 * Real.log (b^n)) :=
  (congrArg ENNReal.toReal (HaarGroup.surfaceSL_preimage hn
    (HaarCompare.columns n (E n) b))).trans (HaarDensity.section_mass (axes n) hn hb ha)

theorem short_zero (hn : 2 ≤ n) {b : ℝ} (hb : b^n ≤ 1) :
    surfaceSL n (short n b) = 0 :=
  (HaarGroup.surfaceSL_preimage (by omega : 0 < n)
    (HaarCompare.columns n (E n) b)).trans (HaarBelow.at_or_below (axes n) hn hb)

theorem short_finite (hn : 0 < n) (b : ℝ) : surfaceSL n (short n b) < ∞ := by
  refine lt_of_eq_of_lt (HaarGroup.surfaceSL_preimage hn (HaarCompare.columns n (E n) b)) ?_
  exact HaarCone.surface_columns_lt_top (axes n) b

variable (hD : IsFundamentalDomain (Γ n).op D (surfaceSL n))
include hD

/-- No primitive-frame theorem or covolume evaluation is assumed. -/
theorem integral (hn : 0 < n) {b : ℝ} (hb : 0 < b) (ha : 1 < b^n) :
    (∫⁻ g in D, (Nat.card (slice (lattice g) (axes n) b) : ℝ≥0∞) ∂surfaceSL n) =
      ENNReal.ofReal (ballFactor n ^ n * (b^n)^n * sliceDensity (flat n) (2 * Real.log (b^n))) := by
  have := HaarGroup.surfaceSL_right hn
  rw [slice_lintegral hD, ← short_mass hn hb ha, Measure.real,
    ENNReal.ofReal_toReal (short_finite hn b).ne]

theorem integral_zero (hn : 2 ≤ n) {b : ℝ} (hb : b^n ≤ 1) :
    (∫⁻ g in D, (Nat.card (slice (lattice g) (axes n) b) : ℝ≥0∞) ∂surfaceSL n) = 0 := by
  have := HaarGroup.surfaceSL_right (by omega : 0 < n)
  rw [slice_lintegral hD, short_zero hn hb]

variable [NeZero n] (hZ : (surfaceSL n).real D = HaarEdge.Z n)
include hZ

theorem probability_at {b : ℝ} (hb : 0 < b) (ha : 1 < b^n) (hu : b^n < 2 / Real.sqrt 3) :
    ((surfaceSL n).restrict D).real {g | full (lattice g) b} / HaarEdge.Z n =
      profile (weighted (flat n)) (edgeConstant n) (b^n - 1) := by
  have := HaarGroup.surfaceSL_right (NeZero.pos n)
  exact HaarEdge.probability_at hD hZ ha hu (short_mass (NeZero.pos n) hb ha)

variable (b : ℝ → ℝ) (hb : ∀ᶠ z in 𝓝[>] (0:ℝ), b z ^ n = 1 + z)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < b z)
include hb hp

theorem full_limit :
    Tendsto (fun z : ℝ => ((surfaceSL n).restrict D).real {g | full (lattice g) (b z)} /
      HaarEdge.Z n / z ^ exponent n) (𝓝[>] 0) (𝓝 (edgeConstant n)) := by
  have := HaarGroup.surfaceSL_right (NeZero.pos n)
  apply HaarEdge.full_limit hD hZ b hb
  filter_upwards [hb,hp,self_mem_nhdsWithin] with z hz hpos h
  exact short_mass (NeZero.pos n) hpos (hz.symm ▸ lt_add_of_pos_right 1 (mem_Ioi.mp h))

theorem second_term :
    Tendsto (fun z : ℝ => (((surfaceSL n).restrict D).real {g | full (lattice g) (b z)} /
      HaarEdge.Z n / z ^ exponent n - edgeConstant n) / z)
      (𝓝[>] 0) (𝓝 (edgeConstant n * firstZ n)) := by
  have := HaarGroup.surfaceSL_right (NeZero.pos n)
  apply HaarEdge.second_term hD hZ b hb
  filter_upwards [hb,hp,self_mem_nhdsWithin] with z hz hpos h
  exact short_mass (NeZero.pos n) hpos (hz.symm ▸ lt_add_of_pos_right 1 (mem_Ioi.mp h))

end
end GrossCrossings.Directional.HaarAverage
