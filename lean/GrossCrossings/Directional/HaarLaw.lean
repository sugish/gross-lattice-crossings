import GrossCrossings.Directional.HaarAverage
import GrossCrossings.Directional.HaarNormalization
import GrossCrossings.Directional.HaarStationary
import GrossCrossings.Directional.HaarOrbit

/-! # The normalized Haar mean and the first full-rank window

Choose any fundamental domain for right integral changes of basis.
Its volume is a theorem. No input about the mean, density, or a
limiting distribution on arithmetic samples is used.
-/
namespace GrossCrossings.Directional.HaarLaw
open MeasureTheory Filter WindowBasis WindowMultiplicity WindowDensity HaarUnfold
open HaarGroup (surfaceSL)
open scoped Topology ENNReal
noncomputable section

variable {n : ℕ} [NeZero n] [MeasurableSpace (G n)] [BorelSpace (G n)]
    {D D' : Set (G n)}

def probability (D : Set (G n)) := HaarEdge.normalized (surfaceSL n) D

def radius (n : ℕ) (z : ℝ) := (1 + z) ^ (n : ℝ)⁻¹

def F (D : Set (G n)) (z : ℝ) :=
  (probability D).real {g | full (lattice g) (radius n z)}

omit [NeZero n] [MeasurableSpace (G n)] [BorelSpace (G n)] in
theorem radius_pos {z : ℝ} (hz : 0 < z) : 0 < radius n z :=
  Real.rpow_pos_of_pos (by positivity) _

omit [MeasurableSpace (G n)] [BorelSpace (G n)] in
theorem radius_pow {z : ℝ} (hz : 0 < z) : radius n z ^ n = 1 + z :=
  Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne n)

variable (hD : IsFundamentalDomain (Γ n).op D (surfaceSL n))
include hD

theorem volume : (surfaceSL n).real D = HaarEdge.Z n :=
  HaarNormalization.volume_real (NeZero.pos n) hD

theorem isProbability : IsProbabilityMeasure (probability D) :=
  HaarEdge.normalized_probability (volume hD)

theorem independent (hD' : IsFundamentalDomain (Γ n).op D' (surfaceSL n))
    (f : Submodule ℤ (E n) → ℝ≥0∞) :
    (∫⁻ g, f (lattice g) ∂probability D) = ∫⁻ g, f (lattice g) ∂probability D' := by
  have := HaarGroup.surfaceSL_right (NeZero.pos n)
  rw [probability, probability, HaarEdge.normalized, HaarEdge.normalized,
    lintegral_smul_measure, lintegral_smul_measure,
    HaarNormalization.mass (NeZero.pos n) hD, HaarNormalization.mass (NeZero.pos n) hD']
  exact congrArg (_ • ·) (HaarStationary.independent hD hD' (f := fun g => f (lattice g))
    fun g γ => congrArg f (lattice_mul g γ).symm)

theorem invariant (a : G n) (f : Submodule ℤ (E n) → ℝ≥0∞) :
    (∫⁻ g, f (lattice (a * g)) ∂probability D) = ∫⁻ g, f (lattice g) ∂probability D := by
  have := HaarGroup.surfaceSL_right (NeZero.pos n)
  have := HaarGroup.surfaceSL_left (NeZero.pos n)
  rw [probability, HaarEdge.normalized, lintegral_smul_measure, lintegral_smul_measure]
  exact congrArg (_ • ·) (HaarStationary.left hD (f := fun g => f (lattice g))
    (fun g γ => congrArg f (lattice_mul g γ).symm) a)

theorem mean {b : ℝ} (hb : 0 < b) (ha : 1 < b^n) :
    (∫ g, (Nat.card (slice (lattice g) (axes n) b) : ℝ) ∂probability D) =
      ballFactor n ^ n * (b^n)^n * sliceDensity (flat n) (2 * Real.log (b^n)) /
        HaarEdge.Z n := by
  have := HaarGroup.surfaceSL_right (NeZero.pos n)
  rw [probability, HaarEdge.normalized_average hD (volume hD),
    HaarAverage.short_mass (NeZero.pos n) hb ha]

theorem at_radius {b : ℝ} (hb : 0 < b) (ha : 1 < b^n) (hu : b^n < 2 / Real.sqrt 3) :
    (probability D).real {g | full (lattice g) b} =
      profile (weighted (flat n)) (edgeConstant n) (b^n - 1) := by
  rw [probability, HaarEdge.normalized_real (volume hD)]
  exact HaarAverage.probability_at hD (volume hD) hb ha hu

theorem profile_eq {z : ℝ} (hz : 0 < z) (hu : 1 + z < 2 / Real.sqrt 3) :
    F D z = profile (weighted (flat n)) (edgeConstant n) z := by
  have he := radius_pow (n := n) hz
  have ha : 1 < radius n z ^ n := by rw [he]; linarith
  unfold F
  rw [at_radius hD (radius_pos hz) ha (he.symm ▸ hu), he, add_sub_cancel_left]

theorem eventually_eq :
    ∀ᶠ z in 𝓝[>] (0:ℝ), F D z = profile (weighted (flat n)) (edgeConstant n) z := by
  have hr : 1 < 2 / Real.sqrt 3 := by
    rw [one_lt_div (by positivity : 0 < Real.sqrt 3)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h : ∀ᶠ z : ℝ in 𝓝[>] 0, z < 2 / Real.sqrt 3 - 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr hr))
  filter_upwards [self_mem_nhdsWithin, h] with z hz hu
  exact profile_eq hD hz (by linarith)

theorem full_limit :
    Tendsto (fun z : ℝ => F D z / z ^ exponent n) (𝓝[>] 0) (𝓝 (edgeConstant n)) := by
  have hh : ∀ᶠ z in 𝓝[>] (0:ℝ), radius n z ^ n = 1 + z :=
    by filter_upwards [self_mem_nhdsWithin] with z hz using radius_pow hz
  have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < radius n z :=
    by filter_upwards [self_mem_nhdsWithin] with z hz using radius_pos hz
  simp only [F, probability, HaarEdge.normalized_real (volume hD)]
  exact HaarAverage.full_limit hD (volume hD) (radius n) hh hp

theorem second_term :
    Tendsto (fun z : ℝ => (F D z / z ^ exponent n - edgeConstant n) / z)
      (𝓝[>] 0) (𝓝 (edgeConstant n * firstZ n)) := by
  have hh : ∀ᶠ z in 𝓝[>] (0:ℝ), radius n z ^ n = 1 + z :=
    by filter_upwards [self_mem_nhdsWithin] with z hz using radius_pow hz
  have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < radius n z :=
    by filter_upwards [self_mem_nhdsWithin] with z hz using radius_pos hz
  simp only [F, probability, HaarEdge.normalized_real (volume hD)]
  exact HaarAverage.second_term hD (volume hD) (radius n) hh hp

end
end GrossCrossings.Directional.HaarLaw
