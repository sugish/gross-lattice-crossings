import GrossCrossings.Directional.HaarUnfold
import GrossCrossings.Directional.WindowEdge
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The last minimum from unnormalized matrix volume

The matrix measure is right invariant. Its fundamental volume and its
mass on the column ball are separate inputs. No mean formula on the
space of lattices or measurability assumption on the full-rank event
is required. The zeta product divides out exactly once.
-/

noncomputable section

namespace GrossCrossings.Directional.HaarEdge

open MeasureTheory Filter WindowMultiplicity WindowDensity HaarUnfold
open scoped Topology ENNReal

def Z (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (n - 1), (riemannZeta ((j : ℂ) + 2)).re

theorem Z_pos (n : ℕ) : 0 < Z n := by
  apply Finset.prod_pos
  intro j _
  have h : 1 < (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  simpa only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_ofNat] using
    riemannZeta_re_pos_of_one_lt h

variable {n : ℕ} [MeasurableSpace (G n)] {μ : Measure (G n)} {D : Set (G n)}

def normalized (μ : Measure (G n)) (D : Set (G n)) : Measure (G n) :=
  (μ D)⁻¹ • μ.restrict D

theorem volume_bounds (hZ : μ.real D = Z n) : 0 < μ D ∧ μ D < ∞ := by
  apply ENNReal.toReal_pos_iff.mp
  change 0 < μ.real D
  rw [hZ]
  exact Z_pos n

theorem normalized_probability (hZ : μ.real D = Z n) :
    IsProbabilityMeasure (normalized μ D) := by
  obtain ⟨hp,hf⟩ := volume_bounds hZ
  rw [isProbabilityMeasure_iff,normalized,Measure.smul_apply,Measure.restrict_apply_univ,
    smul_eq_mul,ENNReal.inv_mul_cancel hp.ne' hf.ne]

theorem normalized_real (hZ : μ.real D = Z n) (A : Set (G n)) :
    (normalized μ D).real A = (μ.restrict D).real A / Z n := by
  rw [← hZ, normalized, Measure.real, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rfl

variable [BorelSpace (G n)] [μ.IsMulRightInvariant]

theorem normalized_average (hD : IsFundamentalDomain (Γ n).op D μ)
    (hZ : μ.real D = Z n) (b : ℝ) :
    (∫ g, (Nat.card (slice (lattice g) (axes n) b) : ℝ) ∂normalized μ D) =
      μ.real (short n b) / Z n := by
  rw [normalized, integral_smul_measure, slice_integral hD, smul_eq_mul,
    ENNReal.toReal_inv, ← hZ, div_eq_mul_inv, mul_comm]
  rfl

variable [NeZero n]

/-- Exact first-window probability, with b to the nth power as the
volume parameter. The unnormalized matrix mass does not include Z. -/
theorem probability_at (hD : IsFundamentalDomain (Γ n).op D μ)
    (hZ : μ.real D = Z n) {b : ℝ}
    (hlo : 1 < b ^ n) (hhi : b ^ n < 2 / Real.sqrt 3)
    (hball : μ.real (short n b) = ballFactor n ^ n * (b ^ n) ^ n *
      sliceDensity (flat n) (2 * Real.log (b ^ n))) :
    (μ.restrict D).real {g | full (lattice g) b} / Z n =
      profile (weighted (flat n)) (edgeConstant n) (b ^ n - 1) := by
  have : IsFiniteMeasure (μ.restrict D) :=
    isFiniteMeasure_restrict.mpr (volume_bounds hZ).2.ne
  have hc : (2 ^ (n - 1) * n.factorial : ℝ) ≠ 0 := by positivity
  have ht : 0 < 2 * Real.log (b ^ n) := mul_pos zero_lt_two (Real.log_pos hlo)
  rw [← normalize_density _ (sub_nonneg.mpr hlo.le), add_sub_cancel,
    ← density_eq (NeZero.pos n) (flat n) (flat_simplex n) ht, ← hball,
    full_mass hD hhi, basisDen, ← div_div, mul_div_cancel_right₀ _ hc]
  rfl

variable (hD : IsFundamentalDomain (Γ n).op D μ) (hZ : μ.real D = Z n)
    (b : ℝ → ℝ) (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), b z ^ n = 1 + z)
    (hball : ∀ᶠ z in 𝓝[>] (0 : ℝ), μ.real (short n (b z)) =
      ballFactor n ^ n * (b z ^ n) ^ n * sliceDensity (flat n) (2 * Real.log (b z ^ n)))

include hD hZ hb hball

private theorem inputs :
    (∀ᶠ z in 𝓝[>] (0 : ℝ), MeasurableSet {g : G n | full (lattice g) (b z)}) ∧
    (∀ᶠ z in 𝓝[>] (0 : ℝ),
      (∫ g, (Nat.card (slice (lattice g) (axes n) (b z)) : ℝ) ∂normalized μ D) =
        ballFactor n ^ n * (1 + z) ^ n * sliceDensity (flat n) (2 * Real.log (1 + z)) /
          Z n) := by
  constructor
  · have ht : (0 : ℝ) < 2 / Real.sqrt 3 - 1 := by
      rw [sub_pos, lt_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    filter_upwards [hb, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with z hz hlt
    apply measurable_full
    change z < 2 / Real.sqrt 3 - 1 at hlt
    linarith
  filter_upwards [hb,hball] with z hz hm
  rw [normalized_average hD hZ, hm, hz]

theorem probability :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), (μ.restrict D).real {g | full (lattice g) (b z)} / Z n =
      profile (weighted (flat n)) (edgeConstant n) z := by
  have := normalized_probability hZ
  obtain ⟨hm,hs⟩ := inputs hD hZ b hb hball
  simpa only [normalized_real hZ] using
    WindowEdge.probability lattice (axes n) (normalized μ D) (Eventually.of_forall covolume)
      b hb hm hs

theorem full_limit :
    Tendsto (fun z : ℝ => (μ.restrict D).real {g | full (lattice g) (b z)} / Z n /
      z ^ exponent n) (𝓝[>] 0) (𝓝 (edgeConstant n)) := by
  have := normalized_probability hZ
  obtain ⟨hm,hs⟩ := inputs hD hZ b hb hball
  simpa only [normalized_real hZ] using
    WindowEdge.full_limit lattice (axes n) (normalized μ D) (Eventually.of_forall covolume)
      b hb hm hs

theorem second_term :
    Tendsto (fun z : ℝ => ((μ.restrict D).real {g | full (lattice g) (b z)} / Z n /
      z ^ exponent n - edgeConstant n) / z) (𝓝[>] 0) (𝓝 (edgeConstant n * firstZ n)) := by
  have := normalized_probability hZ
  obtain ⟨hm,hs⟩ := inputs hD hZ b hb hball
  simpa only [normalized_real hZ] using
    WindowEdge.second_term lattice (axes n) (normalized μ D) (Eventually.of_forall covolume)
      b hb hm hs

end GrossCrossings.Directional.HaarEdge
