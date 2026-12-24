import GrossCrossings.Directional.HaarExpansion
import GrossCrossings.Directional.HaarClosedCard
import GrossCrossings.Directional.HaarFullBorel
import GrossCrossings.Directional.HaarNoShell
import GrossCrossings.Directional.HaarBounds

/-! # The closed upper endpoint of the full-rank probability formula

For each fixed radius the sphere is empty almost surely. Thus the open
window count applies after shrinking the ball separately for each lattice.
No common exceptional set for all radii is asserted.
-/
namespace GrossCrossings.Directional.HaarLaw
open MeasureTheory Filter WindowBasis WindowMultiplicity WindowDensity HaarUnfold
open HaarGroup (surfaceSL)
open scoped Topology ENNReal
noncomputable section
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {D : Set (G n)}

theorem no_shell (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ g ∂surfaceSL n, ∀ x ∈ lattice g, ‖x‖ ≠ b := by
  cases n with
  | zero => omega
  | succ m =>
    have : NeZero m := ⟨by omega⟩
    exact HaarNoShell.all m hb

variable (hD : IsFundamentalDomain (Γ n).op D (surfaceSL n))
include hD

theorem closed_mass (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b) (hi : b^n ≤ 2 / Real.sqrt 3) :
    (surfaceSL n).real (short n b) =
      ((surfaceSL n).restrict D).real {g | full (lattice g) b} *
        (2 ^ (n - 1) * n.factorial : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  have := HaarGroup.surfaceSL_right (NeZero.pos n)
  have : IsFiniteMeasure ((surfaceSL n).restrict D) :=
    isFiniteMeasure_restrict.mpr (HaarEdge.volume_bounds (volume hD)).2.ne
  have hs := (ae_restrict_of_ae (s := D) (no_shell hn hb))
  rw [← slice_integral hD, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator
    (HaarFullBorel.measurable_full n b)]
  apply integral_congr_ae
  filter_upwards [hs] with g hg
  rw [HaarClosedCard.card _ (axes n) (covolume g) hb hi hg]
  by_cases hf : full (lattice g) b <;> simp [Set.indicator, hf]

theorem closed_window (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b) (ha : 1 < b^n)
    (hi : b^n ≤ 2 / Real.sqrt 3) :
    (probability D).real {g | full (lattice g) b} =
      profile (weighted (flat n)) (edgeConstant n) (b^n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hc : (2 ^ (n - 1) * n.factorial : ℝ) ≠ 0 := by positivity
  have ht : 0 < 2 * Real.log (b^n) := mul_pos zero_lt_two (Real.log_pos ha)
  rw [probability, HaarEdge.normalized_real (volume hD),
    ← normalize_density _ (sub_nonneg.mpr ha.le), add_sub_cancel,
    ← density_eq (NeZero.pos n) (flat n) (flat_simplex n) ht,
    ← HaarAverage.short_mass (NeZero.pos n) hb ha,
    closed_mass hD hn hb hi, basisDen, ← div_div, mul_div_cancel_right₀ _ hc]
  rfl

theorem below (hn : 2 ≤ n) {b : ℝ} (hb : b ≤ 1) :
    (probability D).real {g | full (lattice g) b} = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hz : (probability D).real {g | full (lattice g) 1} = 0 := by
    have hu : (1:ℝ)^n ≤ 2 / Real.sqrt 3 := by
      rw [one_pow, le_div_iff₀ (by positivity : 0 < Real.sqrt 3), one_mul]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have h := closed_mass hD hn zero_lt_one hu
    rw [Measure.real, HaarAverage.short_zero hn (one_pow n).le, ENNReal.toReal_zero] at h
    have hh := (mul_eq_zero.mp h.symm).resolve_right (by positivity)
    rw [probability, HaarEdge.normalized_real (volume hD), hh, zero_div]
  have := isProbability hD
  apply le_antisymm _ measureReal_nonneg
  rw [← hz]
  refine measureReal_mono ?_
  rintro g ⟨v, hv, hli,hl⟩
  exact ⟨v,hv,hli,fun i => (hl i).trans hb⟩

theorem bounds (hn : 2 ≤ n) {b : ℝ} (hb : 0 < b) (ha : 1 < b^n)
    (hi : b^n ≤ 2 / Real.sqrt 3) :
    edgeConstant n * Real.log (b ^ n) ^ exponent n ≤
      (probability D).real {g | full (lattice g) b} ∧
    (probability D).real {g | full (lattice g) b} ≤
      edgeConstant n * Real.log (b ^ n) ^ exponent n *
        Real.exp (((n : ℝ) - 1) * Real.log (b ^ n)) := by
  rw [closed_window hD hn hb ha hi]
  exact HaarBounds.bounds hn ha

theorem log_expansion (hn : 2 ≤ n) :
    (fun s : ℝ => F D (Real.exp s - 1) / (edgeConstant n * s ^ exponent n) -
      (1 + s * firstCorrection n)) =O[𝓝[>] 0] (fun s : ℝ => s ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  have ht : Tendsto (fun s : ℝ => Real.exp s - 1) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := (Real.continuous_exp.continuousAt (x := 0)).tendsto.sub_const 1
      simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  refine (HaarBounds.taylor_error hn).congr' ?_ EventuallyEq.rfl
  filter_upwards [ht.eventually (eventually_eq hD)] with s hs
  rw [hs]
end
end GrossCrossings.Directional.HaarLaw
