import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-!
# Integrals over the rescaled determinant section

After the scalar level equation is solved, write ρ = √h and s = s_h/n.
The inequalities of the positive weights have right side s. Those
of the necessary zero weights have right side ρ * (s - c). This file
proves the limiting integral given the scalar limits and null boundaries.
It also proves exact halving of an even Haar integral by one contact.
-/

namespace GrossCrossings.Directional.SimultaneousSlice

open Filter Topology MeasureTheory Set
noncomputable section

variable {X ι κ : Type*}

def region (a : ι → X → ℝ) (b c : κ → X → ℝ) (s : X → ℝ) (ρ : ℝ) : Set X :=
  {x | (∀ i, a i x ≤ s x) ∧ (∀ j, b j x ≤ ρ * (s x - c j x))}

private theorem stable_le {f : ℝ → ℝ} {a u : ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 u)) (hne : a ≠ u) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), a ≤ f ρ ↔ a ≤ u := by
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with ρ hρ
    exact iff_of_true (le_of_lt hρ) h.le
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with ρ hρ
    exact iff_of_false (not_le.mpr hρ) (not_le.mpr h)

variable [Finite ι] [Finite κ]
variable {a : ι → X → ℝ} {b c : κ → X → ℝ} {s : ℝ → X → ℝ} {u : X → ℝ}

/-- Off the finite list of walls, all constraints eventually agree with their limits. -/
theorem stable_region {x : X} (hs : Tendsto (fun ρ => s ρ x) (𝓝[>] 0) (𝓝 (u x)))
    (ha : ∀ i, a i x ≠ u x) (hb : ∀ j, b j x ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), x ∈ region a b c (s ρ) ρ ↔ x ∈ region a b c u 0 := by
  have hzero : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, a i x ≤ s ρ x ↔ a i x ≤ u x :=
    eventually_all.mpr fun i => stable_le hs (ha i)
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j, b j x ≤ ρ * (s ρ x - c j x) ↔ b j x ≤ 0 := by
    refine eventually_all.mpr fun j => stable_le ?_ (hb j)
    simpa using hzero.mul (hs.sub_const (c j x))
  filter_upwards [h1, h2] with ρ hρ hρ'
  simp only [region, mem_ofPred_eq, zero_mul]
  exact and_congr (forall_congr' hρ) (forall_congr' hρ')

variable [MeasurableSpace X]

theorem measurable_region {u : X → ℝ} (ρ : ℝ) (ha : ∀ i, Measurable (a i))
    (hb : ∀ j, Measurable (b j)) (hc : ∀ j, Measurable (c j)) (hu : Measurable u) :
    MeasurableSet (region a b c u ρ) := by
  simp only [region, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le (ha i) hu).inter
    (MeasurableSet.iInter fun j => measurableSet_le (hb j)
      (measurable_const.mul (hu.sub (hc j))))

/-- Limit on a bounded box with a uniformly bounded Jacobian. -/
theorem slice_limit {μ : Measure X} [IsFiniteMeasure μ]
    (ha : ∀ i, Measurable (a i)) (hb : ∀ j, Measurable (b j)) (hc : ∀ j, Measurable (c j))
    {J : ℝ → X → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Measurable (s ρ) ∧ Measurable (J ρ) ∧
      ∀ᵐ x ∂μ, ‖J ρ x‖ ≤ K)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun ρ => s ρ x) (𝓝[>] 0) (𝓝 (u x)) ∧
      Tendsto (fun ρ => J ρ x) (𝓝[>] 0) (𝓝 1) ∧
      (∀ i, a i x ≠ u x) ∧ (∀ j, b j x ≠ 0)) :
    Tendsto (fun ρ => ∫ x, (region a b c (s ρ) ρ).indicator (J ρ) x ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, (region a b c u 0).indicator (fun _ => (1:ℝ)) x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => K)
  · filter_upwards [hbound] with ρ hρ
    exact (hρ.2.1.indicator (measurable_region ρ ha hb hc hρ.1)).aestronglyMeasurable
  · filter_upwards [hbound] with ρ hρ
    filter_upwards [hρ.2.2] with x hx
    by_cases h : x ∈ region a b c (s ρ) ρ
    · simpa only [indicator_of_mem h] using hx
    · simpa only [indicator_of_notMem h, norm_zero] using hK
  · exact integrable_const _
  · filter_upwards [hlim] with x hx
    have hs := stable_region (c := c) hx.1 hx.2.2.1 hx.2.2.2
    by_cases h : x ∈ region a b c u 0
    · rw [indicator_of_mem h]
      refine hx.2.1.congr' ?_
      filter_upwards [hs] with ρ hρ
      exact (indicator_of_mem (hρ.mpr h) _).symm
    · rw [indicator_of_notMem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs] with ρ hρ
      exact (indicator_of_notMem (hρ.not.mpr h) _).symm

/-- A single necessary zero weight halves the limiting radial integral. -/
theorem halfspace_even {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {L : E →L[ℝ] ℝ} (hL : L ≠ 0)
    {g : E → ℝ} (hg : Integrable g μ) (heven : ∀ v, g (-v) = g v) :
    (∫ v, ({w | L w ≤ 0} : Set E).indicator g v ∂μ) = (∫ v, g v ∂μ) / 2 := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let _ : Measure.IsNegInvariant μ := Measure.IsAddHaarMeasure.isNegInvariant_of_regular μ
  let s := {w | L w ≤ 0}
  have hs : MeasurableSet s := measurableSet_le L.continuous.measurable measurable_const
  have hker : LinearMap.ker L.toLinearMap ≠ ⊤ := by
    intro h
    apply hL
    ext v
    have hmem : v ∈ LinearMap.ker L.toLinearMap := h.symm ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp hmem
  have hne : ∀ᵐ v ∂μ, L v ≠ 0 := by
    apply ae_iff.mpr
    simp only [not_not]
    exact Measure.addHaar_submodule μ _ hker
  have heq : (fun v => s.indicator g v + s.indicator g (-v)) =ᵐ[μ] g := by
    filter_upwards [hne] with v hv
    rcases lt_or_gt_of_ne hv with h | h
    · have hm : v ∈ s := h.le
      have hn : -v ∉ s := by simp [s, not_le, h]
      simp [hm, hn]
    · have hn : v ∉ s := not_le.mpr h
      have hm : -v ∈ s := by simp [s, h.le]
      simp [hm, hn, heven]
  have hi := hg.indicator hs
  have hh := integral_congr_ae heq
  rw [integral_add hi hi.comp_neg, integral_neg_eq_self] at hh
  change (∫ v, s.indicator g v ∂μ) = _
  linarith

end
end GrossCrossings.Directional.SimultaneousSlice
