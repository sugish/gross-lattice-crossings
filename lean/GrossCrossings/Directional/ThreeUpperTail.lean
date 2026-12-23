import GrossCrossings.Directional.ThreeCuspTail
import GrossCrossings.Directional.ThreeSobolevSum

/-!
# Upper bounds from a dominating plane count

An upper bound does not require the plane of the successive minima to
be unique, or its product to be minimal among the counted planes. A
realization by any one label and the rectangular intensity suffice.
The actual length pair only needs a product cap, supplied for example
by the three-minima product inequality.
-/

namespace GrossCrossings.Directional.ThreeUpperTail

open Real MeasureTheory ThreeCuspProduct ThreeCuspTail ThreeHeightMoment ThreeSobolevSum
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s t w h : Ω → ℝ} {C Z A H : ℝ} {ν : Measure Point}

/-- The strict hyperbolic cut only needs domination on the capped strip.
No lower mass estimate or equality on a single-plane region is used. -/
theorem upper_of_domination (hν : PlaneBoxes ν Z) (hZ : 0 < Z)
    (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω)
    (hcap : ∀ᵐ ω ∂μ, productSq (s ω) (t ω) ≤ C)
    (hdom : μ.map (coords s t) ≤ ν)
    (hC : 1 ≤ C) (hH : 1 ≤ H) :
    μ.real {ω | H < cuspHeight (s ω) (t ω)} - (1 + 2 * log H) / (Z * H ^ 2) ≤
      log C / (Z * H ^ 2) := by
  have hH' := zero_lt_one.trans_le hH
  have hu : 0 < (H⁻¹)^2 := by positivity
  have hup := hdom (strictRegion ((H⁻¹)^2) C)
  rw [Measure.map_apply (coords_measurable hs ht) (strict_measurable _ _),
    hν.strict_measure hZ hu (zero_lt_one.trans_le hC)] at hup
  have hh : μ {ω | H < cuspHeight (s ω) (t ω)} ≤
      ENNReal.ofReal (area ((H⁻¹)^2) C / Z) := by
    refine le_trans (measure_mono_ae ?_) hup
    filter_upwards [hord, hcap] with ω hω hc hm
    exact (mem_strictRegion_iff hω.1 hω.2 hH').mpr ⟨hc, hm⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  have ha : 0 ≤ area ((H⁻¹)^2) C / Z := div_nonneg ENNReal.toReal_nonneg hZ.le
  rw [ENNReal.toReal_ofReal ha, area_at_height hH hC] at h
  apply sub_le_iff_le_add.mpr
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

variable {ι : Type*} [Countable ι] {P : ι → Ω → Point}

/-- A countable realization by a plane, without any comparison between
the different labels, gives the upper tail used in the second moment. -/
theorem tail_of_planes (hZ : 0 < Z)
    (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω ∧ t ω ≤ w ω)
    (hprod : ∀ᵐ ω ∂μ, s ω * t ω * w ω ≤ 6 / π)
    (hP : ∀ i, Measurable (P i))
    (hrep : ∀ᵐ ω ∂μ, ∃ i, P i ω = coords s t ω)
    (hmean : ∀ v y : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ y →
      (∫⁻ ω, hits P (rect (v^2) (y^2)) ω ∂μ) = ENNReal.ofReal (ThreeUniformBox.mass v y Z)) :
    Tail μ (fun ω => cuspHeight (s ω) (t ω)) ((2 + log minkowskiCap) / Z) := by
  have hν : PlaneBoxes (intensity μ P) Z := by
    intro v y hv hv' hy
    rw [intensity_apply hP (rect_measurable _ _), hmean v y hv hv' hy]
  have ho := hord.mono (fun _ h => And.intro h.1 h.2.1)
  have hcap : ∀ᵐ ω ∂μ, productSq (s ω) (t ω) ≤ minkowskiCap := by
    filter_upwards [hord, hprod] with ω h hω
    exact cap_of_product h.1 h.2.1 h.2.2 hω
  apply tail_of_product one_le_cap hZ
  intro T hT
  exact upper_of_domination hν hZ hs ht ho hcap (realized_le_intensity hP hs ht hrep)
    one_le_cap hT

variable [IsProbabilityMeasure μ] {d : ℕ}

variable (hZ : 0 < Z)
    (hs : Measurable s) (ht : Measurable t)
    (hord : ∀ᵐ ω ∂μ, 0 < s ω ∧ s ω ≤ t ω ∧ t ω ≤ w ω)
    (hprod : ∀ᵐ ω ∂μ, s ω * t ω * w ω ≤ 6 / π)
    (hP : ∀ i, Measurable (P i))
    (hrep : ∀ᵐ ω ∂μ, ∃ i, P i ω = coords s t ω)
    (hmean : ∀ v y : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ y →
      (∫⁻ ω, hits P (rect (v^2) (y^2)) ω ∂μ) = ENNReal.ofReal (ThreeUniformBox.mass v y Z))
    (hh : Measurable h) (hA : 0 ≤ A) (hp : ∀ ω, 0 ≤ h ω)
    (hb : ∀ ω, h ω ≤ A * cuspHeight (s ω) (t ω))
    (hd : 1 ≤ d) (hH : 2 ≤ H)

include hZ hs ht hord hprod hP hrep hmean hh hA hp hb hd hH

/-- The truncated moment, including d = 1, uses only the upper direction
of the plane-count comparison. -/
theorem moment_of_planes :
    √(∫ ω in {ω | cuspHeight (s ω) (t ω) ≤ 2 * H}, h ω ^ (2 * d) ∂μ) ≤
      (4 * A * √(1 + (2 + log minkowskiCap) / Z) / log 2 * (2 * A) ^ (d - 1)) *
        H ^ (d - 1) * log (2 * H) := by
  have hD : Measurable (fun ω => cuspHeight (s ω) (t ω)) := ((hs.pow_const 2).mul ht).inv
  have hC : 0 ≤ (2 + log minkowskiCap) / Z :=
    div_nonneg (add_nonneg (by norm_num) (log_nonneg one_le_cap)) hZ.le
  exact moment_le hD hh hA hp hb hC (tail_of_planes hZ hs ht hord hprod hP hrep hmean) hd hH

/-- The weighted Sobolev estimate with the same weakened assumptions.
The derivative estimates are pointwise inputs on the stated support. -/
theorem sobolev_of_planes {J : Type*} {I : Finset J} {F : J → Ω → ℝ} {B K δ : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hf : Controlled I (fun ω => cuspHeight (s ω) (t ω)) H B K δ d F) :
    sobolev μ h d I F ≤ B *
      (normConstant I d A ((2 + log minkowskiCap) / Z) K *
        (δ ^ d)⁻¹ * H ^ (d - 1) * log (2 * H)) := by
  have hD : Measurable (fun ω => cuspHeight (s ω) (t ω)) := ((hs.pow_const 2).mul ht).inv
  have hC : 0 ≤ (2 + log minkowskiCap) / Z :=
    div_nonneg (add_nonneg (by norm_num) (log_nonneg one_le_cap)) hZ.le
  exact norm_le hD hh hA hp hb hC (tail_of_planes hZ hs ht hord hprod hP hrep hmean) hd hH
    hB hK hδ hf.meas hf.vanishes hf.bound

end

end GrossCrossings.Directional.ThreeUpperTail
