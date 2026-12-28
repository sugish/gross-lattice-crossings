import GrossCrossings.Directional.TriangleOnsetKernel
import GrossCrossings.Directional.TriangleOnsetCube
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The explicit leading term in normalized deficit coordinates -/

noncomputable section

namespace GrossCrossings.Directional.TriangleOnset

open MeasureTheory Set Filter
open scoped Topology

/-- The dimensionless integral, for deficit parameter `d`. -/
def normalized (d : ℝ) :=
  triple 1 (fun x y z => kernel d (shape x y z))

theorem normalized_bounds {d : ℝ} (hd : 0 < d) (hu : d < 1/4) :
    1 / (24*(2/3+d)^3) ≤ normalized d / d^4 ∧
    normalized d / d^4 ≤ 1 / (24*(2/3-d)^3*(1-d)^2) := by
  have hc : Continuous (uncurried (fun x y z => kernel d (shape x y z))) :=
    (kernel_continuous (d:=d) (by linarith)).comp
      (show Continuous (fun p : ℝ × ℝ × ℝ => shape p.1 p.2.1 p.2.2) by unfold shape; fun_prop)
  have hl := triple_mono (ramp_continuous d (2/3+d)) hc
    (fun _ hx _ hy _ hz => (squeezed hd hu hx hy hz).1)
  have hh := triple_mono (g := fun x y z => ramp d (2/3-d) x y z / (1-d)^2)
    hc ((ramp_continuous d (2/3-d)).div_const _)
    (fun _ hx _ hy _ hz => (squeezed hd hu hx hy hz).2)
  rw [ramp_mass (by linarith) hd.le (by linarith)] at hl
  rw [triple_div, ramp_mass (by linarith) hd.le (by linarith)] at hh
  unfold normalized
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · rw [show 1 / (24*(2/3+d)^3) * d^4 = d^4 / (24*(2/3+d)^3) by ring]
    exact hl
  · rw [show 1 / (24*(2/3-d)^3*(1-d)^2) * d^4 =
        d^4 / (24*(2/3-d)^3) / (1-d)^2 by
          have hm : 0 < 2/3-d := by linarith
          have ho : 0 < 1-d := by linarith
          field_simp]
    exact hh

theorem normalized_limit :
    Tendsto (fun d : ℝ => normalized d / d^4) (𝓝[>] 0) (𝓝 (9/64)) := by
  have hl : Tendsto (fun d : ℝ => 1 / (24*(2/3+d)^3)) (𝓝[>] 0) (𝓝 (9/64)) := by
    have hc : ContinuousAt (fun d : ℝ => 1 / (24*(2/3+d)^3)) 0 := by
      fun_prop (disch := norm_num)
    convert tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) hc.tendsto using 2
    norm_num
  have hu : Tendsto (fun d : ℝ => 1 / (24*(2/3-d)^3*(1-d)^2))
      (𝓝[>] 0) (𝓝 (9/64)) := by
    have hc : ContinuousAt (fun d : ℝ => 1 / (24*(2/3-d)^3*(1-d)^2)) 0 := by
      fun_prop (disch := norm_num)
    convert tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) hc.tendsto using 2
    norm_num
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1/4 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with d hd hu
    exact ⟨hd,hu⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (h.mono (fun _ h' => (normalized_bounds h'.1 h'.2).1))
    (h.mono (fun _ h' => (normalized_bounds h'.1 h'.2).2))

def deficit (t : ℝ) := 1 - Real.exp (-2*t)

theorem deficit_pos {t : ℝ} (ht : 0 < t) : 0 < deficit t :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem deficit_tendsto : Tendsto deficit (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous deficit := by unfold deficit; fun_prop
    simpa [deficit] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0) (hc.tendsto 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact deficit_pos ht

theorem deficit_slope : Tendsto (fun t => deficit t / t) (𝓝[>] 0) (𝓝 2) := by
  have hd : HasDerivAt deficit 2 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).const_mul (-2)).exp).const_sub 1
    unfold deficit
    simpa using h
  have he := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hsub : Ioi (0:ℝ) ⊆ {(0:ℝ)}ᶜ := fun _ hx => (show (0:ℝ) < _ from hx).ne'
  simpa only [zero_add, smul_eq_mul, show deficit 0 = 0 by simp [deficit], sub_zero,
    div_eq_mul_inv, mul_comm] using he.mono_left (nhdsWithin_mono (0:ℝ) hsub)

theorem scaled_limit :
    Tendsto (fun t => normalized (deficit t) / t^4) (𝓝[>] 0) (𝓝 (9/4)) := by
  have h := (normalized_limit.comp deficit_tendsto).mul (deficit_slope.pow 4)
  rw [show (9:ℝ)/4 = 9/64 * 2^4 by norm_num]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hd := deficit_pos ht
  simp only [Function.comp_apply]
  field_simp

end GrossCrossings.Directional.TriangleOnset

end
