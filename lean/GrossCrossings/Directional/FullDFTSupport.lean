import GrossCrossings.Directional.FullDFTRect

/-!
# Choosing finite supports for a single smooth test

For all sufficiently large scales the same box contains the support
at every parity. This box concerns the original values only.
-/

noncomputable section

namespace GrossCrossings.Directional.FullDFT

open Finset Filter PartnerSieve

variable {φ : Plane → ℝ} {K U : ℝ}

/-- Any fixed compact support can be enclosed in a box scaled by U. -/
theorem sample_support (hf : ∀ x : Plane, K < ‖x‖ → φ x = 0)
    (hU : 0 < U) (ρ : Parity) (v : Vec) (hv : v ∉ box (K*U)) :
    sample φ ρ U v = 0 := by
  have hh : K * U < height v := not_le.mp (mt (mem_box _ _).mpr hv)
  have hz := hf (point U v) (by rw [point_norm hU]; exact (lt_div_iff₀ hU).mpr hh)
  simp [sample,hz]

theorem support_exists (hc : HasCompactSupport φ) :
    ∃ (K : ℝ) (V : ℝ → Finset Vec), 0 < K ∧ ∀ᶠ R in atTop,
      (∀ ρ : Parity, ∀ v ∉ V R, sample φ ρ (width R) v = 0) ∧
      (∀ v ∈ V R, height v ≤ K * width R) ∧
      ((V R).card : ℝ) ≤ (2*K+1)^2 * width R ^ 2 := by
  obtain ⟨K,hK,hf⟩ := test_radius hc
  refine ⟨K, fun R => box (K*width R),hK,?_⟩
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ) < 4/7 by norm_num)).eventually
    (eventually_ge_atTop 1)] with R hr
  exact ⟨sample_support hf (zero_lt_one.trans_le hr), fun _ hv => (mem_box _ _).mp hv,
    box_card hK.le hr⟩

theorem sample_bounded (hc : HasCompactSupport φ) (hs : Continuous φ)
    (hp : ∀ x, 0 ≤ φ x) :
    ∃ A : ℝ, 0 < A ∧ ∀ ρ U v, 0 ≤ sample φ ρ U v ∧ sample φ ρ U v ≤ A := by
  obtain ⟨A,hA,ha⟩ := uniform_test hc hs
  refine ⟨A,hA,fun ρ U v => ?_⟩
  unfold sample
  split
  · exact ⟨hp _,(le_abs_self _).trans (ha _)⟩
  · exact ⟨le_rfl,hA.le⟩

end GrossCrossings.Directional.FullDFT
