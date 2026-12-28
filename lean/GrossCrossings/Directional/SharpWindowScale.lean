import GrossCrossings.Directional.SharpWindowBox
import GrossCrossings.Directional.PartnerScaleLimit

/-!
# From fixed smooth discrepancy bounds to the arithmetic sharp window

The input consists of a lower bound on the smooth main term and an
upper bound on the smooth discrepancy for every fixed test. Constants
and the subpower loss may depend on that test. The comparison uses
the real scale R, allowing the grid family itself to have arbitrary
indices and allowing different grids with the same R.
-/

namespace GrossCrossings.Directional.SharpWindow.Grid

open Filter Finset PartnerScale
open scoped Topology
noncomputable section

variable {α : Type*} {𝓕 : Filter α} {a b η : ℝ}

theorem smoothError_nonneg (G : Grid) (f : ℝ → ℝ) : 0 ≤ G.smoothError f :=
  sum_nonneg fun i hi => mul_nonneg (G.W_nonneg i hi) (abs_nonneg _)

private theorem abs_subpower {F : ℝ → ℝ} (hf : Subpower F) :
    Subpower (fun R => |F R|) := by
  intro ε hε
  have hu := (hf ε hε).abs
  rw [abs_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hR _)]

private theorem loss_pos (η : ℝ) {R : ℝ} (hR : 0 < R) : 0 < loss η R := by
  rw [loss_eq η hR]
  positivity

variable (G : α → Grid)

/-- The two fixed-test estimates, in the unit reference scales. The
actual X and h need not equal their reference powers. -/
def DenseBounds (η : ℝ) (𝓕 : Filter α) : Prop :=
  ∀ f : ℝ → ℝ, Good f →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ F : ℝ → ℝ, Subpower F ∧
    ∀ᶠ y in 𝓕, 1 ≤ Q η (G y).R →
      (G y).smoothError f ≤ C * F (G y).R * mainScale η (G y).R * loss η (G y).R ∧
      c * mainScale η (G y).R ≤ Real.log (G y).R ^ 4 * (G y).smoothMass f

theorem smooth_of_denseBounds (hη : 1 / 7 < η)
    (hR : Tendsto (fun y => (G y).R) 𝓕 atTop)
    (hb : DenseBounds G η 𝓕) : Smooth G 𝓕 := by
  intro f hf
  obtain ⟨c, C, hc, hC, F, hF, htest⟩ := hb f hf
  let U := fun R => C * |F R| * mainScale η R * loss η R
  let L := fun R => c * mainScale η R / Real.log R ^ 4
  have hlim := relative_zero hη ((Subpower.const C).mul (abs_subpower hF)) hc U L (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R h
    intro _
    have hp : 0 < R := zero_lt_one.trans h
    have hz := pow_pos (Real.log_pos h) 4
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hC.le (abs_nonneg _))
      (mainScale_pos η hp).le) (loss_pos η hp).le, le_rfl, ?_⟩
    unfold L
    rw [mul_div_cancel₀ _ hz.ne'])
  have hcompare : ∀ᶠ y in 𝓕, 0 < L (G y).R ∧ L (G y).R ≤ (G y).smoothMass f ∧
      (G y).smoothError f ≤ U (G y).R := by
    filter_upwards [hR.eventually (eventually_gt_atTop 1),
      ((Q_large hη).comp hR).eventually_ge_atTop 1, htest] with y h hq hy
    obtain ⟨hu, hl⟩ := hy hq
    have hz := pow_pos (Real.log_pos h) 4
    have hs := mainScale_pos η (G y).R_pos
    refine ⟨div_pos (mul_pos hc hs) hz, (div_le_iff₀ hz).mpr ?_, hu.trans ?_⟩
    · rwa [mul_comm ((G y).smoothMass f)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le) hs.le) (loss_pos η (G y).R_pos).le
  have hpos := hcompare.mono fun _ hy => hy.1.trans_le hy.2.1
  refine ⟨hpos, squeeze_zero' ?_ ?_ (hlim.comp hR)⟩
  · filter_upwards [hpos] with y hp
    exact div_nonneg ((G y).smoothError_nonneg f) hp.le
  filter_upwards [hcompare] with y hy
  exact (div_le_div_of_nonneg_left ((G y).smoothError_nonneg f) hy.1 hy.2.1).trans
    (div_le_div_of_nonneg_right hy.2.2 hy.1.le)

/-- The bound at β = 6/7 implies a positive sharp mean and vanishing
weighted relative absolute error throughout the dense range where the
two smooth estimates hold. -/
theorem sharp_of_denseBounds (ha : 0 < a) (hab : a < b) (hη : 1 / 7 < η)
    {C K : ℝ} {h : α → ℝ} (hR : Tendsto (fun y => (G y).R) 𝓕 atTop)
    (hbox : ∀ᶠ y in 𝓕, (G y).InBox C (h y))
    (hh : ∀ᶠ y in 𝓕, h y ≤ K * (G y).R ^ (-(6 / 7) : ℝ))
    (hb : DenseBounds G η 𝓕) :
    (∀ᶠ y in 𝓕, 0 < (G y).denominator a b) ∧
      Tendsto (fun y => (G y).relativeError a b) 𝓕 (𝓝 0) := by
  have hs := smooth_of_denseBounds G hη hR hb
  have hβ : (0 : ℝ) < 6 / 7 := by norm_num
  have hu := ((tendsto_rpow_neg_atTop hβ).comp hR).const_mul K
  rw [mul_zero] at hu
  have h₀ : ∀ᶠ y in 𝓕, 0 ≤ h y := hbox.mono (fun _ hy => hy.1)
  have hclose := close_of_box G (squeeze_zero' h₀ hh hu) hbox
  exact ⟨denominator_pos G hab hclose hs,
    relativeError_of_bounded_power_box G ha hab hβ hR hbox hh hs⟩

end
end GrossCrossings.Directional.SharpWindow.Grid
