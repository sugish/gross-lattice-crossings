import GrossCrossings.Directional.PartnerSieveSecond
import GrossCrossings.Directional.PartnerSieveMass
import GrossCrossings.Directional.PartnerSourceTransfer

/-!
# From row estimates with arbitrarily small power losses to hit probability

The two second moments can have different constants and starting points
for each exponent. The discrepancy itself, divided by the natural scale,
serves as the single subpower function.
-/

open Finset Filter
open scoped Topology

namespace GrossCrossings.Directional.PartnerSieve
open PartnerScale

noncomputable section

theorem subpower_bound {f : ℝ → ℝ} (hn : ∀ᶠ R in atTop, 0 ≤ f R)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, f R ≤ C * R^ε) :
    Subpower f := by
  intro ε hε
  obtain ⟨C,_,hc⟩ := hf _ (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((Subpower.const C) _ (half_pos hε)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ),hn] with R hr hv
    exact div_nonneg hv (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℝ),hc] with R hr hv
    refine (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ R^ε)).trans_eq ?_
    change C * R^(ε/2) / R^ε = C / R^(ε/2)
    rw [show R^ε = R^(ε/2)*R^(ε/2) by rw [← Real.rpow_add hr,add_halves]]
    exact mul_div_mul_right C _ (by positivity)

theorem loss_factor {η R : ℝ} (hr : 0 < R) :
    mainScale η R * loss η R = 2 * weightScale R * Real.sqrt (delta η R * T R) := by
  rw [mainScale_factor η hr,loss_eq η hr,deltaT_eq η hr,Real.sqrt_eq_rpow,
    ← Real.rpow_mul hr.le]
  calc
    _ = 2 * weightScale R * (R^(η-1/7) * R^(-((η-1/7)/2))) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; congr 2; ring

namespace Rect
variable (Ω : Rect)

theorem discrepancy_subpower (w y : ℝ → ℕ → ℕ → ℝ) (m : ℝ → ℕ → ℝ)
    (η : ℝ)
    (hw : ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ j ∈ range D, 0 ≤ w R D j)
    (hgrid : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ [NeZero D],
        (∑ j : ZMod D, w R D j.val ^ 2) / (D : ℝ) ≤
          (C * R^ε * h R * (Ω.mult R D : ℝ)^2)^2)
    (hy : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ [NeZero D],
        (∑ j : ZMod D, (y R D j.val - m R D)^2) / (D : ℝ) ≤
          C * R^ε * (delta η R * T R)) :
    Subpower (fun R => discrepancy (Ω.support R) (w R) (y R) (m R) /
      (mainScale η R * loss η R)) := by
  refine subpower_bound ?_ ?_
  · filter_upwards [hw,eventually_gt_atTop (0:ℝ)] with R hw' hr
    have hp := weightScale_pos hr
    rw [loss_factor hr]
    exact div_nonneg (sum_nonneg fun D hd => sum_nonneg fun j hj =>
      mul_nonneg (hw' D hd j hj) (abs_nonneg _)) (by positivity)
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨A,ha,hw'⟩ := hgrid _ he
  obtain ⟨c,hc,hy'⟩ := hy _ (add_pos he he)
  obtain ⟨d,hd,hm⟩ := Ω.mult_grid _ he
  refine ⟨A*Real.sqrt c*d,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),Ω.box.rows,hw',hy',hm]
    with R hr hrow hg hf hM
  have hs : 0 < delta η R * T R := by rw [deltaT_eq η hr]; positivity
  have hh : 0 < h R := by unfold h; positivity
  have hp := weightScale_pos hr
  have heq : c * R^(ε/3+ε/3) * (delta η R * T R) =
      (Real.sqrt c * R^(ε/3) * Real.sqrt (delta η R * T R))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hs.le,
      Real.rpow_add hr, sq]
  rw [loss_factor hr,div_le_iff₀ (by positivity : 0 < 2 * weightScale R *
    Real.sqrt (delta η R * T R))]
  refine (PartnerSourceTransfer.transfer (Ω.support R) (Ω.mult R) (w R) (y R) (m R)
    (H := A * R^(ε/3)*h R) (E := Real.sqrt c * R^(ε/3) * Real.sqrt (delta η R*T R))
    (Dmax:=2*R^2) (by positivity) (by positivity) (fun D hD => (hrow D hD).1)
    (fun D hD => (hrow D hD).2) hg
    (fun D hD _ => (hf D hD).trans_eq heq)).trans ?_
  refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq ?_
  have he' : R^ε = R^(ε/3) * R^(ε/3) * R^(ε/3) := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr]
    congr 1
    ring
  rw [he',weightScale]
  ring

end Rect
end
end GrossCrossings.Directional.PartnerSieve
