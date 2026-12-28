import GrossCrossings.Directional.PartnerDenseTransfer
import GrossCrossings.Directional.PartnerGridScale
import GrossCrossings.Directional.PartnerWindowTest

/-!
# Sharp dense limit for the actual integer partner count

No scale estimates for the partners, test functions or multiplicities
are parameters of this theorem.
-/

open Finset Filter
open scoped Topology

namespace GrossCrossings.Directional.PartnerSieve.Rect
open PartnerScale

theorem dense_probability (Ω : Rect) {η a b d : ℝ} (hη : 1/7 < η) (h₁ : η ≤ 1)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (w : ℝ → ℕ → ℕ → ℝ)
    (hw : ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ j ∈ range D, 0 ≤ w R D j)
    (hgrid : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ [NeZero D],
        (∑ j : ZMod D, w R D j.val ^ 2) / (D : ℝ) ≤
          (C * R^ε * h R * (Ω.mult R D : ℝ)^2)^2)
    (hmass : ∀ᶠ R in atTop,
      d * weightScale R ≤ Real.log R ^ 2 * total (Ω.support R) (w R)) :
    Tendsto (fun R => PartnerScale.probability (Ω.support R)
      (PartnerIncidence.K (Ω.support R) (Ω.mult R) a b (X η R)) (w R))
      atTop (𝓝 1) := by
  obtain ⟨l,u,M,ψ,hl,hu,hal,hub,hc,hψ,hn,hm,ht,hi⟩ := window_test ha hab
  have hy := PartnerGridScale.smooth_grid Ω.box Ω.mult_grid hη.le h₁ hc hψ hu.le hn
    (fun t hne => ⟨hl.trans_le (ht t hne).1,(ht t hne).2⟩) hm
  have hf := Ω.discrepancy_subpower w
    (fun R => PartnerIncidence.smooth (Ω.support R) (Ω.mult R) (X η R) R ψ)
    (fun R => smoothMean (Ω.support R) (Ω.mult R) (X η R) R (∫ z, ψ z))
    η hw hgrid hy
  refine Ω.probability hη hf hd zero_lt_one hi hl hu hal hub ψ ht w (X η) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),hw,hmass] with R hr hn' hz
  intro _
  refine ⟨hn',by rw [one_mul],?_,hz⟩
  have hmain := mainScale_pos η hr
  have hv : 0 < loss η R := by rw [loss_eq η hr]; positivity
  rw [mul_assoc,div_mul_cancel₀ _ (mul_pos hmain hv).ne']

end GrossCrossings.Directional.PartnerSieve.Rect
