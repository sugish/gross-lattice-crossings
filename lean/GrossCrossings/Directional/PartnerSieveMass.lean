import GrossCrossings.Directional.PartnerSieveScale
import GrossCrossings.Directional.PartnerScaleUnitLimit

/-!
# Coprime partners for every source determinant

No averaging in the source row and no hypothesis on the multiplicities.
All cardinalities refer to the original primitive half-open box.
-/

open Finset Filter
open scoped Topology

namespace GrossCrossings.Directional.PartnerSieve.Rect
open PartnerScale

noncomputable section

variable (Ω : Rect)

def massConst := (Ω.a₁-Ω.a₀)/4 * ((Ω.b₁-Ω.b₀)/4) * ((Ω.u₁-Ω.u₀)*Real.log 2 / 36)

theorem massConst_pos : 0 < Ω.massConst := by
  have ha := sub_pos.mpr Ω.ha
  have hb := sub_pos.mpr Ω.hb
  have hu := sub_pos.mpr Ω.hu
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold massConst
  positivity

theorem positive_pairs :
    ∀ᶠ R in atTop, (Ω.a₁-Ω.a₀)/4 * side R * ((Ω.b₁-Ω.b₀)/4 * side R) ≤
      ((Ω.pairs R).card:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),diag_lower Ω.ha,diag_lower Ω.hb] with R hr ha hb
  rw [pairs,card_product,Nat.cast_mul]
  have ht := sub_pos.mpr Ω.hb
  exact mul_le_mul ha hb (by unfold side; positivity) (Nat.cast_nonneg _)

theorem mass_all :
    ∀ᶠ R in atTop, ∀ D : ℕ, 0 < D → (D:ℝ) ≤ 2*R^2 → ¬ 2 ∣ D →
      Ω.massConst * T R ≤ Real.log R * coprimeMass (Ω.support R) (Ω.mult R) D := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hsu := sub_pos.mpr Ω.hu
  let C := (Ω.u₁-Ω.u₀)*Real.log 2 / 36
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop (4:ℝ),diag_bounds Ω.a₀ Ω.a₁,Ω.positive_pairs,
    uniform_row hsu] with R hr hab hp hu
  have hr' : 0 < R := by linarith
  intro D hd hb ho
  rw [mass_rows,mul_sum]
  calc
    _ = ((Ω.a₁-Ω.a₀)/4 * side R * ((Ω.b₁-Ω.b₀)/4 * side R)) * (C * width R) := by
      rw [massConst,← sides_width hr']
      unfold C
      ring
    _ ≤ ((Ω.pairs R).card:ℝ) * (C * width R) :=
      mul_le_mul_of_nonneg_right hp (by unfold width; positivity)
    _ = ∑ _P ∈ Ω.pairs R, C * width R := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun P hP => ?_
      obtain ⟨hn,he⟩ := hab _ (mem_product.mp hP).1
      refine hu P.1 P.2 D _ _ hn hd.ne' ho ?_ ?_
      · rw [Nat.cast_mul]
        calc
          _ ≤ 2*R*(2*R^2) := mul_le_mul he hb (by positivity) (by positivity)
          _ ≤ R^4 := by linarith only [mul_le_mul_of_nonneg_right hr (pow_nonneg hr'.le 3)]
      · rw [width,sub_mul]

theorem mass :
    ∀ᶠ R in atTop, ∀ D ∈ Ω.support R,
      Ω.massConst * T R ≤ Real.log R * coprimeMass (Ω.support R) (Ω.mult R) D := by
  filter_upwards [Ω.box.rows, Ω.mass_all] with R h h'
  intro D hd
  exact h' _ (h D hd).1 (h D hd).2 (Ω.support_odd hd)

theorem unit_mass :
    ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, (Real.log 2 / 4 * Ω.massConst) * T R ≤
      Real.log R ^ 2 * unitMass (Ω.support R) (Ω.mult R) D := by
  filter_upwards [Ω.mass, Ω.box.unit_from_count (c := Ω.massConst) (m := Ω.mult) 1]
    with R h h'
  exact fun D hd => h' D (by rw [pow_one]; exact h D hd)

/-- Only the two analytic estimates and the elementary scale and support
conditions are left. The determinant and partner assumptions are discharged. -/
theorem probability {η a b l u I d k : ℝ} {F : ℝ → ℝ}
    (hη : 1 / 7 < η) (hF : Subpower F) (hd : 0 < d)
    (hk : 0 < k) (hI : 0 < I) (hl : 0 < l) (hu : 0 < u) (ha : a < l) (hb : u < b)
    (ψ : ℝ → ℝ) (hsupp : ∀ t, ψ t ≠ 0 → l ≤ t ∧ t ≤ u)
    (w : ℝ → ℕ → ℕ → ℝ) (x : ℝ → ℝ)
    (hdata : ∀ᶠ R in atTop, 1 ≤ Q η R →
      (∀ D ∈ Ω.support R, ∀ j ∈ range D, 0 ≤ w R D j) ∧
      k * X η R ≤ x R ∧
      discrepancy (Ω.support R) (w R)
        (PartnerIncidence.smooth (Ω.support R) (Ω.mult R) (x R) R ψ)
        (smoothMean (Ω.support R) (Ω.mult R) (x R) R I) ≤ F R * mainScale η R * loss η R ∧
      d * weightScale R ≤ Real.log R ^ 2 * total (Ω.support R) (w R)) :
    Tendsto (fun R =>
      PartnerScale.probability (Ω.support R)
        (PartnerIncidence.K (Ω.support R) (Ω.mult R) a b (x R)) (w R))
        atTop (𝓝 1) := by
  refine probability_K_one_of_count hη hF Ω.massConst_pos hd hk hI hl hu ha hb ψ hsupp
    Ω.support Ω.mult w x Ω.box 1 ?_
  filter_upwards [hdata,Ω.mass] with R h hm
  intro hq
  obtain ⟨hn,hx,hy,ht⟩ := h hq
  exact ⟨hn,hx,by simpa only [pow_one] using hm,hy,ht⟩

end
end GrossCrossings.Directional.PartnerSieve.Rect
