import GrossCrossings.Directional.PartnerSieveEnvelope

/-!
# The multiplicity second moment in a scaled real box

This is uniform over finite sets of labels, including sets chosen after
inspecting the determinant multiplicities.
-/

open Finset Filter

namespace GrossCrossings.Directional.PartnerSieve
open PartnerScale

noncomputable section

theorem side_four {R : ℝ} (hr : 1 ≤ R) : side R ^ 4 ≤ T R := by
  have hp : 0 < R := zero_lt_one.trans_le hr
  rw [side,T_eq hp,← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)

namespace Rect

variable (Ω : Rect)

theorem envelope_cost :
    ∀ᶠ R in atTop, (Ω.diagWidth R:ℝ)^2 * Ω.shearWidth R + (Ω.diagWidth R:ℝ)^4 ≤
      ((Ω.extent+2)^3+(Ω.extent+2)^4) * T R := by
  filter_upwards [eventually_gt_atTop (1:ℝ),Ω.envelope] with R hr he
  obtain ⟨_,_,_,hh,hu⟩ := he
  have h := Ω.extent_nn
  have hp : 0 < R := zero_lt_one.trans hr
  calc
    _ ≤ ((Ω.extent+2)*side R)^2 * ((Ω.extent+2)*width R) + ((Ω.extent+2)*side R)^4 := by
        gcongr
    _ = (Ω.extent+2)^3 * T R + (Ω.extent+2)^4 * side R ^ 4 := by
        rw [← sides_width hp]
        ring
    _ ≤ _ := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (side_four hr.le) (by positivity))

theorem mult_second {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, ∀ s : Finset ℕ,
      (∑ D ∈ s, (Ω.mult R D:ℝ)^2) ≤ C*R^ε*T R := by
  obtain ⟨c,hc,h⟩ := PartnerDivisor.box_moment_scale hε
  have hn := Ω.extent_nn
  refine ⟨c*((Ω.extent+2)^3+(Ω.extent+2)^4),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),Ω.image_mult,Ω.envelope,Ω.envelope_cost]
    with R hr hm he hb
  intro s
  have hp := h _ _ _ he.1 he.2.1 he.2.2.1 (Ω.image R) s (Ω.image_subset hr)
  have hfl := Real.rpow_le_rpow (by positivity) (Nat.floor_le hr.le) hε.le
  simp_rw [hm]
  refine hp.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hfl hc.le) hb
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem mult_grid :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop,
      (∑ E ∈ Ω.support R, (Ω.mult R E:ℝ)^2) ≤ C*R^ε*T R := by
  intro ε hε
  obtain ⟨c,hc,h⟩ := Ω.mult_second hε
  exact ⟨c,hc,h.mono fun R hR => hR (Ω.support R)⟩

end Rect
end
end GrossCrossings.Directional.PartnerSieve
