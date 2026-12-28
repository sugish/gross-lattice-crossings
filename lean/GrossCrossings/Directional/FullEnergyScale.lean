import GrossCrossings.Directional.FullEnergyBox
import GrossCrossings.Directional.FullEnergyCutoff

/-!
# A sharp fourth moment at full denominator for one critical block

All smooth weights of compact support are allowed. Constants and the
threshold are uniform in the primitive triple, its odd determinant and
the parity. No part of the bound concerns the proper divisors of D.
-/

namespace GrossCrossings.Directional.FullEnergyScale
open Finset Filter FullDFT ReturnArithmetic PartnerSieve
open scoped ContDiff

/-- The parity-resolved coefficient at U = R^(4/7). -/
theorem source_bound {φ : Plane → ℝ} (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ {D : ℕ} [NeZero D] (ho : Odd D)
      {a b u : ℤ}, minor a b u = D → BlockUnit.Primitive a b u →
      R/2 ≤ (a:ℝ) → SmallBlock a b u (2*R) → R^2/2 ≤ (D:ℝ) →
      ∀ ρ : Parity, (∑ j : (ZMod D)ˣ, ‖source φ ρ (width R) a b u ho j‖^4) * (D:ℝ)
        ≤ (C * R^ε * PartnerScale.h R)^2 := by
  let η := min (1/100:ℝ) (ε/4)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/100 := min_le_left _ _
  have he : 4*η ≤ ε := by linarith only [show η ≤ ε/4 from min_le_right _ _]
  obtain ⟨N,hN⟩ := exists_nat_gt (2/η)
  have hn : 2 ≤ η*N := by linarith only [(div_lt_iff₀ hη).mp hN]
  obtain ⟨C,hC,hF⟩ := source_fourth hc hs N
  obtain ⟨E,hE,hbox⟩ := energy_box hη
  refine ⟨Real.sqrt (8*((2*C)^4*E+(C*2^N)^4)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),cutoff_small hη'] with R hR hV
  intro D inst ho a b u hm hp ha hb hd ρ
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hv : 1 ≤ cutoff η R := Real.one_le_rpow hR (by positivity)
  have hu : 1 ≤ width R := Real.one_le_rpow hR (by norm_num)
  have hs' : 8*(2*R)*cutoff η R^2 < (D:ℝ) := by
    linarith only [mul_lt_mul_of_pos_left hV hr,hd]
  have ha' : 0 < a := by exact_mod_cast (lt_of_lt_of_le (by positivity) ha : 0 < (a:ℝ))
  have hd' : 0 < minor a b u := by rw [hm]; exact_mod_cast NeZero.pos D
  have hd₀ : 0 < (D:ℝ) := by exact_mod_cast NeZero.pos D
  have hb' := hbox hp hd' hv (by linarith only [ha,hV,sq_nonneg (cutoff η R)])
  have ht := hF ho hm hp ha' hb (by positivity) (zero_lt_one.trans_le hv) hs' hu ρ
  refine ((le_div_iff₀ hd₀).mp ht).trans ?_
  refine le_trans ?_ (close_cutoff hR hd hη hη' he hn hC hE)
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hb' (by positivity)) _) (by norm_num)

end GrossCrossings.Directional.FullEnergyScale
