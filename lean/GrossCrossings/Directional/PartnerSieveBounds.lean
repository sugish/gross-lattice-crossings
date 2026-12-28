import GrossCrossings.Directional.PartnerSieveScale

/-!
# Signed determinant bounds and integer envelopes

The absolute value in the definition of the determinant labels has no
effect in the scaled rectangle, uniformly for all sufficiently large R.
-/

open Finset Filter
open scoped Topology

namespace GrossCrossings.Directional.PartnerSieve
open BlockUnit PartnerScale CriticalDensity

noncomputable section

theorem small_mul {α c : ℝ} (ha : α < 1) :
    ∀ᶠ R : ℝ in atTop, c * R^α ≤ R/2 := by
  have h := (Subpower.const c).decay (sub_pos.mpr ha)
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with R hr hs
  rw [show α = -(1-α)+1 by ring,Real.rpow_add hr,Real.rpow_one,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hs.le hr.le).trans_eq (by ring)

theorem diag_range (x y : ℝ) :
    ∀ᶠ R in atTop, ∀ a ∈ diag x y R, R/2 ≤ (a:ℝ) ∧ (a:ℝ) ≤ 2*R := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    small_mul (c:=radius x y) (by norm_num : (1/7:ℝ) < 1)] with R hr hb
  intro a ha
  obtain ⟨hl,ht⟩ := abs_le.mp ((diag_dist hr ha).trans hb)
  constructor <;> linarith

namespace Rect

variable (Ω : Rect)

theorem shear_dist {R : ℝ} (hr : 0 < R) {C : Block} (hc : C ∈ Ω.blocks R) :
    |(C.2:ℝ)| ≤ radius Ω.u₀ Ω.u₁ * width R := by
  obtain ⟨hl,ht⟩ := (mem_progression.mp (mem_product.mp (mem_filter.mp hc).1).2).1
  simpa only [sub_zero] using rect_bound (v := 0) (x := Ω.u₀) (y := Ω.u₁)
    (show 0 ≤ width R by unfold width; positivity) (by simpa only [zero_add] using hl)
    (by simpa only [zero_add] using ht)

/-- All estimates use the same R, before restricting to a determinant. -/
theorem signed_bounds :
    ∀ᶠ R in atTop, ∀ C ∈ Ω.blocks R,
      (R/2 ≤ (C.1.1:ℝ) ∧ (C.1.1:ℝ) ≤ 2*R) ∧
      (R/2 ≤ (C.1.2:ℝ) ∧ (C.1.2:ℝ) ≤ 2*R) ∧
      |(C.2:ℝ)| ≤ R ∧
      C.1.1*C.1.2-C.2^2 = (detAbs C : ℤ) ∧
      R^2/2 ≤ (detAbs C : ℝ) ∧ (detAbs C : ℝ) ≤ 2*R^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), diag_range Ω.a₀ Ω.a₁, diag_range Ω.b₀ Ω.b₁,
    small_mul (c:=radius Ω.u₀ Ω.u₁) (by norm_num : (4/7:ℝ) < 1),
    Ω.box.small (by norm_num : (0:ℝ)<1/2)] with R hr ha hb hu hd
  intro C hc
  obtain ⟨ha',hb'⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hc).1).1
  have hx := ha _ ha'
  have hy := hb _ hb'
  have hz := (Ω.shear_dist hr hc).trans hu
  refine ⟨hx,hy,hz.trans (by linarith),?_,?_⟩
  · have hp : 0 ≤ C.1.1*C.1.2-C.2^2 := by
      have hs := pow_le_pow_left₀ (abs_nonneg _) hz 2
      rw [sq_abs] at hs
      have hd' := mul_le_mul hx.1 hy.1 (by positivity)
        ((by positivity : 0 ≤ R/2).trans hx.1)
      have : 0 ≤ (C.1.1:ℝ)*C.1.2-C.2^2 := by linarith only [hs,hd']
      exact_mod_cast this
    rw [detAbs,Int.natCast_natAbs,abs_of_nonneg hp]
  · obtain ⟨hl,ht⟩ := abs_le.mp (hd _ (mem_image_of_mem detAbs hc))
    constructor <;> linarith only [hl,ht,sq_nonneg R]

end Rect
end
end GrossCrossings.Directional.PartnerSieve
