import GrossCrossings.Directional.PartnerSieveBox

/-!
# Determinant scales in the rectangular block model
-/

open Finset Filter

namespace GrossCrossings.Directional.PartnerSieve
open BlockUnit PartnerScale CriticalDensity

noncomputable section

def radius (x y : ℝ) := |x| + |y|

theorem radius_nonneg (x y : ℝ) : 0 ≤ radius x y := by unfold radius; positivity

theorem rect_bound {x y v z w : ℝ} (hw : 0 ≤ w)
    (hl : v+x*w < z) (hu : z ≤ v+y*w) : |z-v| ≤ radius x y * w := by
  have hx : -radius x y ≤ x := by
    unfold radius
    linarith only [neg_abs_le x,abs_nonneg y]
  have hy : y ≤ radius x y := by
    unfold radius
    linarith only [le_abs_self y,abs_nonneg x]
  rw [abs_le]
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_right hx hw]
  · linarith only [hu,mul_le_mul_of_nonneg_right hy hw]

theorem diag_dist {x y R : ℝ} (hr : 0 < R) {a : ℤ} (ha : a ∈ diag x y R) :
    |(a:ℝ)-R| ≤ radius x y * side R := by
  obtain ⟨hl,hu⟩ := (mem_progression.mp ha).1
  exact rect_bound (by unfold side; positivity) hl hu

theorem width_sq {R : ℝ} (hr : 0 < R) : width R ^ 2 = B R := by
  rw [width,B_eq hr,← Real.rpow_mul_natCast hr.le]
  congr 1
  norm_num

theorem side_mul {R : ℝ} (hr : 0 < R) : side R * R = B R := by
  rw [side,B_eq hr,show (8/7:ℝ) = 1/7+1 by norm_num,Real.rpow_add hr,Real.rpow_one]

theorem sides_width {R : ℝ} (hr : 0 < R) : side R * side R * width R = T R := by
  rw [side,width,T_eq hr,← Real.rpow_add hr,← Real.rpow_add hr]
  congr 1
  norm_num

theorem det_bound {a b u R A C F : ℝ} (hr : 0 < R) (ha : |a-R| ≤ A * side R)
    (hb : |b-R| ≤ C * side R) (hu : |u| ≤ F * width R) (hb' : |b| ≤ 2*R) :
    |a*b-u^2-R^2| ≤ (2*A+C+F^2)*B R := by
  calc
    _ = |(a-R)*b+R*(b-R)+(-u^2)| := by ring_nf
    _ ≤ |(a-R)*b+R*(b-R)| + |-u^2| := abs_add_le _ _
    _ ≤ |(a-R)*b|+|R*(b-R)|+|-u^2| := by gcongr; exact abs_add_le _ _
    _ ≤ A * side R * (2*R)+R*(C*side R)+(F*width R)^2 := by
      rw [abs_mul,abs_mul,abs_of_pos hr,abs_neg,abs_pow]
      exact add_le_add (add_le_add (mul_le_mul ha hb' (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul_of_nonneg_left hb hr.le)) (pow_le_pow_left₀ (abs_nonneg _) hu 2)
    _ = _ := by rw [mul_pow,width_sq hr,← side_mul hr]; ring

namespace Rect

variable (Ω : Rect)

theorem box : Box Ω.support := by
  refine ⟨2 * radius Ω.a₀ Ω.a₁ + radius Ω.b₀ Ω.b₁ + (radius Ω.u₀ Ω.u₁)^2,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),diag_bounds Ω.b₀ Ω.b₁] with R hr hB
  intro D hD
  obtain ⟨⟨⟨a,b⟩,u⟩,hc,rfl⟩ := mem_image.mp hD
  obtain ⟨hp,hu⟩ := mem_product.mp (mem_filter.mp hc).1
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hl,ht⟩ := (mem_progression.mp hu).1
  have hi : |(u:ℝ)| ≤ radius Ω.u₀ Ω.u₁ * width R := by
    simpa only [sub_zero] using rect_bound (v := 0) (x := Ω.u₀) (y := Ω.u₁)
      (show 0 ≤ width R by unfold width; positivity) (by simpa only [zero_add] using hl)
      (by simpa only [zero_add] using ht)
  have he : |(b:ℝ)| ≤ 2*R := by
    have hj := (hB _ hb).2
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs] at hj
    exact hj
  change |((a*b-u^2).natAbs:ℝ)-R^2| ≤ _
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_mul,Int.cast_pow]
  have hh := abs_abs_sub_abs_le ((a:ℝ)*b-u^2) (R^2)
  rw [abs_of_nonneg (sq_nonneg R)] at hh
  exact hh.trans (det_bound hr (diag_dist hr ha) (diag_dist hr hb) hi he)

end Rect
end
end GrossCrossings.Directional.PartnerSieve
