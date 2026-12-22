import GrossCrossings.Directional.SignFiberEdgeConstant

/-!
# Three limits for the weighted edge mass

The sequence index need not coincide with the moment order. Only the
weight and the integrated chord profile appear in these statements.
-/

namespace GrossCrossings.Directional.SignFiberEdgeScale

open Real Filter Topology SignFiberClipped SignFiberEdgeConstant
open scoped Real

variable {r : ℕ → ℕ} {Q : ℕ → ℝ}

private theorem cancel_scale {j : ℕ} (hj : 1 ≤ j) (q x : ℝ) :
    q / ((j : ℝ) * √(j : ℝ)) * ((j : ℝ) * √(j : ℝ) * x) = q * x := by
  have hp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

/-- A finite limit on the critical scale, including zero. -/
theorem edge_scale_finite {u : ℝ} (hr : Tendsto r atTop atTop)
    (hQ : Tendsto (fun n => Q n / ((r n : ℝ) * √(r n : ℝ))) atTop (𝓝 u)) :
    Tendsto (fun n => Q n * ((r n : ℝ) / ((r n : ℝ) - 3) - K (r n) 2))
      atTop (𝓝 (u * 8 * √(2 / π))) := by
  rw [mul_assoc u]
  refine (hQ.mul (edge_constant.comp hr)).congr' ?_
  filter_upwards [hr.eventually_ge_atTop 1] with n hn
  exact cancel_scale hn _ _

/-- Above the critical scale the weighted mass diverges. -/
theorem edge_scale_infinite (hr : Tendsto r atTop atTop)
    (hQ : Tendsto (fun n => Q n / ((r n : ℝ) * √(r n : ℝ))) atTop atTop) :
    Tendsto (fun n => Q n * ((r n : ℝ) / ((r n : ℝ) - 3) - K (r n) 2))
      atTop atTop := by
  refine (hQ.atTop_mul_pos (by positivity) (edge_constant.comp hr)).congr' ?_
  filter_upwards [hr.eventually_ge_atTop 1] with n hn
  exact cancel_scale hn _ _

/-- With a convergent weight, apply the normalization to the mass instead. -/
theorem edge_weight_finite {y : ℝ} (hr : Tendsto r atTop atTop)
    (hQ : Tendsto Q atTop (𝓝 y)) :
    Tendsto (fun n => (r n : ℝ) * √(r n : ℝ) * Q n *
      ((r n : ℝ) / ((r n : ℝ) - 3) - K (r n) 2)) atTop (𝓝 (y * 8 * √(2 / π))) := by
  rw [mul_assoc y]
  refine (hQ.mul (edge_constant.comp hr)).congr fun n => ?_
  simp only [Function.comp_apply]
  ring

end GrossCrossings.Directional.SignFiberEdgeScale
