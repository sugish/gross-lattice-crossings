import GrossCrossings.Directional.EdgeSimplex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating the linearized endpoint simplex

For the width T left over after fixing the first three coordinates,
integrate over u T ≤ v ≤ w T. At positive height and positive weights,
0 ≤ u ≤ w ≤ 1 describes an actual slice of the simplex. The interval
integrals themselves also make sense with oriented bounds. This
calculation concerns the linear model, with no limiting argument.
-/

namespace GrossCrossings.Directional.Edge
noncomputable section

/-- Four successive integrals. The three weights are a, b, c, and
the upper bound on their weighted sum with v is H. -/
def slab (a b c H u w : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..H/a,
    ∫ t in (0:ℝ)..(H-a*s)/b,
      ∫ l in (0:ℝ)..(H-a*s-b*t)/c,
        ∫ _ in u*(H-a*s-b*t-c*l)..w*(H-a*s-b*t-c*l), (1:ℝ)

private theorem layer {c : ℝ} (hc : 0 < c) (H k : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..H/c, k * (H-c*x)^n) =
      (k/c/((n:ℝ)+1)) * H^(n+1) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul (fun y : ℝ => y^n) hc.ne' H]
  rw [mul_div_cancel₀ _ hc.ne',sub_self,mul_zero,sub_zero,integral_pow,
    zero_pow (Nat.succ_ne_zero n),sub_zero,smul_eq_mul]
  ring

/-- The first two integrals give a quadratic in the remaining height. -/
private theorem inner {c : ℝ} (hc : 0 < c) (u w H : ℝ) :
    (∫ l in (0:ℝ)..H/c, ∫ _ in u*(H-c*l)..w*(H-c*l), (1:ℝ)) =
      ((w-u)/c/2) * H^2 := by
  simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one,← sub_mul]
  simpa only [pow_one, Nat.cast_one, one_add_one_eq_two] using layer hc H (w-u) 1

/-- Integrating the last three coordinates. -/
private theorem middle {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (u w H : ℝ) :
    (∫ t in (0:ℝ)..H/b,
      ∫ l in (0:ℝ)..(H-b*t)/c,
        ∫ _ in u*(H-b*t-c*l)..w*(H-b*t-c*l), (1:ℝ)) =
      ((w-u)/c/2/b/3) * H^3 := by
  simp_rw [inner hc]
  convert layer hb H ((w-u)/c/2) 2 using 1
  norm_num

/-- Each constant fraction of the width takes the same fraction
of the volume. -/
theorem slab_eval {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (H u w : ℝ) :
    slab a b c H u w = (w-u)*H^4/(24*a*b*c) := by
  unfold slab
  simp_rw [middle hb hc]
  rw [layer ha H ((w-u)/c/2/b/3) 3]
  norm_num
  ring

theorem simplex_volume {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e ε : ℝ) :
    slab a b c (e*ε) 0 1 = e^4 * ε^4 / (24*a*b*c) := by
  rw [slab_eval ha hb hc]
  ring

/-- Both pieces cut by the threshold in width_split. -/
theorem volume_split {z : ℝ} (hz : 0 < z) (ε : ℝ) :
    let V := slab (A z) (B z) (L z) (E*ε)
    V 0 1 = E^4*ε^4/(24*A z*B z*L z) ∧
      V 0 (5/13) = 5/13 * V 0 1 ∧
      V (5/13) 1 = 8/13 * V 0 1 := by
  obtain ⟨_,ha,hb,hc⟩ := weights_pos hz
  dsimp only
  refine ⟨simplex_volume ha hb hc _ _, ?_, ?_⟩ <;>
    simp only [slab_eval ha hb hc] <;> ring

/-- For positive height both slices have positive volume in ratio 5 to 8. -/
theorem volume_ratio {z ε : ℝ} (hz : 0 < z) (hε : 0 < ε) :
    let V := slab (A z) (B z) (L z) (E*ε)
    0 < V 0 (5/13) ∧ 0 < V (5/13) 1 ∧
      V 0 (5/13) / V (5/13) 1 = 5/8 := by
  obtain ⟨he,ha,hb,hc⟩ := weights_pos hz
  obtain ⟨hv,h₁,h₂⟩ := volume_split hz ε
  dsimp only
  rw [h₁,h₂]
  have h : 0 < slab (A z) (B z) (L z) (E*ε) 0 1 := by
    rw [hv]
    positivity
  refine ⟨by positivity,by positivity,?_⟩
  field_simp

/-- The density factor times the full integral is the stated quartic. -/
theorem weighted_volume {z : ℝ} (hz : 0 < z) (ε : ℝ) :
    3*Real.sqrt 3/(8*Real.pi*Real.sqrt z) * slab (A z) (B z) (L z) (E*ε) 0 1 =
      3*Real.sqrt 3*13^4/(143360*Real.pi*z^3*Real.sqrt z) * ε^4 := by
  rw [(volume_split hz ε).1, ← endpoint_coefficient hz]
  ring

end
end GrossCrossings.Directional.Edge
