import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Volume of the reduced second-vector section

An orthogonal change of coordinates aligns the first vector with the
real axis of the Euclidean product of a line and a plane. The reduction
inequality then cuts out an interval of length ‖x‖. At every coordinate
in this closed interval, the admissible points in the plane form an
annulus of the same area. This computation concerns Lebesgue volume only
and makes no assumption on a lattice ensemble.
-/

namespace GrossCrossings.Directional.ThreeSectionVolume

open MeasureTheory Metric Set Real
open scoped InnerProductSpace ENNReal

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev P := EuclideanSpace ℝ (Fin 2)
abbrev W := WithLp 2 (ℝ × P)

/-- For a fixed nonzero first vector, the length and reduction constraints
on the second vector. Endpoints of all three inequalities are included. -/
def slice (x : E) (b : ℝ) : Set E :=
  {y | ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ 2 * |⟪x,y⟫_ℝ| ≤ ‖x‖^2}

theorem measurableSet_slice (x : E) (b : ℝ) : MeasurableSet (slice x b) := by
  have hc : Continuous (fun y : E => 2 * |⟪x,y⟫_ℝ|) := by fun_prop
  exact (isClosed_le continuous_const continuous_norm).measurableSet.inter
    ((isClosed_le continuous_norm continuous_const).measurableSet.inter
      (isClosed_le hc continuous_const).measurableSet)

private def pt (t : ℝ) (z : P) : W := WithLp.toLp 2 (t,z)

private theorem norm_pt (t : ℝ) (z : P) : ‖pt t z‖^2 = t^2 + ‖z‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖t‖^2 + ‖z‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

private theorem inner_pt (r t : ℝ) (z : P) :
    ⟪pt r 0, pt t z⟫_ℝ = r * t := by
  rw [WithLp.prod_inner_apply]
  change ⟪r,t⟫_ℝ + ⟪(0:P),z⟫_ℝ = _
  simp [RCLike.inner_apply, mul_comm]

/-- A reflection after any initial isometry gives the required axis. -/
private theorem exists_axes (x : E) :
    ∃ e : W ≃ₗᵢ[ℝ] E, e (pt ‖x‖ 0) = x := by
  have hn : Module.finrank ℝ W = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × P)).finrank_eq, Module.finrank_prod]
    simp [P]
  let f : W ≃ₗᵢ[ℝ] E := ((stdOrthonormalBasis ℝ W).reindex (finCongr hn)).repr
  have h : ‖f (pt ‖x‖ 0)‖ = ‖x‖ := by
    rw [f.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_pt]
    simp
  exact ⟨f.trans (ℝ ∙ (f (pt ‖x‖ 0) - x))ᗮ.reflection, Submodule.reflection_sub h⟩

private def band (r b t : ℝ) : Set P :=
  {z | r^2 ≤ t^2 + ‖z‖^2 ∧ t^2 + ‖z‖^2 ≤ b^2}

/-- Subtract the open inner disk from the closed outer disk. The squared
axial coordinate cancels, including at equal radii. -/
private theorem volume_band {r b t : ℝ} (hr : 0 ≤ r) (hb : r ≤ b)
    (ht : t ∈ Icc (-(r/2)) (r/2)) :
    volume (band r b t) = ENNReal.ofReal ((b^2 - r^2) * π) := by
  have hrb := (sq_le_sq₀ hr (hr.trans hb)).mpr hb
  have hrt : 0 ≤ r^2 - t^2 := by
    have h := (abs_le.mpr ht : |t| ≤ r/2)
    nlinarith [abs_nonneg t, sq_abs t]
  have hbt : 0 ≤ b^2 - t^2 := by linarith
  have he : band r b t = closedBall (0:P) (√(b^2 - t^2)) \ ball 0 (√(r^2 - t^2)) := by
    ext z
    rw [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, Real.le_sqrt (norm_nonneg _) hbt,
      Real.lt_sqrt (norm_nonneg _), not_lt]
    change (r^2 ≤ t^2 + ‖z‖^2 ∧ t^2 + ‖z‖^2 ≤ b^2) ↔ _
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hsub : ball (0:P) (√(r^2 - t^2)) ⊆ closedBall 0 (√(b^2 - t^2)) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith)))
  rw [he, measure_sdiff hsub measurableSet_ball.nullMeasurableSet
    (measure_ball_lt_top.ne), EuclideanSpace.volume_closedBall_fin_two,
    EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hrt, Real.sq_sqrt hbt,
    ← ENNReal.ofReal_mul hbt, ← ENNReal.ofReal_mul hrt,
    ← ENNReal.ofReal_sub _ (mul_nonneg hrt Real.pi_pos.le)]
  congr 1
  ring

private theorem mem_slice_iff {x : E} {b : ℝ} (hx : 0 < ‖x‖) (hb : ‖x‖ ≤ b)
    {e : W ≃ₗᵢ[ℝ] E} (he : e (pt ‖x‖ 0) = x) (t : ℝ) (z : P) :
    e (pt t z) ∈ slice x b ↔ z ∈ band ‖x‖ b t ∧ t ∈ Icc (-(‖x‖/2)) (‖x‖/2) := by
  have hi : ⟪x,e (pt t z)⟫_ℝ = ‖x‖ * t := by
    calc
      _ = ⟪e (pt ‖x‖ 0),e (pt t z)⟫_ℝ := by rw [he]
      _ = _ := by rw [e.inner_map_map, inner_pt]
  have hang : 2 * |‖x‖ * t| ≤ ‖x‖^2 ↔ t ∈ Icc (-(‖x‖/2)) (‖x‖/2) := by
    rw [abs_mul, abs_of_pos hx, mem_Icc, ← abs_le, ← mul_assoc, mul_comm 2,
      mul_assoc, sq, mul_le_mul_iff_right₀ hx]
    constructor <;> intro h <;> linarith
  change (‖x‖ ≤ ‖e (pt t z)‖ ∧ ‖e (pt t z)‖ ≤ b ∧ 2 * |⟪x,e (pt t z)⟫_ℝ| ≤ ‖x‖^2) ↔ _
  rw [hi, hang, e.norm_map, ← sq_le_sq₀ hx.le (norm_nonneg _),
    ← sq_le_sq₀ (norm_nonneg _) (hx.le.trans hb), norm_pt, ← and_assoc]
  rfl

/-- Lebesgue volume of the full reduced section in three dimensions. -/
theorem volume_slice {x : E} {b : ℝ} (hx : 0 < ‖x‖) (hb : ‖x‖ ≤ b) :
    volume (slice x b) = ENNReal.ofReal (π * ‖x‖ * (b^2 - ‖x‖^2)) := by
  obtain ⟨e,he⟩ := exists_axes x
  let F : ℝ × P → E := e ∘ WithLp.toLp 2
  have hf : MeasurePreserving F :=
    e.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ P)
  let I := Icc (-(‖x‖/2)) (‖x‖/2)
  let A := ENNReal.ofReal ((b^2 - ‖x‖^2) * π)
  have hvol (t : ℝ) : volume (Prod.mk t ⁻¹' (F ⁻¹' slice x b)) =
      I.indicator (fun _ => A) t := by
    have hm (z : P) : z ∈ Prod.mk t ⁻¹' (F ⁻¹' slice x b) ↔
        z ∈ band ‖x‖ b t ∧ t ∈ I := mem_slice_iff hx hb he t z
    by_cases ht : t ∈ I
    · have h : Prod.mk t ⁻¹' (F ⁻¹' slice x b) = band ‖x‖ b t := by
        ext z
        rw [hm, and_iff_left ht]
      rw [h, indicator_of_mem ht]
      exact volume_band hx.le hb ht
    · have h : Prod.mk t ⁻¹' (F ⁻¹' slice x b) = ∅ := by
        ext z
        simp only [hm, ht, and_false, notMem_empty]
      rw [h, measure_empty, indicator_of_notMem ht]
  rw [← hf.measure_preimage (measurableSet_slice x b).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply (hf.measurable (measurableSet_slice x b))]
  simp_rw [hvol]
  rw [lintegral_indicator (show MeasurableSet I from measurableSet_Icc), setLIntegral_const,
    Real.volume_Icc, show ‖x‖/2 - -(‖x‖/2) = ‖x‖ by ring, mul_comm A]
  unfold A
  rw [← ENNReal.ofReal_mul hx.le]
  congr 1
  ring

end
end GrossCrossings.Directional.ThreeSectionVolume
