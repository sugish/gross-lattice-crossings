import GrossCrossings.Directional.LensTargetBalls43

/-! Real reflection and folding on the compactified complex vector space.
The mirror is orthogonal to a real unit vector in the horizontal factor.
Both poles lie on the mirror. -/

noncomputable section

namespace GrossCrossings.Directional.LensMirror44

open LensSphere31 LensNormalize39 LensTargetBalls43
open scoped InnerProductSpace

variable {n : ℕ} (e : E n) (he : ‖e‖ = 1)

include he in
private theorem mirror_norm (u : E n) :
    ‖u - (2 * ⟪e,u⟫_ℝ) • e‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm e u,
    norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
  ring

def reflect (x : Sphere n) : Sphere n :=
  ⟨(x.val.1 - (2 * ⟪e,x.val.1⟫_ℝ) • e, x.val.2), by
    simp only [normSq, mirror_norm e he]
    exact x.property⟩

def absolute (x : Sphere n) : Sphere n :=
  ⟨(x.val.1 - (2 * min ⟪e,x.val.1⟫_ℝ 0) • e, x.val.2), by
    rcases le_total ⟪e,x.val.1⟫_ℝ 0 with hl | hr
    · rw [min_eq_left hl]
      exact (reflect e he x).property
    · rw [min_eq_right hr, mul_zero, zero_smul, sub_zero]
      exact x.property⟩

theorem continuous_reflect : Continuous (reflect e he) := by
  have hc : Continuous (fun x : Sphere n => x.val) := continuous_subtype_val
  have hi : Continuous (fun x : Sphere n => ⟪e,x.val.1⟫_ℝ) :=
    continuous_const.inner hc.fst
  exact ((hc.fst.sub ((continuous_const.mul hi).smul continuous_const)).prodMk hc.snd).subtype_mk _

theorem continuous_absolute : Continuous (absolute e he) := by
  have hc : Continuous (fun x : Sphere n => x.val) := continuous_subtype_val
  have hi : Continuous (fun x : Sphere n => ⟪e,x.val.1⟫_ℝ) :=
    continuous_const.inner hc.fst
  exact ((hc.fst.sub ((continuous_const.mul (hi.min continuous_const)).smul
    continuous_const)).prodMk hc.snd).subtype_mk _

theorem inner_reflect (x : Sphere n) :
    ⟪e,(reflect e he x).val.1⟫_ℝ = -⟪e,x.val.1⟫_ℝ := by
  simp only [reflect, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

theorem involutive : Function.Involutive (reflect e he) := by
  intro x
  apply Subtype.ext
  change ((reflect e he x).val.1 - (2 * ⟪e,(reflect e he x).val.1⟫_ℝ) • e,
    (reflect e he x).val.2) = x.val
  rw [inner_reflect e he x, mul_neg, neg_smul, sub_neg_eq_add]
  simp only [reflect, sub_add_cancel]

theorem absolute_of_nonneg (x : Sphere n) (hx : 0 ≤ ⟪e,x.val.1⟫_ℝ) :
    absolute e he x = x := by
  apply Subtype.ext
  simp [absolute, min_eq_right hx]

theorem absolute_of_nonpos (x : Sphere n) (hx : ⟪e,x.val.1⟫_ℝ ≤ 0) :
    absolute e he x = reflect e he x := by
  apply Subtype.ext
  simp [absolute, reflect, min_eq_left hx]

theorem inner_absolute (x : Sphere n) :
    ⟪e,(absolute e he x).val.1⟫_ℝ = |⟪e,x.val.1⟫_ℝ| := by
  rcases le_total 0 ⟪e,x.val.1⟫_ℝ with h | h
  · rw [absolute_of_nonneg e he x h, abs_of_nonneg h]
  · rw [absolute_of_nonpos e he x h, inner_reflect, abs_of_nonpos h]

theorem absolute_nonneg (x : Sphere n) : 0 ≤ ⟪e,(absolute e he x).val.1⟫_ℝ := by
  rw [inner_absolute]
  exact abs_nonneg _

theorem reflect_of_zero (x : Sphere n) (hx : ⟪e,x.val.1⟫_ℝ = 0) :
    reflect e he x = x :=
  (absolute_of_nonpos e he x hx.le).symm.trans (absolute_of_nonneg e he x hx.ge)

theorem absolute_reflect (x : Sphere n) :
    absolute e he (reflect e he x) = absolute e he x := by
  rcases le_total 0 ⟪e,x.val.1⟫_ℝ with h | h
  · rw [absolute_of_nonpos e he _ (by rw [inner_reflect]; exact neg_nonpos.mpr h),
      involutive e he x, absolute_of_nonneg e he x h]
  · rw [absolute_of_nonneg e he _ (by rw [inner_reflect]; exact neg_nonneg.mpr h),
      absolute_of_nonpos e he x h]

theorem absolute_idempotent (x : Sphere n) :
    absolute e he (absolute e he x) = absolute e he x :=
  absolute_of_nonneg e he _ (absolute_nonneg e he x)

theorem reflect_south (x : Sphere n) (hx : x.val = (0,-1)) :
    (reflect e he x).val = (0,-1) := by
  simp [reflect, hx]

theorem absolute_south (x : Sphere n) (hx : x.val = (0,-1)) :
    (absolute e he x).val = (0,-1) := by
  rw [absolute_of_nonneg e he x (by simp [hx]), hx]

#print axioms continuous_reflect
#print axioms continuous_absolute
#print axioms involutive
#print axioms inner_absolute

end GrossCrossings.Directional.LensMirror44
