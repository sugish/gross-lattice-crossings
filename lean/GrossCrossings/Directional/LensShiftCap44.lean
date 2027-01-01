import GrossCrossings.Directional.LensTargetBalls43

/-!
# A pointed deformation supported in a prescribed open half-sphere

Translate the upper hemisphere in direction -e by its height, normalize,
and apply the cap of height 4/5. If the original horizontal component has
nonpositive real inner product with e, the translated horizontal norm is
at least the height, excluding the entire cap, including at equality.
-/

noncomputable section

namespace GrossCrossings.Directional.LensShiftCap44

open LensSphere31 LensNormalize39 LensCap39 LensTargetBalls43

variable {n : ℕ}

/-- Shearing the upper hemisphere leaves the south pole fixed. -/
private def shear (v : E n) (z : E n × ℝ) (t : unitInterval) : E n × ℝ :=
  (z.1 + ((t : ℝ) * max z.2 0) • v, z.2)

private theorem shear_ne (v : E n) (x : Sphere n) (t : unitInterval) :
    shear v x.val t ≠ 0 := by
  intro hz
  have h : x.val.2 = 0 := congrArg Prod.snd hz
  have hx : x.val.1 = 0 := by
    simpa [shear, h] using congrArg Prod.fst hz
  have hu := x.property
  simp [normSq, h, hx] at hu

private def move (v : E n) (z : Sphere n × unitInterval) :=
  normalize (shear v z.1.val z.2)

private theorem move_unit (v : E n) (z : Sphere n × unitInterval) :
    normSq (move v z) = 1 :=
  normSq_normalize (shear_ne v z.1 z.2)

private theorem continuous_move (v : E n) : Continuous (move v) := by
  have hx : Continuous (fun z : Sphere n × unitInterval => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun z : Sphere n × unitInterval => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_normalize
    ((hx.fst.add ((ht.mul (hx.snd.max continuous_const)).smul continuous_const)).prodMk hx.snd)
    (fun z => shear_ne v z.1 z.2)

/-- At normalized height greater than 4/5 the horizontal norm is strictly
smaller than the height, and the comparison survives rescaling. -/
private theorem narrow {z : E n × ℝ} (hz : z ≠ 0)
    (h : cap (4/5) (normalize z) ≠ (0,-1)) : ‖z.1‖ < z.2 := by
  have hh : 4/5 < (normalize z).2 := lt_of_not_ge (fun hle => h (south _ hle))
  have hu := normSq_normalize hz
  unfold normSq at hu
  have hlt : ‖(normalize z).1‖ < (normalize z).2 := by
    by_contra! hge
    have hs := pow_le_pow_left₀ (show 0 ≤ (normalize z).2 by linarith) hge 2
    nlinarith
  have hc : 0 < (Real.sqrt (normSq z))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (normSq_pos hz))
  simp only [LensNormalize39.normalize, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, smul_eq_mul] at hlt
  exact (mul_lt_mul_iff_right₀ hc).mp hlt

private def raw (v : E n) (z : Sphere n × unitInterval) :=
  interp (move v z) (cap (4/5) (move v z)) z.2

private theorem raw_ne (v : E n) (z : Sphere n × unitInterval) : raw v z ≠ 0 := by
  have hu := move_unit v z
  refine interp_ne_zero hu (sphere (by norm_num) (by norm_num) _ hu) ?_ _
  intro h
  exact ne_neg (by norm_num) (by norm_num) _ hu (neg_eq_iff_eq_neg.mp h.symm)

private def deform (v : E n) (z : Sphere n × unitInterval) :=
  normalize (raw v z)

private theorem continuous_deform (v : E n) : Continuous (deform v) := by
  have ht : Continuous (fun z : Sphere n × unitInterval => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hm := continuous_move v
  have hr : Continuous (raw v) :=
    ((continuous_const.sub ht).smul hm).add
      (ht.smul ((continuous_cap n (4/5)).comp hm))
  exact continuous_normalize hr (raw_ne v)

private theorem start (v : E n) (x : Sphere n) : deform v (x,0) = x.val := by
  rw [deform, raw, interp_zero, normalize_of_unit (move_unit _ _)]
  have hx : shear v x.val 0 = x.val := by simp [shear]
  rw [move, hx, normalize_of_unit x.property]

private theorem finish (v : E n) (x : Sphere n) :
    deform v (x,1) = cap (4/5) (move v (x,1)) := by
  rw [deform, raw, interp_one]
  exact normalize_of_unit (sphere (by norm_num) (by norm_num) _ (move_unit _ _))

private theorem fixed (v : E n) (x : Sphere n) (t : unitInterval)
    (hx : x.val = (0,-1)) : deform v (x,t) = (0,-1) := by
  have hs : shear v x.val t = (0,-1) := by simp [hx, shear]
  have hu : normSq ((0 : E n), -1) = 1 := by simp [normSq]
  have hm : move v (x,t) = (0,-1) := by rw [move, hs, normalize_of_unit hu]
  have hc : cap (4/5) ((0 : E n), -1) = (0,-1) := south _ (by norm_num)
  rw [deform, raw, hm, hc, interp, ← add_smul, sub_add_cancel, one_smul, normalize_of_unit hu]

/-- The endpoint's non-south support lies strictly on the positive side
of the real hyperplane perpendicular to e. -/
theorem shift (e : E n) (he : ‖e‖ = 1) :
    ∃ T : Sphere n × unitInterval → E n × ℝ,
      Continuous T ∧
      (∀ z, normSq (T z) = 1) ∧
      (∀ x, T (x,0) = x.val) ∧
      (∀ x, x.val = (0,-1) → ∀ t, T (x,t) = (0,-1)) ∧
      ∀ x : Sphere n, inner ℝ e x.val.1 ≤ 0 → T (x,1) = (0,-1) := by
  refine ⟨deform (-e), continuous_deform _, fun z => normSq_normalize (raw_ne _ _),
    start _, fun x hx t => fixed _ x t hx, ?_⟩
  intro x hx
  rw [finish]
  by_contra h
  have hv := narrow (shear_ne (-e) x 1) h
  have hp : 0 < x.val.2 := lt_of_le_of_lt (norm_nonneg _) hv
  simp only [shear, show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul, max_eq_left hp.le,
    smul_neg, ← sub_eq_add_neg] at hv
  have hi := norm_inner_le_norm (𝕜 := ℝ) e (x.val.2 • e - x.val.1)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
    norm_sub_rev (x.val.2 • e) x.val.1, Real.norm_eq_abs] at hi
  have hi' := (le_abs_self _).trans hi
  linarith

#print axioms shift

end GrossCrossings.Directional.LensShiftCap44
