import GrossCrossings.Directional.LensTargetBalls43

/-!
# Contract a closed horizontal hemisphere relative to the south pole

The vertical coordinate follows the straight path to the south pole.
On the equator of this path the horizontal correction equals the time
parameter times the prescribed unit vector, so normalization is safe.
-/

noncomputable section
namespace GrossCrossings.Directional.LensHemisphere44

open LensSphere31 LensNormalize39 LensTargetBalls43
open scoped InnerProductSpace

variable {n : ℕ}

/-- The normal to the bounding hyperplane lies in the horizontal space. -/
abbrev Half (e : E n) := {x : Sphere n // 0 ≤ ⟪e,x.val.1⟫_ℝ}

private def raw (e : E n) (x : Half e) (t : unitInterval) : E n × ℝ :=
  ((1-(t : ℝ)) • x.val.val.1 + ((t : ℝ)*((1-t)*(1+x.val.val.2))) • e,
    (1-(t : ℝ))*x.val.val.2 - t)

private theorem inner_raw (e : E n) (he : ‖e‖ = 1) (x : Half e) (t : unitInterval) :
    ⟪e,(raw e x t).1⟫_ℝ =
      (1-(t : ℝ))*⟪e,x.val.val.1⟫_ℝ + (t : ℝ)*((1-t)*(1+x.val.val.2)) := by
  simp only [raw, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one]

private theorem raw_ne (e : E n) (he : ‖e‖ = 1) (x : Half e) (t : unitInterval) :
    raw e x t ≠ 0 := by
  intro h
  have hv : (1-(t : ℝ))*x.val.val.2 - t = 0 := congrArg Prod.snd h
  have hx := inner_raw e he x t
  have h₁ : (1-(t : ℝ))*(1+x.val.val.2) = 1 := by linarith
  rw [h, Prod.fst_zero, inner_zero_right, h₁, mul_one] at hx
  have ht : (t : ℝ) = 0 := by
    have hnn := mul_nonneg (sub_nonneg.mpr t.property.2) x.property
    linarith [t.property.1]
  have hz : x.val.val = 0 := by
    simpa [raw, ht] using h
  have hh := x.val.property
  simp [normSq,hz] at hh

private theorem raw_pos (e : E n) (he : ‖e‖ = 1) (x : Half e) (t : unitInterval) :
    0 ≤ ⟪e,(raw e x t).1⟫_ℝ := by
  have hx : 0 ≤ 1 + x.val.val.2 := by
    have hu := x.val.property
    unfold normSq at hu
    nlinarith [sq_nonneg ‖x.val.val.1‖]
  have ht := sub_nonneg.mpr t.property.2
  rw [inner_raw e he]
  exact add_nonneg (mul_nonneg ht x.property)
    (mul_nonneg t.property.1 (mul_nonneg ht hx))

/-- The path stays in the given hemisphere at every time. -/
theorem contract_inside (e : E n) (he : ‖e‖ = 1) :
    ∃ H : Half e × unitInterval → Sphere n, Continuous H ∧
      (∀ x, H (x,0) = x.val) ∧ (∀ x, (H (x,1)).val = (0,-1)) ∧
      (∀ x : Half e, x.val.val = (0,-1) → ∀ t, (H (x,t)).val = (0,-1)) ∧
      ∀ z, 0 ≤ ⟪e,(H z).val.1⟫_ℝ := by
  have hs : normSq ((0 : E n),-1) = 1 := by simp [normSq]
  refine ⟨fun z => ⟨LensNormalize39.normalize (raw e z.1 z.2),
    normSq_normalize (raw_ne e he z.1 z.2)⟩,?_,?_,?_,?_,?_⟩
  · have hx : Continuous (fun z : Half e × unitInterval => z.1.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
    have ht : Continuous (fun z : Half e × unitInterval => (z.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hu := continuous_const (y := (1 : ℝ)) |>.sub ht
    have hr : Continuous (fun z : Half e × unitInterval => raw e z.1 z.2) :=
      ((hu.smul hx.fst).add
        ((ht.mul (hu.mul (continuous_const.add hx.snd))).smul continuous_const)).prodMk
        ((hu.mul hx.snd).sub ht)
    exact (continuous_normalize hr (fun z => raw_ne e he z.1 z.2)).subtype_mk _
  · intro x
    apply Subtype.ext
    have ht : raw e x 0 = x.val.val := by simp [raw]
    exact (congrArg LensNormalize39.normalize ht).trans (normalize_of_unit x.val.property)
  · intro x
    have ht : raw e x 1 = (0,-1) := by simp [raw]
    exact (congrArg LensNormalize39.normalize ht).trans (normalize_of_unit hs)
  · intro x h t
    have ht : raw e x t = (0,-1) := by
      apply Prod.ext
      · simp [raw,h]
      · simp [raw,h]
    exact (congrArg LensNormalize39.normalize ht).trans (normalize_of_unit hs)
  · intro z
    change 0 ≤ ⟪e,(LensNormalize39.normalize (raw e z.1 z.2)).1⟫_ℝ
    rw [LensNormalize39.normalize,Prod.smul_fst,real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (raw_pos e he z.1 z.2)

theorem contract (e : E n) (he : ‖e‖ = 1) :
    let B := {x : Sphere n // 0 ≤ ⟪e,x.val.1⟫_ℝ}
    ∃ H : B × unitInterval → Sphere n, Continuous H ∧
      (∀ x, H (x,0) = x.val) ∧ (∀ x, (H (x,1)).val = (0,-1)) ∧
      ∀ x : B, x.val.val = (0,-1) → ∀ t, (H (x,t)).val = (0,-1) := by
  obtain ⟨H,hH,h₀,h₁,hf,_⟩ := contract_inside e he
  exact ⟨H,hH,h₀,h₁,hf⟩

#print axioms contract_inside
#print axioms contract
end GrossCrossings.Directional.LensHemisphere44
