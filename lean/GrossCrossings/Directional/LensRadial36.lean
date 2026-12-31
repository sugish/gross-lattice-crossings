import GrossCrossings.Directional.LensData31
import GrossCrossings.Directional.LensShort31

/-! # Radial extension of a difference map

The extension has norm equal to the product of the input norms. This
identity controls its continuity along both coordinate axes, where a
normalized input need not have a limit.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRadial36

open LensSphere31 LensShort31
open scoped Classical

variable {p n k : ℕ} [NeZero p]

private def extend (F : S n × S n → S k) (x y : E n) : E k :=
  if h : x ≠ 0 ∧ y ≠ 0 then
    (‖x‖ * ‖y‖) • (F (toSphere x h.1, toSphere y h.2) : E k)
  else 0

private theorem extend_norm (F : S n × S n → S k) (x y : E n) :
    ‖extend F x y‖ = ‖x‖ * ‖y‖ := by
  by_cases h : x ≠ 0 ∧ y ≠ 0
  · rw [extend, dif_pos h, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      mem_sphere_zero_iff_norm.mp (F _).property, mul_one]
  · rw [extend, dif_neg h, norm_zero]
    rcases not_and_or.mp h with hx | hy
    · simp [not_ne_iff.mp hx]
    · simp [not_ne_iff.mp hy]

private theorem continuous_extend {F : S n × S n → S k} (hF : Continuous F) :
    Continuous (Function.uncurry (extend F)) := by
  let D : Set (E n × E n) := {z | z.1 ≠ 0 ∧ z.2 ≠ 0}
  have ho : IsOpen D := (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)
  have hc : ContinuousOn (Function.uncurry (extend F)) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hx : Continuous (fun z : D => z.val.1) := continuous_subtype_val.fst
    have hy : Continuous (fun z : D => z.val.2) := continuous_subtype_val.snd
    have hxy := (continuous_toSphere hx (fun z => z.property.1)).prodMk
      (continuous_toSphere hy (fun z => z.property.2))
    have he : D.domRestrict (Function.uncurry (extend F)) = fun z : D =>
        (‖z.val.1‖ * ‖z.val.2‖) •
          (F (toSphere z.val.1 z.property.1, toSphere z.val.2 z.property.2) : E k) := by
      funext z
      exact dif_pos z.property
    rw [he]
    exact (hx.norm.mul hy.norm).smul (continuous_subtype_val.comp (hF.comp hxy))
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ D
  · exact hc.continuousAt (ho.mem_nhds hz)
  · have hz0 : extend F z.1 z.2 = 0 := dif_neg hz
    have hn : Continuous (fun t : E n × E n => ‖extend F t.1 t.2‖) := by
      simp only [extend_norm]
      exact continuous_fst.norm.mul continuous_snd.norm
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    simp only [Function.uncurry, hz0, dist_zero_right]
    have ht := hn.continuousAt (x := z)
    rw [ContinuousAt, hz0, norm_zero] at ht
    exact ht

private theorem sphere_smul (a : C p) {x : E n} (hx : x ≠ 0) :
    toSphere ((a.val : ℂ) • x) (smul_ne_zero a.val.ne_zero hx) =
      a • (toSphere x hx : S n) := by
  apply Subtype.ext
  rw [toSphere_val, smul_val, toSphere_val]
  unfold NormedSpace.normalize
  rw [norm_smul, norm_scalar, one_mul, smul_comm]

private theorem extend_smul {F : S n × S n → S k}
    (he : ∀ (a b : C p) x y, F (a • x, b • y) = (a⁻¹ * b) • F (x, y))
    (a b : C p) (x y : E n) :
    extend F ((a.val : ℂ) • x) ((b.val : ℂ) • y) =
      ((a⁻¹ * b).val : ℂ) • extend F x y := by
  by_cases h : x ≠ 0 ∧ y ≠ 0
  · have h' := And.intro (smul_ne_zero a.val.ne_zero h.1) (smul_ne_zero b.val.ne_zero h.2)
    rw [extend, dif_pos h', extend, dif_pos h, sphere_smul a h.1, sphere_smul b h.2,
      he, smul_val, norm_smul, norm_smul, norm_scalar, norm_scalar, one_mul, one_mul, smul_comm]
  · have h' : ¬ ((a.val : ℂ) • x ≠ 0 ∧ (b.val : ℂ) • y ≠ 0) := by
      simpa only [ne_eq, smul_eq_zero, a.val.ne_zero, b.val.ne_zero, false_or] using h
    rw [extend, dif_neg h', extend, dif_neg h, smul_zero]

/-- Extend to the ambient vector spaces with an exact norm identity. -/
theorem radial_norm (h : LensData31.Difference p n k) :
    ∃ B : E n → E n → E k, Continuous (Function.uncurry B) ∧
      (∀ x y, ‖B x y‖ = ‖x‖ * ‖y‖) ∧
      ∀ (a b : C p) x y, B ((a.val : ℂ) • x) ((b.val : ℂ) • y) =
        ((a⁻¹ * b).val : ℂ) • B x y := by
  obtain ⟨F, hF, he⟩ := h
  exact ⟨extend F, continuous_extend hF, extend_norm F, extend_smul he⟩

theorem radial (h : LensData31.Difference p n k) :
    ∃ B : E n → E n → E k, Continuous (Function.uncurry B) ∧
      (∀ x y, B x y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0) ∧
      ∀ (a b : C p) x y, B ((a.val : ℂ) • x) ((b.val : ℂ) • y) =
        ((a⁻¹ * b).val : ℂ) • B x y := by
  obtain ⟨B, hB, hn, he⟩ := radial_norm h
  refine ⟨B, hB, ?_, he⟩
  intro x y
  rw [← norm_ne_zero_iff, hn]
  exact mul_ne_zero_iff.trans (and_congr norm_ne_zero_iff norm_ne_zero_iff)

#print axioms radial_norm
#print axioms radial

end GrossCrossings.Directional.LensRadial36
