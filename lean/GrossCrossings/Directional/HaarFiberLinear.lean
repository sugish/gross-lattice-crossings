import GrossCrossings.Directional.HaarFiber
import GrossCrossings.Directional.HaarTorus

/-! # Unit determinant of the completion chart

For fixed first columns x,y the third column is u x + v y + t w, with
w on the vertical axis and det(x,y,w)=1. The excluded chart is null by
two applications of the fact that a proper subspace has zero volume.
-/
namespace GrossCrossings.Directional.HaarFiber
open MeasureTheory Set HaarGroup HaarCone WindowBasis
noncomputable section

theorem ae_minor (x : E 3) (hx : x 0 ≠ 0) :
    ∀ᵐ y : E 3, minor 0 1 x y ≠ 0 := by
  let L : E 3 →ₗ[ℝ] ℝ := {
    toFun := fun y => minor 0 1 x y
    map_add' := by intro y z; simp [minor]; ring
    map_smul' := by intro c y; simp [minor]; ring }
  have h : LinearMap.ker L ≠ ⊤ := by
    intro he
    have hz : axes 3 1 ∈ LinearMap.ker L := by rw [he]; trivial
    rw [LinearMap.mem_ker] at hz
    exact hx (by simpa [L, minor, axes] using hz)
  rw [ae_iff]
  have he : {y : E 3 | ¬ minor 0 1 x y ≠ 0} = (LinearMap.ker L : Set (E 3)) := by
    ext y
    change (¬ minor 0 1 x y ≠ 0) ↔ L y = 0
    exact not_not
  rw [he]
  exact volume.addHaar_submodule _ h

def appendLinear (x y : E 3) : E 3 →ₗ[ℝ] E 3 where
  toFun r := r 0 • x + r 1 • y + (r 2 / minor 0 1 x y) • axes 3 2
  map_add' r s := by
    ext i
    simp
    split <;> ring
  map_smul' c r := by
    ext i
    by_cases h : i = 2 <;> simp [h] <;> ring

theorem det_linear {x y : E 3} (h : minor 0 1 x y ≠ 0) :
    LinearMap.det (appendLinear x y) = 1 := by
  let f : Frame 3 := appendLinear x y ∘ ⇑(axes 3)
  have he : D (axes 3) f = LinearMap.det (appendLinear x y) := by
    change (axes 3).toBasis.det (appendLinear x y ∘ ⇑(axes 3).toBasis) = _
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  have h₀ : f 0 = x := by simp [f, appendLinear, axes]
  have h₁ : f 1 = y := by simp [f, appendLinear, axes]
  have h₂ : f 2 = (minor 0 1 x y)⁻¹ • axes 3 2 := by simp [f, appendLinear, axes]
  rw [← he, expand, h₀, h₁, h₂]
  simp [axes, h]

theorem append_preserving {x y : E 3} (h : minor 0 1 x y ≠ 0) :
    MeasurePreserving (appendLinear x y) volume volume := by
  refine ⟨(appendLinear x y).continuous_of_finiteDimensional.measurable, ?_⟩
  have hd := det_linear h
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hd.trans_ne one_ne_zero), hd]
  simp

theorem D_append {x y : E 3} (h : minor 0 1 x y ≠ 0) (r : E 3) :
    D (axes 3) ![x,y,appendLinear x y r] = r 2 := by
  rw [expand]
  change minor 0 1 x y * appendLinear x y r 2 -
    minor 0 2 x y * appendLinear x y r 1 +
    minor 1 2 x y * appendLinear x y r 0 = _
  simp [appendLinear, axes]
  rw [mul_add, mul_div_cancel₀ _ h]
  unfold minor
  ring

theorem box_append {x y : E 3} (h : minor 0 1 x y ≠ 0) (r : E 3)
    {c : ℝ} (hc : c ≠ 0) :
    c • (![x,y,appendLinear x y r] : Frame 3) ∈ box ↔
      r 0 ∈ Ico 0 1 ∧ r 1 ∈ Ico 0 1 := by
  have he (p q : E 3) : minor 0 1 (c • p) (c • q) = c^2 * minor 0 1 p q := by
    simp [minor]
    ring
  have hs : minor 0 1 (c • x) (c • y) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ hc) h
  have hu : minor 0 1 (appendLinear x y r) y = r 0 * minor 0 1 x y := by
    simp [minor, appendLinear, axes]
    ring
  have hv : minor 0 1 x (appendLinear x y r) = r 1 * minor 0 1 x y := by
    simp [minor, appendLinear, axes]
    ring
  rw [box_top (A := c • ![x,y,appendLinear x y r]) hs]
  change minor 0 1 (c • appendLinear x y r) (c • y) / minor 0 1 (c • x) (c • y) ∈ Ico 0 1 ∧
    minor 0 1 (c • x) (c • appendLinear x y r) / minor 0 1 (c • x) (c • y) ∈ Ico 0 1 ↔ _
  rw [he, he, he, hu, hv, mul_div_mul_left _ _ (pow_ne_zero 2 hc),
    mul_div_mul_left _ _ (pow_ne_zero 2 hc), mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h]

end
end GrossCrossings.Directional.HaarFiber
