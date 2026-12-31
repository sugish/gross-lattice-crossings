import Mathlib.Analysis.Normed.Module.Normalize

/-!
# Short normalized vectors and antipodal avoidance

These statements use the norm alone. No choice of an inner product is required.
-/

noncomputable section

namespace GrossCrossings.Directional.LensShort31

open NormedSpace

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0 : E) 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open unit ball about a unit vector misses both the origin and
the ray in the opposite direction. -/
theorem short {u : Sphere E} {z : E} (h : dist z (u : E) < 1) :
    z ≠ 0 ∧ (u : E) ≠ -normalize z := by
  have hz : z ≠ 0 := by
    intro hzero
    rw [hzero, dist_zero_left, mem_sphere_zero_iff_norm.mp u.property] at h
    exact lt_irrefl _ h
  refine ⟨hz, ?_⟩
  intro hu
  have hsub : z - (u : E) = (‖z‖ + 1) • normalize z := by
    rw [hu, sub_neg_eq_add, add_smul, one_smul, norm_smul_normalize]
  rw [dist_eq_norm, hsub, norm_smul, norm_normalize hz, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) zero_le_one)] at h
  exact (le_add_of_nonneg_left (norm_nonneg z)).not_gt h

/-- If the real line through z misses v, its normalized vector is not
antipodal to v. -/
theorem avoid {v : Sphere E} {z : E} (h : ∀ t : ℝ, t • z ≠ (v : E)) :
    normalize z ≠ -(v : E) := by
  intro he
  apply h (-‖z‖⁻¹)
  rw [neg_smul]
  exact neg_eq_iff_eq_neg.mpr he

/-- Normalize a nonzero vector as a point of the unit sphere. -/
def toSphere (z : E) (hz : z ≠ 0) : Sphere E :=
  ⟨normalize z, mem_sphere_zero_iff_norm.mpr (norm_normalize hz)⟩

@[simp] theorem toSphere_val (z : E) (hz : z ≠ 0) :
    (toSphere z hz : E) = normalize z := rfl

theorem continuous_toSphere {X : Type*} [TopologicalSpace X] {f : X → E}
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    Continuous (fun x => toSphere (f x) (hne x)) :=
  ((hf.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hne x)).smul hf).subtype_mk _

#print axioms short
#print axioms avoid
#print axioms continuous_toSphere

end GrossCrossings.Directional.LensShort31
