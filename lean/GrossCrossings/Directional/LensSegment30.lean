import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# An equivariant segment on the unit sphere

Normalize the chord between two unit vectors. At its only possible zero,
the midpoint of an antipodal pair, return the first endpoint. This choice
preserves equivariance on the full domain.
-/

noncomputable section
namespace GrossCrossings.Directional.LensSegment

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "S" => Metric.sphere (0 : E) 1

/-- Restrict a linear isometry to the unit sphere. -/
def onSphere (f : E ≃ₗᵢ[ℝ] E) (x : S) : S :=
  ⟨f x, mem_sphere_zero_iff_norm.mpr ((f.norm_map _).trans (norm_eq_of_mem_sphere x))⟩

@[simp]
theorem coe_onSphere (f : E ≃ₗᵢ[ℝ] E) (x : S) : (onSphere f x : E) = f x := rfl

private def chord (z : (S × S) × unitInterval) : E :=
  (1 - (z.2 : ℝ)) • (z.1.1 : E) + (z.2 : ℝ) • (z.1.2 : E)

private theorem chord_ne (z : (S × S) × unitInterval)
    (h : (z.1.1 : E) ≠ -(z.1.2 : E)) : chord z ≠ 0 := by
  intro hz
  unfold chord at hz
  have he := eq_neg_of_add_eq_zero_left hz
  have ht := congrArg norm he
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr z.2.2.2),
    norm_eq_of_mem_sphere, mul_one, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg z.2.2.1, norm_eq_of_mem_sphere, mul_one] at ht
  have hpos : (z.2 : ℝ) ≠ 0 := by linarith only [ht]
  rw [ht, ← smul_neg] at he
  exact h (smul_right_injective E hpos he)

private def radial (x : S) (v : E) : S := by
  classical
  exact if hv : v = 0 then x else
    ⟨NormedSpace.normalize v, mem_sphere_zero_iff_norm.mpr (norm_normalize hv)⟩

private theorem radial_unit (x y : S) : radial x (y : E) = y := by
  apply Subtype.ext
  simp [radial, ne_zero_of_mem_unit_sphere y,
    normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere y)]

private theorem radial_isometry (f : E ≃ₗᵢ[ℝ] E) (x : S) (v : E) :
    (radial (onSphere f x) (f v) : E) = f (radial x v) := by
  by_cases hv : v = 0
  · simp [radial, hv]
  · have hf : f v ≠ 0 := fun h => hv (f.map_eq_zero_iff.mp h)
    simp [radial, hv, hf, NormedSpace.normalize, map_smul]

variable (E) in
/-- A jointly continuous choice of paths on nonantipodal pairs with endpoint
and isometry identities valid even at antipodal pairs. -/
theorem exists_segment :
    ∃ H : (S × S) × unitInterval → S,
      ContinuousOn H {z | (z.1.1 : E) ≠ -(z.1.2 : E)} ∧
      (∀ x y, H ((x, y), 0) = x) ∧ (∀ x y, H ((x, y), 1) = y) ∧
      ∀ (f : E ≃ₗᵢ[ℝ] E) (x y : S) (t : unitInterval),
        (H ((onSphere f x, onSphere f y), t) : E) = f (H ((x, y), t)) := by
  refine ⟨fun z => radial z.1.1 (chord z), ?_, ?_, ?_, ?_⟩
  · apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc : Continuous (chord (E := E)) := by unfold chord; fun_prop
    have hn : ContinuousOn (fun z => NormedSpace.normalize (chord z))
        {z : (S × S) × unitInterval | (z.1.1 : E) ≠ -(z.1.2 : E)} :=
      (hc.norm.continuousOn.inv₀ fun z hz =>
        norm_ne_zero_iff.mpr (chord_ne z hz)).smul hc.continuousOn
    apply hn.congr
    intro z hz
    simp [radial, chord_ne z hz]
  · intro x y
    simp [chord, radial_unit]
  · intro x y
    simp [chord, radial_unit]
  · intro f x y t
    have he : chord ((onSphere f x, onSphere f y), t) = f (chord ((x, y), t)) := by
      simp [chord, map_smul]
    dsimp only
    rw [he]
    exact radial_isometry f x _

end GrossCrossings.Directional.LensSegment
