import GrossCrossings.Directional.LensMirror44
import GrossCrossings.Directional.LensHemisphere44
import GrossCrossings.Directional.LensShiftCap44

/-!
# Pointed cancellation of the identity against a single real reflection

Move each of the two maps into disjoint supports. Their fold is the endpoint
of the same shift applied to the absolute value across the mirror. Contract
this absolute value in the closed positive hemisphere and apply the endpoint
map along that contraction.
-/

namespace GrossCrossings.Directional.LensInverse44

open LensSphere31 LensNormalize39 LensTargetBalls43 LensMirror44 LensHemisphere44
open scoped InnerProductSpace

variable {n : ℕ}

/-- A continuous deformation on the sphere that fixes the south pole. -/
def Based (F : Sphere n × unitInterval → E n × ℝ) : Prop :=
  Continuous F ∧ (∀ z, normSq (F z) = 1) ∧
  ∀ x : Sphere n, x.val = (0,-1) → ∀ t, F (x,t) = (0,-1)

private theorem cancel_left (z : E n × ℝ) : (0,-1) + z + (0,1) = z := by
  apply Prod.ext <;> simp

private theorem cancel_right (z : E n × ℝ) : z + (0,-1) + (0,1) = z := by
  rw [add_comm z, cancel_left]

/-- The two endpoint maps can be folded without overlap. Their fold
is pointed nullhomotopic through sphere-valued maps. -/
theorem inverse (e : E n) (he : ‖e‖ = 1) :
    ∃ A B D : Sphere n × unitInterval → E n × ℝ,
      Based A ∧ Based B ∧ Based D ∧
      (∀ x, A (x,0) = x.val) ∧
      (∀ x, B (x,0) = (reflect e he x).val) ∧
      (∀ x, A (x,1) = (0,-1) ∨ B (x,1) = (0,-1)) ∧
      (∀ x, D (x,0) = A (x,1) + B (x,1) + (0,1)) ∧
      ∀ x, D (x,1) = (0,-1) := by
  obtain ⟨A,hA,hu,h0,hf,hs⟩ := LensShiftCap44.shift e he
  obtain ⟨H,hH,hH0,hH1,hHf,_⟩ := contract_inside e he
  let B (z : Sphere n × unitInterval) := A (reflect e he z.1,z.2)
  let q (x : Sphere n) : Half e := ⟨absolute e he x, absolute_nonneg e he x⟩
  let D (z : Sphere n × unitInterval) := A (H (q z.1,z.2),1)
  have hq : Continuous q := (continuous_absolute e he).subtype_mk _
  have hB : Based B :=
    ⟨hA.comp (((continuous_reflect e he).comp continuous_fst).prodMk continuous_snd),
      fun z => hu _, fun x hx => hf _ (reflect_south e he x hx)⟩
  have hD : Based D := by
    refine ⟨hA.comp ((hH.comp ((hq.comp continuous_fst).prodMk continuous_snd)).prodMk
      continuous_const), fun z => hu _, ?_⟩
    intro x hx t
    exact hf _ (hHf (q x) (absolute_south e he x hx) t) 1
  have hneg (x : Sphere n) (hx : 0 ≤ ⟪e,x.val.1⟫_ℝ) : B (x,1) = (0,-1) :=
    hs (reflect e he x) (by rw [inner_reflect]; exact neg_nonpos.mpr hx)
  refine ⟨A, B, D, ⟨hA, hu, hf⟩, hB, hD, h0, fun x => h0 _, ?_, ?_, ?_⟩
  · intro x
    exact (le_total ⟪e,x.val.1⟫_ℝ 0).imp (hs x) (hneg x)
  · intro x
    change A (H (q x,0),1) = _
    rw [hH0]
    change A (absolute e he x,1) = _
    rcases le_total ⟪e,x.val.1⟫_ℝ 0 with hx | hx
    · rw [absolute_of_nonpos e he x hx, hs x hx, cancel_left]
    · rw [absolute_of_nonneg e he x hx, hneg x hx, cancel_right]
  · intro x
    exact hf _ (hH1 (q x)) 1

#print axioms inverse

end GrossCrossings.Directional.LensInverse44
