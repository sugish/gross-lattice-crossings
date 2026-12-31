import GrossCrossings.Directional.LensSphere30
import Mathlib.Tactic.FinCases

/-! # The coordinate inclusion of complex unit spheres

Adding a zero in the last coordinate preserves the scalar action and
opposite pairs of points.
-/

noncomputable section

namespace GrossCrossings.Directional.LensEmbed30

open LensSphere30

private def pad (x : E 2) : E 3 := !₂[x 0, x 1, 0]

private theorem norm_pad (x : E 2) : ‖pad x‖ = ‖x‖ := by
  simp [pad, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem continuous_pad : Continuous pad := by
  have h : Continuous (fun x : E 2 => (![x 0, x 1, 0] : Fin 3 → ℂ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0
    · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1
    · exact continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp h

/-- Include the unit sphere in the first two complex coordinates. -/
def embed (x : S 2) : S 3 :=
  ⟨pad x, mem_sphere_zero_iff_norm.mpr
    ((norm_pad x).trans (mem_sphere_zero_iff_norm.mp x.property))⟩

theorem continuous_embed : Continuous embed :=
  (continuous_pad.comp continuous_subtype_val).subtype_mk _

theorem embed_smul (c : C) (x : S 2) : embed (c • x) = c • embed x := by
  apply Subtype.ext
  change pad ((c.val : ℂ) • (x : E 2)) = (c.val : ℂ) • pad (x : E 2)
  ext i : 1
  fin_cases i <;> simp [pad]

theorem embed_neg (x y : S 2) (h : (x : E 2) = -(y : E 2)) :
    (embed x : E 3) = -(embed y : E 3) := by
  change pad (x : E 2) = -pad (y : E 2)
  rw [h]
  ext i : 1
  fin_cases i <;> simp [pad]

#print axioms continuous_embed
#print axioms embed_smul
#print axioms embed_neg

end GrossCrossings.Directional.LensEmbed30
