import GrossCrossings.Directional.LensJoinDomain43
import GrossCrossings.Directional.LensOrbitFold40

/-!
# Folding a sparse nullhomotopy on a join skeleton

The initial orbit fold specifies the map to be contracted. Translation
preserves the dimension of a face, so folding at every time preserves the
prescribed south-pole values on the lower skeleton.
-/

namespace GrossCrossings.Directional.LensFoldNull43

open LensSphere31 LensNormalize39 LensJoinDim41 LensFactorLift42
open LensJoinDomain43 LensOrbitFold40

/-- A sparse homotopy upstairs gives an invariant relative nullhomotopy
of its initial orbit fold. The input homotopy need not be invariant. -/
theorem fold_null {p N k n s : ℕ} [Fintype (C p)]
    {H : K p N k × unitInterval → E n × ℝ} {f : K p N k → E n × ℝ}
    (hc : Continuous H) (hu : ∀ z, normSq (H z) = 1)
    (hs : ∀ t, Sparse (C p) (fun x => H (x,t)))
    (h1 : ∀ x, H (x,1) = (0,-1))
    (hr : ∀ x, dim x.val.val ≤ s → ∀ t, H (x,t) = (0,-1))
    (h0 : ∀ x, fold (C p) (fun y => H (y,0)) x = f x) :
    ∃ L : K p N k × unitInterval → E n × ℝ,
      Continuous L ∧ (∀ z, normSq (L z) = 1) ∧
      (∀ (a : C p) x t, L (translate a x,t) = L (x,t)) ∧
      (∀ x, L (x,0) = f x) ∧ (∀ x, L (x,1) = (0,-1)) ∧
      ∀ x, dim x.val.val ≤ s → ∀ t, L (x,t) = (0,-1) := by
  refine ⟨foldTime (C p) H, continuous_time _ _ hc, time_sphere _ _ hu hs,
    time_invariant _ _, h0, fun x => time_south _ _ x 1 (fun a => h1 _), ?_⟩
  intro x hx t
  exact time_south (C p) H x t (fun a =>
    hr (translate a x) ((dim_act a x.val).trans_le hx) t)

#print axioms fold_null

end GrossCrossings.Directional.LensFoldNull43
