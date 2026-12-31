import GrossCrossings.Directional.LensProductDomain43
import GrossCrossings.Directional.LensOrbitFold40

/-!
# Orbit folding relative to a product sublevel

Fold the first label action at each time. The second action commutes
with the first, so a right invariant input remains right invariant.
Translation of the first set of labels preserves the total dimension.
-/

namespace GrossCrossings.Directional.LensPairFold43

open LensSphere31 LensJoinDim41 LensNormalize39 LensProductDomain43 LensOrbitFold40

variable {p N k n s : ℕ} [Fintype (C p)]
  {H : B p N k × unitInterval → E n × ℝ} {f : B p N k → E n × ℝ}

theorem fold_right (hr : ∀ (a : C p) x t, H (right a x,t) = H (x,t))
    (a : C p) (x : B p N k) (t : unitInterval) :
    foldTime (C p) H (right a x,t) = foldTime (C p) H (x,t) := by
  unfold foldTime fold
  congr 1
  exact Finset.sum_congr rfl fun b _ => congrArg (· - e n) (hr a (b • x) t)

theorem fold_low (hl : ∀ x : B p N k, dim x.val.1.val + dim x.val.2.val ≤ s →
    ∀ t, H (x,t) = e n) (x : B p N k) (hx : dim x.val.1.val + dim x.val.2.val ≤ s)
    (t : unitInterval) : foldTime (C p) H (x,t) = e n := by
  refine time_south (C p) H x t fun b => hl (b • x) ?_ t
  rw [LensProductDomain43.smul_val,LensFactorLift42.dim_act]
  exact hx

theorem lift (hc : Continuous H) (hu : ∀ z, normSq (H z) = 1)
    (hr : ∀ (a : C p) x t, H (right a x,t) = H (x,t))
    (hs : ∀ t, Sparse (C p) (fun x => H (x,t)))
    (h1 : ∀ x, H (x,1) = e n)
    (hl : ∀ x : B p N k, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, H (x,t) = e n)
    (h0 : ∀ x, fold (C p) (fun y => H (y,0)) x = f x) :
    ∃ L : B p N k × unitInterval → E n × ℝ, Continuous L ∧
      (∀ z, normSq (L z) = 1) ∧
      (∀ (a : C p) x t, L (a • x,t) = L (x,t)) ∧
      (∀ (a : C p) x t, L (right a x,t) = L (x,t)) ∧
      (∀ x, L (x,0) = f x) ∧ (∀ x, L (x,1) = e n) ∧
      ∀ x : B p N k, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, L (x,t) = e n :=
  ⟨foldTime (C p) H,continuous_time (C p) H hc,time_sphere (C p) H hu hs,
    time_invariant (C p) H,fold_right hr,h0,
    fun x => time_south (C p) H x 1 fun b => h1 (b • x),fold_low hl⟩

#print axioms fold_right
#print axioms fold_low
#print axioms lift

end GrossCrossings.Directional.LensPairFold43
