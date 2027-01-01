import GrossCrossings.Directional.LensInverse44
import GrossCrossings.Directional.LensBinary44

/-!
# A relative inverse for maps on the product skeleton

Pull back the pointed reflection construction along a representative.
The same pullback gives both its deformation and the cancellation, so
all stages are invariant under both actions and fixed on the lower skeleton.
-/

noncomputable section

namespace GrossCrossings.Directional.LensBasedInverse44

open LensSphere31 LensTargetBalls43 LensInverse44 LensProductDomain43
open LensBased44 LensBinary44

variable {p N m n s : ℕ} [Fintype (C p)]

private def point (f : Rep p N m n s) (x : B p N m) : Sphere n :=
  ⟨f.val x, f.unit x⟩

private theorem continuous_point (f : Rep p N m n s) : Continuous (point f) :=
  f.cont.subtype_mk _

private theorem point_left (f : Rep p N m n s) (a : C p) (x : B p N m) :
    point f (a • x) = point f x :=
  Subtype.ext (f.left a x)

private theorem point_right (f : Rep p N m n s) (a : C p) (x : B p N m) :
    point f (right a x) = point f x :=
  Subtype.ext (f.rightInv a x)

/-- The endpoint of a pointed deformation is a representative after pullback. -/
private def endpoint (f : Rep p N m n s) {A : Sphere n × unitInterval → E n × ℝ}
    (h : Based A) : Rep p N m n s where
  val x := A (point f x,1)
  cont := h.1.comp ((continuous_point f).prodMk continuous_const)
  unit x := h.2.1 (point f x,1)
  left a x := congrArg (fun z => A (z,1)) (point_left f a x)
  rightInv a x := congrArg (fun z => A (z,1)) (point_right f a x)
  low x hx := h.2.2 (point f x) (f.low x hx) 1

private theorem pullback (f : Rep p N m n s) {A : Sphere n × unitInterval → E n × ℝ}
    (h : Based A) {g u : Rep p N m n s}
    (h0 : ∀ x, A (point f x,0) = g.val x)
    (h1 : ∀ x, A (point f x,1) = u.val x) : Rel g u := by
  refine ⟨fun z => A (point f z.1,z.2),
    h.1.comp (((continuous_point f).comp continuous_fst).prodMk continuous_snd),
    fun z => h.2.1 _, ?_, ?_, h0, h1, fun x hx => h.2.2 (point f x) (f.low x hx)⟩
  · intro a x t
    exact congrArg (fun z => A (z,t)) (point_left f a x)
  · intro a x t
    exact congrArg (fun z => A (z,t)) (point_right f a x)

/-- The inverse obtained from a pointed deformation stays south wherever
the original representative is south. -/
theorem inverse_supported (hn : 0 < n) (f : Rep p N m n s) :
    ∃ u v : Rep p N m n s, ∃ h : Apart u v,
      Rel f u ∧ Rel (fold u v h) (base p N m n s) ∧
        ∀ x, f.val x = (0,-1) → v.val x = (0,-1) := by
  let e : E n := EuclideanSpace.single ⟨0,hn⟩ (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨A,B,D,hA,hB,hD,h0,_,hsep,hfold,hend⟩ := LensInverse44.inverse e he
  let u := endpoint f hA
  let v := endpoint f hB
  have h : Apart u v := fun x => hsep (point f x)
  exact ⟨u,v,h,pullback f hA (fun x => h0 _) (fun x => rfl),
    pullback f hD (fun x => hfold _) (fun x => hend _),
    fun x hx => hB.2.2 (point f x) hx 1⟩

/-- A representative can be moved apart from an inverse, and the fold
of the resulting pair is relatively nullhomotopic. -/
theorem inverse (hn : 0 < n) (f : Rep p N m n s) :
    ∃ u v : Rep p N m n s, ∃ h : Apart u v,
      Rel f u ∧ Rel (fold u v h) (base p N m n s) := by
  obtain ⟨u,v,h,hu,hv,_⟩ := inverse_supported hn f
  exact ⟨u,v,h,hu,hv⟩

#print axioms inverse_supported
#print axioms inverse

end GrossCrossings.Directional.LensBasedInverse44
