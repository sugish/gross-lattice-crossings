import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Endpoint labels for local motion planners on quotient coverings

Lift the planned paths starting from the first coordinate upstairs. The label translates
the lifted endpoint to the prescribed second coordinate. No openness of the planning
domain is needed when working on its pullback with the subspace topology.
-/

namespace GrossCrossings.Directional.LensMotionLabel30

variable {S X C : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [CommGroup C] [MulAction C S] {p : S → X}

/-- The unique group element relating two lifts varies locally constantly. -/
theorem exists_local_label (hp : IsQuotientCoveringMap p C)
    {V : Type*} [TopologicalSpace V] {f g : V → S}
    (hf : Continuous f) (hg : Continuous g) (he : ∀ z, p (g z) = p (f z)) :
    ∃ l : V → C, IsLocallyConstant l ∧ ∀ z, l z • f z = g z := by
  have labels : ∀ z, ∃ a : C, a • f z = g z :=
    fun z => hp.apply_eq_iff_mem_orbit.mp (he z)
  choose l hl using labels
  refine ⟨l, IsLocallyConstant.iff_isOpen_fiber.mpr ?_, hl⟩
  intro a
  have ha : Continuous (fun z => a • f z) :=
    (hp.toContinuousConstSMul.continuous_const_smul a).comp hf
  have eq : p ∘ g = p ∘ (fun z => a • f z) := by
    funext z
    exact (he z).trans (hp.map_smul a).symm
  have fiber : l ⁻¹' {a} = {z | g z = a • f z} := by
    ext z
    change l z = a ↔ g z = a • f z
    rw [← hl z]
    exact ⟨fun h => by rw [h], hp.isCancelSMul.right_cancel _ _ _⟩
  rw [fiber]
  exact hp.isCoveringMap.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus hg ha eq

/-- Pulling a continuous motion planner back to the cover produces a locally constant
label. Translating the start by `a` and the target by `b` multiplies the label by
`a⁻¹ * b`. The membership proofs can be chosen independently. -/
theorem exists_motion_label (hp : IsQuotientCoveringMap p C) {U : Set (X × X)}
    (H : U × unitInterval → X) (hH : Continuous H)
    (h0 : ∀ u, H (u, 0) = u.1.1) (h1 : ∀ u, H (u, 1) = u.1.2) :
    ∃ l : {z : S × S // (p z.1, p z.2) ∈ U} → C, IsLocallyConstant l ∧
      ∀ (a b : C) (x y : S) (h : (p x, p y) ∈ U)
        (h' : (p (a • x), p (b • y)) ∈ U),
        l ⟨(a • x, b • y), h'⟩ = (a⁻¹ * b) * l ⟨(x, y), h⟩ := by
  let V := {z : S × S // (p z.1, p z.2) ∈ U}
  let base : V → U := fun z => ⟨(p z.1.1, p z.1.2), z.2⟩
  have hbase : Continuous base :=
    ((hp.continuous.comp continuous_subtype_val.fst).prodMk
      (hp.continuous.comp continuous_subtype_val.snd)).subtype_mk _
  let start : ContinuousMap V S := ⟨fun z => z.1.1, continuous_subtype_val.fst⟩
  let paths : ContinuousMap (unitInterval × V) X :=
    ⟨fun tz => H (base tz.2, tz.1), hH.comp ((hbase.comp continuous_snd).prodMk continuous_fst)⟩
  have init : ∀ z, paths (0, z) = p (start z) := fun z => h0 (base z)
  let F := hp.isCoveringMap.liftHomotopy paths start init
  have proj (t : unitInterval) (z : V) : p (F (t, z)) = H (base z, t) :=
    congr_fun (hp.isCoveringMap.liftHomotopy_lifts paths start init) (t, z)
  have zero (z : V) : F (0, z) = z.1.1 :=
    hp.isCoveringMap.liftHomotopy_zero paths start init z
  let finish : V → S := fun z => F (1, z)
  have hfinish : Continuous finish := F.continuous.comp (continuous_const.prodMk continuous_id)
  have target : Continuous (fun z : V => z.1.2) := continuous_subtype_val.snd
  obtain ⟨l, hl, spec⟩ := exists_local_label hp hfinish target
    (fun z => ((proj 1 z).trans (h1 (base z))).symm)
  refine ⟨l, hl, ?_⟩
  intro a b x y h h'
  let z : V := ⟨(x, y), h⟩
  let z' : V := ⟨(a • x, b • y), h'⟩
  have same : base z' = base z :=
    Subtype.ext (Prod.ext (hp.map_smul a) (hp.map_smul b))
  have hc (w : V) : Continuous (fun t : unitInterval => F (t, w)) :=
    F.continuous.comp (continuous_id.prodMk continuous_const)
  have hc' : Continuous (fun t : unitInterval => a • F (t, z)) :=
    (hp.toContinuousConstSMul.continuous_const_smul a).comp (hc z)
  have translate : finish z' = a • finish z := by
    refine congr_fun (hp.isCoveringMap.eq_of_comp_eq (hc z') hc' ?_ 0 ?_) 1
    · funext t
      change p (F (t, z')) = p (a • F (t, z))
      rw [hp.map_smul, proj, proj, same]
    · rw [zero, zero]
  have mul : l z' * a = b * l z := by
    apply hp.isCancelSMul.right_cancel _ _ (finish z)
    rw [mul_smul, ← translate, spec, mul_smul, spec]
  change l z' = (a⁻¹ * b) * l z
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, mul_comm a, mul]

end GrossCrossings.Directional.LensMotionLabel30
