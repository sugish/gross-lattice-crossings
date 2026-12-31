import GrossCrossings.Directional.LensSplit33
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Adding a common complement to a family of intertwiners

Extend the splitting maps by the identity on the first block. The enlarged
map applies the original isomorphism on the image of the embedding and the
identity on the kernel of the retraction.
-/

noncomputable section

namespace GrossCrossings.Directional.LensComplement33

open LensSphere31 LensRep33

private abbrev V (p : ℕ) (I : Type) := (Fin p ⊕ I) → ℂ

variable {p : ℕ} {I J : Type}

private def liftMap (f : (I → ℂ) →ₗ[ℂ] (J → ℂ)) : V p I →ₗ[ℂ] V p J where
  toFun v := Sum.elim (fun i => v (.inl i)) (f (fun i => v (.inr i)))
  map_add' v u := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (map_add f (fun i => v (.inr i)) (fun i => u (.inr i))) i
  map_smul' z v := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (map_smul f z (fun i => v (.inr i))) i

private theorem lift_continuous (f : S p → ((I → ℂ) →ₗ[ℂ] (J → ℂ)))
    (hf : Continuous (fun z : S p × (I → ℂ) => f z.1 z.2)) :
    Continuous (fun z : S p × V p I => liftMap (p := p) (f z.1) z.2) := by
  have hr : Continuous (fun z : S p × V p I => (z.1, fun i : I => z.2 (.inr i))) :=
    continuous_fst.prodMk (continuous_pi fun i =>
      (continuous_apply (Sum.inr i)).comp continuous_snd)
  apply continuous_pi
  intro i
  cases i with
  | inl i =>
    change Continuous (fun z : S p × V p I => z.2 (.inl i))
    exact (continuous_apply (Sum.inl i)).comp continuous_snd
  | inr i => exact (continuous_apply i).comp (hf.comp hr)

private theorem lift_act {a : I → ℕ} {b : J → ℕ} (c : Fin p → ℕ) {z : ℂ}
    {f f' : (I → ℂ) →ₗ[ℂ] (J → ℂ)}
    (hf : ∀ v, f' (act a z v) = act b z (f v)) (v : V p I) :
    liftMap f' (act (Sum.elim c a) z v) = act (Sum.elim c b) z (liftMap f v) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact congrFun (hf (fun j => v (.inr j))) i

private theorem act_trivial (z : ℂ) (v : I → ℂ) : act (fun _ => 0) z v = v := by
  funext i
  simp [act]

/-- Replace the common summand by a trivial one after adjoining its complement. -/
theorem complement {p : ℕ} [NeZero p] {I : Type} [Fintype I] (a : I → ℕ)
    (h : Rel p (Sum.elim (fun _ : Fin p => 0) a) (Sum.elim (fun _ : Fin p => 1) a)) :
    Rel p (Sum.elim (fun _ : Fin p => 0) (fun _ : I × Fin p => 0))
      (Sum.elim (fun _ : Fin p => 1) (fun _ : I × Fin p => 0)) := by
  obtain ⟨U, cu, hU⟩ := h
  obtain ⟨E, R, ce, cr, hRE, hE, hR⟩ := LensSplit33.split (p := p) a
  let e := fun x => liftMap (p := p) (E x)
  let r := fun x => liftMap (p := p) (R x)
  have re (x : S p) (v : V p I) : r x (e x v) = v := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (hRE x (fun j => v (.inr j))) i
  let A (x : S p) : V p (I × Fin p) →ₗ[ℂ] V p (I × Fin p) :=
    (e x).comp ((U x).toLinearMap.comp (r x)) + (LinearMap.id - (e x).comp (r x))
  have hA (x : S p) (v : V p (I × Fin p)) :
      A x v = e x (U x (r x v)) + (v - e x (r x v)) := rfl
  have inj (x : S p) : Function.Injective (A x) := by
    intro v u huv
    have proj (w : V p (I × Fin p)) : r x (A x w) = U x (r x w) := by
      rw [hA, map_add, map_sub, re, re, sub_self, add_zero]
    have hru := congrArg (r x) huv
    rw [proj, proj] at hru
    rw [hA, hA, (U x).injective hru] at huv
    exact sub_left_inj.mp (add_left_cancel huv)
  refine ⟨fun x => LinearEquiv.ofInjectiveEndo (A x) (inj x), ?_, ?_⟩
  · simp only [LinearEquiv.coe_ofInjectiveEndo, hA]
    have ce' := lift_continuous E ce
    have cr' := lift_continuous R cr
    exact (ce'.comp (continuous_fst.prodMk (cu.comp (continuous_fst.prodMk cr')))).add
      (continuous_snd.sub (ce'.comp (continuous_fst.prodMk cr')))
  · intro w x v
    have hr : ∀ y, R (w • x) (act (fun _ => 0) (w.val : ℂ) y) =
        act a (w.val : ℂ) (R x y) := by
      intro y
      rw [act_trivial, hR]
    have he : ∀ y, E (w • x) (act a (w.val : ℂ) y) =
        act (fun _ => 0) (w.val : ℂ) (E x y) := by
      intro y
      rw [act_trivial, hE]
    simp only [LinearEquiv.coe_ofInjectiveEndo, hA, e, r]
    rw [lift_act _ hr, hU, lift_act _ he, lift_act _ he]
    funext i
    cases i <;> simp [act, liftMap]

#print axioms complement

end GrossCrossings.Directional.LensComplement33
