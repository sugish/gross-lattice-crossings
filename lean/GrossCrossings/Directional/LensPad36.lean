import GrossCrossings.Directional.LensPad33
import GrossCrossings.Directional.LensComplement33

/-!
# Stabilization for an arbitrary character and rank

The rank P and the weight t are independent of the group order c.
The maps below extend the splitting of LensSplit33 by the identity
on P coordinates.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPad36

open LensSphere31 LensRep33 Polynomial

private theorem common {c P t : ℕ} [NeZero c]
    (h : Realizes c ((P : ℤ[X]) * (X ^ t - 1))) :
    ∃ (I : Type) (_ : Fintype I) (a : I → ℕ),
      Rel c (Sum.elim (fun _ : Fin P => 0) a) (Sum.elim (fun _ : Fin P => t) a) := by
  obtain ⟨I, J, hI, hJ, a, b, hab, hmark⟩ := h
  let left : Fin P → ℕ := fun _ => 0
  let right : Fin P → ℕ := fun _ => t
  have heq : mark (Sum.elim left b) = mark (Sum.elim right a) := by
    unfold left right
    rw [mark_sum, mark_sum, mark_const, mark_const, pow_zero, mul_one,
      show mark b = (P : ℤ[X]) * (X ^ t - 1) + mark a from sub_eq_iff_eq_add.mp hmark]
    ring
  obtain ⟨e, he⟩ := equiv_of_mark _ _ heq
  exact ⟨I, hI, a, ((Rel.refl left).sum hab).trans (Rel.equiv e he)⟩

private abbrev V (P : ℕ) (I : Type) := (Fin P ⊕ I) → ℂ

variable {c P : ℕ} {I J : Type}

private def liftMap (f : (I → ℂ) →ₗ[ℂ] (J → ℂ)) : V P I →ₗ[ℂ] V P J where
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

private theorem lift_continuous (f : S c → ((I → ℂ) →ₗ[ℂ] (J → ℂ)))
    (hf : Continuous (fun z : S c × (I → ℂ) => f z.1 z.2)) :
    Continuous (fun z : S c × V P I => liftMap (P := P) (f z.1) z.2) := by
  have hr : Continuous (fun z : S c × V P I => (z.1, fun i : I => z.2 (.inr i))) :=
    continuous_fst.prodMk (continuous_pi fun i =>
      (continuous_apply (Sum.inr i)).comp continuous_snd)
  apply continuous_pi
  intro i
  cases i with
  | inl i =>
    change Continuous (fun z : S c × V P I => z.2 (.inl i))
    exact (continuous_apply (Sum.inl i)).comp continuous_snd
  | inr i => exact (continuous_apply i).comp (hf.comp hr)

private theorem lift_act {a : I → ℕ} {b : J → ℕ} (c : Fin P → ℕ) {z : ℂ}
    {f f' : (I → ℂ) →ₗ[ℂ] (J → ℂ)}
    (hf : ∀ v, f' (act a z v) = act b z (f v)) (v : V P I) :
    liftMap f' (act (Sum.elim c a) z v) = act (Sum.elim c b) z (liftMap f v) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact congrFun (hf (fun j => v (.inr j))) i

private theorem act_trivial (z : ℂ) (v : I → ℂ) : act (fun _ => 0) z v = v := by
  funext i
  simp [act]

private theorem complement {c P t : ℕ} [NeZero c] {I : Type} [Fintype I] (a : I → ℕ)
    (h : Rel c (Sum.elim (fun _ : Fin P => 0) a) (Sum.elim (fun _ : Fin P => t) a)) :
    Rel c (Sum.elim (fun _ : Fin P => 0) (fun _ : I × Fin c => 0))
      (Sum.elim (fun _ : Fin P => t) (fun _ : I × Fin c => 0)) := by
  obtain ⟨U, cu, hU⟩ := h
  obtain ⟨E, R, ce, cr, hRE, hE, hR⟩ := LensSplit33.split (p := c) a
  let e := fun x => liftMap (P := P) (E x)
  let r := fun x => liftMap (P := P) (R x)
  have re (x : S c) (v : V P I) : r x (e x v) = v := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact congrFun (hRE x (fun j => v (.inr j))) i
  let A (x : S c) : V P (I × Fin c) →ₗ[ℂ] V P (I × Fin c) :=
    (e x).comp ((U x).toLinearMap.comp (r x)) + (LinearMap.id - (e x).comp (r x))
  have hA (x : S c) (v : V P (I × Fin c)) :
      A x v = e x (U x (r x v)) + (v - e x (r x v)) := rfl
  have inj (x : S c) : Function.Injective (A x) := by
    intro v u huv
    have proj (w : V P (I × Fin c)) : r x (A x w) = U x (r x w) := by
      rw [hA, map_add, map_sub, re, re, sub_self, add_zero]
    have hru := congrArg (r x) huv
    rw [proj, proj] at hru
    rw [hA, hA, (U x).injective hru] at huv
    exact sub_left_inj.mp (add_left_cancel huv)
  refine ⟨fun x => LinearEquiv.ofInjectiveEndo (A x) (inj x), ?_, ?_⟩
  · simp only [LinearEquiv.coe_ofInjectiveEndo, hA]
    have ce' := lift_continuous (P := P) E ce
    have cr' := lift_continuous (P := P) R cr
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

/-- A virtual relation at weight t has a representative with trivial stabilization. -/
theorem stabilize {c P t : ℕ} [NeZero c]
    (h : Realizes c ((P : ℤ[X]) * (X ^ t - 1))) :
    ∃ (J : Type) (_ : Fintype J),
      Rel c (Sum.elim (fun _ : Fin P => 0) (fun _ : J => 0))
        (Sum.elim (fun _ : Fin P => t) (fun _ : J => 0)) := by
  obtain ⟨I, hI, a, ha⟩ := common h
  exact ⟨I × Fin c, inferInstance, complement a ha⟩

#print axioms stabilize

end GrossCrossings.Directional.LensPad36
