import GrossCrossings.Directional.LensJoinModel41
import GrossCrossings.Directional.LensBand37

/-! # Arrays and label translations on a finite join -/

noncomputable section

namespace GrossCrossings.Directional.LensJoinAction41

open LensSphere31 LensJoinModel41 LensWeightJoin41

/-- The valid rows with the subspace topology. -/
abbrev J (p N : ℕ) [Fintype (C p)] := {x : Row p N // Valid x}

/-- Left translation permutes the labels within each row. -/
def perm (p N : ℕ) : C p →* Equiv.Perm (Fin N × C p) where
  toFun a := Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft a)
  map_one' := by
    apply Equiv.ext
    rintro ⟨i, g⟩
    change (i, (1 : C p) * g) = (i, g)
    rw [one_mul]
  map_mul' a b := by
    apply Equiv.ext
    rintro ⟨i, g⟩
    change (i, a * b * g) = (i, a * (b * g))
    rw [mul_assoc]

variable {p N : ℕ}

@[simp] theorem perm_apply (a : C p) (i : Fin N) (g : C p) :
    perm p N a (i, g) = (i, a * g) := rfl

variable [Fintype (C p)]

/-- Regard the two indices as a single vertex index. -/
def arr (x : J p N) (i : Fin N × C p) : ℝ := x.val i.1 i.2

theorem continuous_arr : Continuous (arr (p := p) (N := N)) :=
  continuous_pi fun i => (continuous_apply i.2).comp
    ((continuous_apply i.1).comp continuous_subtype_val)

/-- Translate labels by `a`, so that evaluating at `a * g` recovers the
original weight at `g`. -/
def act (a : C p) (x : J p N) : J p N := by
  refine ⟨fun i g => x.val i (a⁻¹ * g), fun i g => x.property.nonneg i _, ?_, ?_⟩
  · refine Eq.trans ?_ x.property.sum_one
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.mulLeft a⁻¹) (x.val i)
  · intro i g h hg hh
    exact mul_left_cancel (x.property.single i (a⁻¹ * g) (a⁻¹ * h) hg hh)

theorem eqv (a : C p) (x : J p N) : arr (act a x) = arr x ∘ (perm p N a).symm := rfl

@[simp] theorem act_apply (a : C p) (x : J p N) (i : Fin N) (g : C p) :
    (act a x).val i (a * g) = x.val i g := by
  change x.val i (a⁻¹ * (a * g)) = x.val i g
  rw [inv_mul_cancel_left]

theorem continuous_act (a : C p) : Continuous (act (N := N) a) := by
  have h : Continuous (fun x : J p N => (act a x).val) :=
    continuous_pi fun i => continuous_pi fun g =>
      (continuous_apply (a⁻¹ * g)).comp ((continuous_apply i).comp continuous_subtype_val)
  exact h.subtype_mk _

@[simp] theorem act_one (x : J p N) : act 1 x = x := by
  apply Subtype.ext
  funext i g
  change x.val i ((1 : C p)⁻¹ * g) = x.val i g
  rw [inv_one, one_mul]

theorem act_mul (a b : C p) (x : J p N) : act (a * b) x = act a (act b x) := by
  apply Subtype.ext
  funext i g
  change x.val i ((a * b)⁻¹ * g) = x.val i (b⁻¹ * (a⁻¹ * g))
  rw [mul_inv_rev, mul_assoc]

#print axioms continuous_arr
#print axioms eqv
#print axioms act_apply
#print axioms continuous_act
#print axioms act_mul

end GrossCrossings.Directional.LensJoinAction41
