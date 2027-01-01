import GrossCrossings.Directional.LensAddition44
import GrossCrossings.Directional.LensHomotopy42

/-!
# Raising a relative representative on the product skeleton

A contraction of its restriction, invariant under both cyclic actions,
extends to a deformation on the original domain. Its endpoint is south
on the larger prescribed sublevel. The construction does not require a
group law on the classes or a dimension bound on the target.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRaiseClass44

open LensSphere31 LensNormalize39 LensProductDomain43 LensJoinDim41 LensBased44 LensBinary44
open LensJoinAction41

variable {p N m k n s : ℕ} [Fintype (C p)]

def incl (h : k ≤ m) (x : B p N k) : B p N m := ⟨x.val,x.property.trans h⟩

local instance : MulAction (C p × C p) (B p N m) where
  smul a x := a.1 • right a.2 x
  one_smul x := Subtype.ext (Prod.ext (act_one x.val.1) (act_one x.val.2))
  mul_smul a b x :=
    Subtype.ext (Prod.ext (act_mul a.1 b.1 x.val.1) (act_mul a.2 b.2 x.val.2))

local instance : ContinuousConstSMul (C p × C p) (B p N m) where
  continuous_const_smul a := (continuous_right a.2).const_smul a.1

private theorem left_action (a : C p) (x : B p N m) :
    (a,(1 : C p)) • x = a • x :=
  Subtype.ext (Prod.ext rfl (act_one x.val.2))

private theorem right_action (a : C p) (x : B p N m) :
    ((1 : C p),a) • x = right a x :=
  Subtype.ext (Prod.ext (act_one x.val.1) rfl)

private theorem preserved (a : C p × C p) (x : B p N m) :
    dim (a • x).val.1.val + dim (a • x).val.2.val =
      dim x.val.1.val + dim x.val.2.val :=
  congrArg₂ Nat.add (LensFactorLift42.dim_act a.1 x.val.1) (LensFactorLift42.dim_act a.2 x.val.2)

theorem raise (h : k ≤ m) (hsk : s ≤ k) (f : Rep p N m n s)
    (H : B p N k × unitInterval → E n × ℝ)
    (hH : Continuous H) (hu : ∀ z, normSq (H z) = 1)
    (hL : ∀ (a : C p) x t, H (a • x,t) = H (x,t))
    (hR : ∀ a x t, H (right a x,t) = H (x,t))
    (h0 : ∀ x, H (x,0) = f.val (incl h x)) (h1 : ∀ x, H (x,1) = (0,-1))
    (hrel : ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, H (x,t) = (0,-1)) :
    ∃ g : Rep p N m n s, Rel f g ∧
      ∀ x, dim x.val.1.val + dim x.val.2.val ≤ k → g.val x = (0,-1) := by
  classical
  let A : Set (B p N m) := {x | dim x.val.1.val + dim x.val.2.val ≤ k}
  have hA : IsClosed A := LensJoinSublevel41.isClosed_add_dim_le
    (continuous_subtype_val.comp continuous_subtype_val.fst)
    (continuous_subtype_val.comp continuous_subtype_val.snd) k
  have hi : ∀ a : C p × C p, ∀ x ∈ A, a • x ∈ A :=
    fun a x hx => (preserved a x).trans_le hx
  let lower (x : B p N m) (hx : x ∈ A) : B p N k := ⟨x.val,hx⟩
  let J (z : B p N m × unitInterval) :=
    if hz : z.1 ∈ A then H (lower z.1 hz,z.2) else 0
  have hJ (x : B p N m) (hx : x ∈ A) (t : unitInterval) :
      J (x,t) = H (lower x hx,t) := dif_pos hx
  have hc : ContinuousOn J {z | z.1 ∈ A} := by
    let D : Set (B p N m × unitInterval) := {z | z.1 ∈ A}
    let u (z : D) : B p N k × unitInterval := (lower z.val.1 z.property,z.val.2)
    have hcu : Continuous u :=
      ((continuous_subtype_val.comp continuous_subtype_val.fst).subtype_mk _).prodMk
        continuous_subtype_val.snd
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hH.comp hcu).congr fun z => (hJ z.val.1 z.property z.val.2).symm
  have hv : ∀ x ∈ A, ∀ t, normSq (J (x,t)) = 1 := by
    intro x hx t
    rw [hJ x hx t]
    exact hu _
  have hiJ : ∀ (a : C p × C p) x, x ∈ A → ∀ t, J (a • x,t) = J (x,t) := by
    intro a x hx t
    rw [hJ _ (hi a x hx),hJ x hx]
    exact (hL a.1 (right a.2 (lower x hx)) t).trans (hR a.2 (lower x hx) t)
  have hif (a : C p × C p) (x : B p N m) : f.val (a • x) = f.val x :=
    (f.left a.1 (right a.2 x)).trans (f.rightInv a.2 x)
  have hJ0 : ∀ x ∈ A, J (x,0) = f.val x :=
    fun x hx => (hJ x hx 0).trans (h0 (lower x hx))
  obtain ⟨K,hK,hKu,hKi,hK0,hKA⟩ :=
    LensHomotopy42.extend hA hi f.cont f.unit hif hc hv hiJ hJ0
  have hKl (a : C p) (x : B p N m) (t : unitInterval) : K (a • x,t) = K (x,t) := by
    rw [← left_action a x,hKi]
  have hKr (a : C p) (x : B p N m) (t : unitInterval) : K (right a x,t) = K (x,t) := by
    rw [← right_action a x,hKi]
  have hKs (x : B p N m) (hx : dim x.val.1.val + dim x.val.2.val ≤ s) (t : unitInterval) :
      K (x,t) = (0,-1) := by
    have hxa : x ∈ A := hx.trans hsk
    exact ((hKA x hxa t).trans (hJ x hxa t)).trans (hrel (lower x hxa) hx t)
  let g : Rep p N m n s :=
    { val := fun x => K (x,1)
      cont := hK.comp (continuous_id.prodMk continuous_const)
      unit := fun x => hKu (x,1)
      left := fun a x => hKl a x 1
      rightInv := fun a x => hKr a x 1
      low := fun x hx => hKs x hx 1 }
  refine ⟨g,⟨K,hK,hKu,hKl,hKr,hK0,fun _ => rfl,hKs⟩,?_⟩
  intro x hx
  exact ((hKA x hx 1).trans (hJ x hx 1)).trans (h1 (lower x hx))

/-- This version works with any restriction representative having the
specified values, irrespective of how the restriction map is packaged. -/
theorem raise_of_rel (h : k ≤ m) (hsk : s ≤ k) (f : Rep p N m n s)
    (u : Rep p N k n s) (hu : ∀ x, u.val x = f.val (incl h x))
    (hrel : Rel u (base p N k n s)) :
    ∃ g : Rep p N m n s, Rel f g ∧
      ∀ x, dim x.val.1.val + dim x.val.2.val ≤ k → g.val x = (0,-1) := by
  obtain ⟨H,hH,hv,hL,hR,h0,h1,hl⟩ := hrel
  exact raise h hsk f H hH hv hL hR (fun x => (h0 x).trans (hu x)) h1 hl

#print axioms raise
#print axioms raise_of_rel

end GrossCrossings.Directional.LensRaiseClass44
