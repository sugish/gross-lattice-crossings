import GrossCrossings.Directional.LensFactorLift42
import GrossCrossings.Directional.LensJoinClosed41
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A compact product skeleton with two commuting actions

The scoped action on the base translates the first set of labels.
The second action on the cylinder and its ambient extension are explicit
definitions, so they can be installed locally without changing the first.
-/

noncomputable section
namespace GrossCrossings.Directional.LensProductDomain43

open LensSphere31 LensJoinAction41 LensJoinDim41

abbrev B (p N k : ℕ) [Fintype (C p)] :=
  {z : J p N × J p N // dim z.1.val + dim z.2.val ≤ k}

abbrev Ambient (p N : ℕ) := (((Fin N × C p) → ℝ) × ((Fin N × C p) → ℝ)) × ℝ

variable {p N k : ℕ}

section Base
variable [Fintype (C p)]

theorem closed_skeleton : IsClosed {z : J p N × J p N | dim z.1.val + dim z.2.val ≤ k} :=
  LensJoinSublevel41.isClosed_add_dim_le (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) k

scoped instance compactB : CompactSpace (B p N k) := by
  let _ : CompactSpace (J p N) := isCompact_iff_compactSpace.mp
    (LensJoinClosed41.isCompact_valid (Fin N) (C p))
  exact isCompact_iff_compactSpace.mp (closed_skeleton (p := p) (N := N) (k := k)).isCompact

scoped instance actionB : MulAction (C p) (B p N k) where
  smul a z := ⟨(act a z.val.1,z.val.2),by
    change dim (act a z.val.1).val + dim z.val.2.val ≤ k
    rw [LensFactorLift42.dim_act]
    exact z.property⟩
  one_smul z := Subtype.ext (Prod.ext (act_one z.val.1) rfl)
  mul_smul a b z := Subtype.ext (Prod.ext (act_mul a b z.val.1) rfl)

@[simp] theorem smul_val (a : C p) (z : B p N k) :
    (a • z).val = (act a z.val.1,z.val.2) := rfl

scoped instance continuousB : ContinuousConstSMul (C p) (B p N k) where
  continuous_const_smul a :=
    (((continuous_act a).comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _

def emb (z : B p N k × unitInterval) : Ambient p N :=
  ((arr z.1.val.1,arr z.1.val.2),z.2.val)

theorem continuous_emb : Continuous (emb (p := p) (N := N) (k := k)) :=
  ((continuous_arr.comp (continuous_subtype_val.comp continuous_fst).fst).prodMk
    (continuous_arr.comp (continuous_subtype_val.comp continuous_fst).snd)).prodMk
      (continuous_subtype_val.comp continuous_snd)

private theorem inj_arr : Function.Injective (arr (p := p) (N := N)) := by
  intro x y h
  apply Subtype.ext
  funext i g
  exact congrFun h (i,g)

theorem injective_emb : Function.Injective (emb (p := p) (N := N) (k := k)) := by
  intro z w h
  refine Prod.ext ?_ (Subtype.ext (congrArg Prod.snd h))
  apply Subtype.ext
  exact Prod.ext (inj_arr (congrArg Prod.fst (congrArg Prod.fst h)))
    (inj_arr (congrArg Prod.snd (congrArg Prod.fst h)))

theorem closed_emb : Topology.IsClosedEmbedding (emb (p := p) (N := N) (k := k)) :=
  continuous_emb.isClosedEmbedding injective_emb

def right (a : C p) (z : B p N k) : B p N k :=
  ⟨(z.val.1,act a z.val.2),by
    change dim z.val.1.val + dim (act a z.val.2).val ≤ k
    rw [LensFactorLift42.dim_act]
    exact z.property⟩

@[simp] theorem right_val (a : C p) (z : B p N k) :
    (right a z).val = (z.val.1,act a z.val.2) := rfl

theorem right_commute (a b : C p) (z : B p N k) :
    right b (a • z) = a • right b z := rfl

theorem continuous_right (a : C p) : Continuous (right (N := N) (k := k) a) :=
  (continuous_subtype_val.fst.prodMk
    ((continuous_act a).comp continuous_subtype_val.snd)).subtype_mk _

def rightCyl (a : C p) (z : B p N k × unitInterval) : B p N k × unitInterval :=
  (right a z.1,z.2)

theorem continuous_rightCyl (a : C p) : Continuous (rightCyl (N := N) (k := k) a) :=
  ((continuous_right a).comp continuous_fst).prodMk continuous_snd

@[instance_reducible] def rightAction (p N k : ℕ) [Fintype (C p)] :
    MulAction (C p) (B p N k × unitInterval) where
  smul := rightCyl
  one_smul z := Prod.ext (Subtype.ext (Prod.ext rfl (act_one z.1.val.2))) rfl
  mul_smul a b z := Prod.ext (Subtype.ext (Prod.ext rfl (act_mul a b z.1.val.2))) rfl

end Base

def rightAmbient (a : C p) (y : Ambient p N) : Ambient p N :=
  ((y.1.1,y.1.2 ∘ (perm p N a).symm),y.2)

@[instance_reducible] def ambientAction (p N : ℕ) :
    MulAction (C p) (Ambient p N) where
  smul := rightAmbient
  one_smul y := by
    change rightAmbient (1 : C p) y = y
    simp only [rightAmbient,map_one]
    rfl
  mul_smul a b y := by
    change rightAmbient (a*b) y = rightAmbient a (rightAmbient b y)
    simp only [rightAmbient,map_mul]
    rfl

variable [Fintype (C p)]

theorem emb_right (a : C p) (z : B p N k × unitInterval) :
    emb (rightCyl a z) = rightAmbient a (emb z) := rfl

theorem smooth_right (a : C p) : ContDiff ℝ 1 (rightAmbient (N := N) a) := by
  let L : Ambient p N →ₗ[ℝ] Ambient p N :=
    { toFun := rightAmbient a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T : Ambient p N →L[ℝ] Ambient p N :=
    { toLinearMap := L
      cont := L.continuous_of_finiteDimensional }
  exact T.contDiff

theorem emb_equivariant (a : C p) (z : B p N k × unitInterval) :
    letI := rightAction p N k
    letI := ambientAction p N
    emb (a • z) = a • emb z := emb_right a z

theorem smooth_smul (a : C p) :
    letI := ambientAction p N
    ContDiff ℝ 1 (fun y : Ambient p N => a • y) := smooth_right a

#print axioms compactB
#print axioms actionB
#print axioms continuousB
#print axioms closed_emb
#print axioms rightAction
#print axioms ambientAction
#print axioms emb_right
#print axioms smooth_right
#print axioms emb_equivariant
#print axioms smooth_smul

end GrossCrossings.Directional.LensProductDomain43
