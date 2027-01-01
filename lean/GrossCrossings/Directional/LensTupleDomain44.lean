import GrossCrossings.Directional.LensProductDomain43

/-! # The labelled cylinder for invariant tuple separation

The two cyclic factors translate the two rows independently. They fix
the label and the time coordinate. Both actions are explicit definitions
for local use with the invariant approximation theorem.
-/

noncomputable section
namespace GrossCrossings.Directional.LensTupleDomain44

open LensSphere31 LensJoinAction41
open LensProductDomain43 (B Ambient right)
open scoped LensProductDomain43

abbrev Z (p N k : ℕ) [Fintype (C p)] (L : Type*) := (B p N k × L) × unitInterval
abbrev W (p N : ℕ) (L : Type*) := Ambient p N × (L → ℝ)

variable {p N k : ℕ} {L : Type*}

section Domain

variable [Fintype (C p)]

def emb (tag : L → L → ℝ) (z : Z p N k L) : W p N L :=
  (LensProductDomain43.emb (z.1.1, z.2), tag z.1.2)

theorem injective_emb (tag : L → L → ℝ) (ht : Function.Injective tag) :
    Function.Injective (emb (p := p) (N := N) (k := k) tag) := by
  intro z w h
  have h₁ : (z.1.1, z.2) = (w.1.1, w.2) :=
    LensProductDomain43.injective_emb (congrArg Prod.fst h)
  have hb := congrArg (fun x : B p N k × unitInterval => x.1) h₁
  have hs := congrArg (fun x : B p N k × unitInterval => x.2) h₁
  exact Prod.ext (Prod.ext hb (ht (congrArg Prod.snd h))) hs

theorem continuous_emb [TopologicalSpace L] [DiscreteTopology L] (tag : L → L → ℝ) :
    Continuous (emb (p := p) (N := N) (k := k) tag) :=
  (LensProductDomain43.continuous_emb.comp
    (continuous_fst.fst.prodMk continuous_snd)).prodMk
      ((continuous_of_discreteTopology : Continuous tag).comp continuous_fst.snd)

theorem closed_emb [Fintype L] [TopologicalSpace L] [DiscreteTopology L]
    (tag : L → L → ℝ) (ht : Function.Injective tag) :
    Topology.IsClosedEmbedding (emb (p := p) (N := N) (k := k) tag) :=
  (continuous_emb tag).isClosedEmbedding (injective_emb tag ht)

def move (a : C p × C p) (z : Z p N k L) : Z p N k L :=
  ((right a.2 (a.1 • z.1.1), z.1.2), z.2)

theorem continuous_move [TopologicalSpace L] (a : C p × C p) :
    Continuous (move (N := N) (k := k) (L := L) a) :=
  (((LensProductDomain43.continuous_right a.2).comp
    (continuous_fst.fst.const_smul a.1)).prodMk continuous_fst.snd).prodMk continuous_snd

@[instance_reducible] def action (p N k : ℕ) [Fintype (C p)] (L : Type*) :
    MulAction (C p × C p) (Z p N k L) where
  smul := move
  one_smul z := Prod.ext (Prod.ext
    (Subtype.ext (Prod.ext (act_one z.1.1.val.1) (act_one z.1.1.val.2))) rfl) rfl
  mul_smul a b z := Prod.ext (Prod.ext
    (Subtype.ext (Prod.ext (act_mul a.1 b.1 z.1.1.val.1) (act_mul a.2 b.2 z.1.1.val.2))) rfl) rfl

end Domain

def turn (a : C p × C p) (y : W p N L) : W p N L :=
  (((y.1.1.1 ∘ (perm p N a.1).symm, y.1.1.2 ∘ (perm p N a.2).symm), y.1.2), y.2)

@[instance_reducible] def ambientAction (p N : ℕ) (L : Type*) :
    MulAction (C p × C p) (W p N L) where
  smul := turn
  one_smul y := by
    change turn ((1 : C p), (1 : C p)) y = y
    simp only [turn, map_one]
    rfl
  mul_smul a b y := by
    change turn (a.1*b.1, a.2*b.2) y = turn a (turn b y)
    simp only [turn, map_mul]
    rfl

variable [Fintype (C p)]

theorem emb_equivariant (tag : L → L → ℝ) (a : C p × C p) (z : Z p N k L) :
    letI := action p N k L
    letI := ambientAction p N L
    emb tag (a • z) = a • emb tag z := rfl

theorem smooth_smul (L : Type*) [Fintype L] (a : C p × C p) :
    letI := ambientAction p N L
    ContDiff ℝ 1 (fun y : W p N L => a • y) := by
  let T : W p N L →ₗ[ℝ] W p N L :=
    { toFun := turn a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A : W p N L →L[ℝ] W p N L :=
    { toLinearMap := T
      cont := T.continuous_of_finiteDimensional }
  exact A.contDiff

#print axioms closed_emb
#print axioms action
#print axioms ambientAction
#print axioms emb_equivariant
#print axioms smooth_smul

end GrossCrossings.Directional.LensTupleDomain44
