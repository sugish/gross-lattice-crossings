import GrossCrossings.Directional.LensFactorLift42
import GrossCrossings.Directional.LensJoinClosed41

/-!
# The compact cylinder of a join skeleton

The label action preserves the active slots. On the skeleton the
flattened weights and the time coordinate give a closed embedding.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinDomain43

open LensSphere31 LensJoinAction41 LensJoinDim41

abbrev K (p N k : ℕ) [Fintype (C p)] := LensFactorLift42.X p N k

variable {p N k : ℕ} [Fintype (C p)]

theorem closed_skeleton : IsClosed {x : J p N | dim x.val ≤ k} :=
  isClosed_dim_le continuous_subtype_val k

scoped instance compactK : CompactSpace (K p N k) := by
  let _ : CompactSpace (J p N) := isCompact_iff_compactSpace.mp
    (LensJoinClosed41.isCompact_valid (Fin N) (C p))
  exact isCompact_iff_compactSpace.mp (closed_skeleton (p := p) (N := N) (k := k)).isCompact

scoped instance actionK : MulAction (C p) (K p N k) where
  smul := LensFactorLift42.translate
  one_smul x := Subtype.ext (act_one x.val)
  mul_smul a b x := Subtype.ext (act_mul a b x.val)

@[simp] theorem smul_val (a : C p) (x : K p N k) : (a • x).val = act a x.val := rfl

scoped instance continuousK : ContinuousConstSMul (C p) (K p N k) where
  continuous_const_smul := LensFactorLift42.continuous_translate

def j (z : K p N k × unitInterval) : ((Fin N × C p) → ℝ) × ℝ :=
  (arr z.1.val,z.2.val)

theorem continuous_j : Continuous (j (p := p) (N := N) (k := k)) :=
  (continuous_arr.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem injective_j : Function.Injective (j (p := p) (N := N) (k := k)) := by
  intro z w h
  refine Prod.ext ?_ (Subtype.ext (congrArg Prod.snd h))
  apply Subtype.ext
  apply Subtype.ext
  funext i g
  exact congrFun (congrArg Prod.fst h) (i,g)

theorem closed_j : Topology.IsClosedEmbedding (j (p := p) (N := N) (k := k)) :=
  continuous_j.isClosedEmbedding injective_j

#print axioms compactK
#print axioms actionK
#print axioms continuousK
#print axioms closed_j

end GrossCrossings.Directional.LensJoinDomain43
