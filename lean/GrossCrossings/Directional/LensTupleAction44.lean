import GrossCrossings.Directional.LensProductDomain43
import GrossCrossings.Directional.LensOrbitFold40

/-!
# Folding a tuple by translating its labels

The action fixes the entire base and permutes labels by left multiplication.
Install `labelAction` and `labelSMul` locally to override the componentwise
action and its scalar notation without changing any global instances.
No action of the label group on the base is needed.
-/

namespace GrossCrossings.Directional.LensTupleAction44

open LensSphere31 LensOrbitFold40

/-- Left translation of the label alone. -/
@[instance_reducible] def labelAction (X L : Type*) [Group L] : MulAction L (X × L) where
  smul i z := (z.1, i * z.2)
  one_smul z := Prod.ext rfl (one_mul z.2)
  mul_smul i j z := Prod.ext rfl (mul_assoc i j z.2)

/-- Install this scalar action too when the base already has an action
of the same group. This makes the notation agree with `labelAction`. -/
@[instance_reducible] def labelSMul (X L : Type*) [Group L] : SMul L (X × L) :=
  (labelAction X L).toSMul

attribute [local instance] labelAction labelSMul

theorem label_smul {X L : Type*} [Group L] (i : L) (z : X × L) :
    i • z = (z.1, i * z.2) := rfl

theorem continuous_label (X L : Type*) [TopologicalSpace X] [TopologicalSpace L]
    [DiscreteTopology L] [Group L] : ContinuousConstSMul L (X × L) where
  continuous_const_smul i := by
    have h : Continuous (fun j : L => i * j) := continuous_of_discreteTopology
    exact continuous_fst.prodMk (h.comp continuous_snd)

variable {n : ℕ} {X L : Type*} [Group L]

/-- The orbit criterion on the product is precisely pointwise disjointness
of the supports of the tuple on the base. -/
theorem sparse_iff (F : L → X → E n × ℝ) :
    Sparse L (fun z : X × L => F z.2 z.1) ↔
      ∀ x i j, i ≠ j → F i x = (0,-1) ∨ F j x = (0,-1) := by
  constructor
  · intro h x i j hij
    simpa only [label_smul, mul_one, e] using h (x,1) i j hij
  · intro h z i j hij
    exact h z.1 (i * z.2) (j * z.2) (fun he => hij (mul_right_cancel he))

/-- Folding at any label is the same sum over the tuple. -/
theorem fold_eq [Fintype L] (F : L → X → E n × ℝ) (z : X × L) :
    fold L (fun y : X × L => F y.2 y.1) z =
      (0,-1) + ∑ i, (F i z.1 - (0,-1)) := by
  unfold fold e
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight z.2) _ _ (fun _ => rfl)

section ProductSkeleton

open LensProductDomain43

variable {p N k : ℕ} [Fintype (C p)]

/-- Even when the labels are themselves the cyclic group acting on the
product skeleton, this local action leaves the base coordinate fixed. -/
theorem skeleton_label (a : C p) (z : B p N k × C p) :
    a • z = (z.1, a * z.2) := rfl

/-- The fold retains the label-only action in the presence of the existing
cyclic action on the base. -/
theorem skeleton_fold (F : C p → B p N k → E n × ℝ) (z : B p N k × C p) :
    fold (C p) (fun y : B p N k × C p => F y.2 y.1) z =
      (0,-1) + ∑ i, (F i z.1 - (0,-1)) :=
  fold_eq F z

end ProductSkeleton

#print axioms labelAction
#print axioms continuous_label
#print axioms sparse_iff
#print axioms fold_eq
#print axioms skeleton_label
#print axioms skeleton_fold

end GrossCrossings.Directional.LensTupleAction44
