import GrossCrossings.Directional.LensPoleClass38
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Folding equivariant sections with disjoint supports

At every point at least one input is the south pole. Translation of
pointwise addition by the north pole thus returns the other input.
Continuity for families is checked on compact subsets of the domain.
-/

noncomputable section

namespace GrossCrossings.Directional.LensWedge39

open LensSphere31 LensPoleClass38

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

/-- The south pole as a section, before passing to path components. -/
def southPole (n : ℕ) (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) :
    Sections p q n Z hs := pole n hs (-1) (by simp)

def apart (f g : Sections p q n Z hs) : Prop :=
  ∀ z, f.val z = (0, -1) ∨ g.val z = (0, -1)

variable {f g h : Sections p q n Z hs}

theorem apart.symm (ha : apart f g) : apart g f := fun z => (ha z).symm

theorem apart_south (f : Sections p q n Z hs) : apart f (southPole n hs) :=
  fun _ => Or.inr rfl

theorem south_apart (f : Sections p q n Z hs) : apart (southPole n hs) f :=
  (apart_south f).symm

private theorem add_poles (u : E n × ℝ) : u + (0, -1) + (0, 1) = u := by
  apply Prod.ext <;> simp

/-- Sum the sections relative to the south pole. -/
def fold (f g : Sections p q n Z hs) (ha : apart f g) : Sections p q n Z hs := by
  refine ⟨f.val + g.val + ContinuousMap.const _ (0, 1), ?_, ?_⟩
  · intro z
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
    rcases ha z with hf | hg
    · rw [hf, add_comm (0, -1), add_poles]
      exact g.property.1 z
    · rw [hg, add_poles]
      exact f.property.1 z
  · intro a b x y hxy
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply,
      f.property.2 a b x y hxy, g.property.2 a b x y hxy]
    apply Prod.ext <;> simp [smul_add]

theorem fold_apply (f g : Sections p q n Z hs) (ha : apart f g) (z : Z) :
    (fold f g ha).val z = f.val z + g.val z + (0, 1) := rfl

theorem fold_comm (ha : apart f g) : fold f g ha = fold g f ha.symm := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  rw [fold_apply, fold_apply, add_comm (f.val z)]

@[simp] theorem fold_south (f : Sections p q n Z hs) :
    fold f (southPole n hs) (apart_south f) = f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  exact fun z => add_poles (f.val z)

@[simp] theorem south_fold (f : Sections p q n Z hs) :
    fold (southPole n hs) f (south_apart f) = f :=
  (fold_comm (south_apart f)).trans (fold_south f)

theorem apart_fold_left (hfg : apart f g) (hfh : apart f h) (hgh : apart g h) :
    apart (fold f g hfg) h := by
  intro z
  by_cases hh : h.val z = (0, -1)
  · exact Or.inr hh
  left
  rw [fold_apply, (hgh z).resolve_right hh, add_poles]
  exact (hfh z).resolve_right hh

theorem apart_fold_right (hfg : apart f g) (hfh : apart f h) (hgh : apart g h) :
    apart f (fold g h hgh) :=
  (apart_fold_left hgh hfg.symm hfh.symm).symm

theorem fold_assoc (hfg : apart f g) (hfh : apart f h) (hgh : apart g h) :
    fold (fold f g hfg) h (apart_fold_left hfg hfh hgh) =
      fold f (fold g h hgh) (apart_fold_right hfg hfh hgh) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  simp only [fold_apply]
  ac_rfl

/-- Restrict to each compact subset before using continuity of addition.
The invariant set `Z` need not be closed or locally compact. -/
theorem continuous_fold {X : Type*} [TopologicalSpace X] {F G : X → Sections p q n Z hs}
    (hf : Continuous F) (hg : Continuous G) (ha : ∀ x, apart (F x) (G x)) :
    Continuous (fun x => fold (F x) (G x) (ha x)) := by
  have hF : Continuous (fun x => (F x).val) := continuous_subtype_val.comp hf
  have hG : Continuous (fun x => (G x).val) := continuous_subtype_val.comp hg
  suffices h : Continuous (fun x => (fold (F x) (G x) (ha x)).val) from h.subtype_mk _
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, ContinuousMap.tendsto_compactOpen_iff_forall]
  intro K hK
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have h₁ := (ContinuousMap.continuous_restrict K).comp hF
  have h₂ := (ContinuousMap.continuous_restrict K).comp hG
  exact ((h₁.add h₂).add
    (continuous_const (y := ContinuousMap.const ↥K ((0, 1) : E n × ℝ)))).continuousAt

#print axioms fold
#print axioms fold_comm
#print axioms fold_south
#print axioms fold_assoc
#print axioms continuous_fold

end GrossCrossings.Directional.LensWedge39
