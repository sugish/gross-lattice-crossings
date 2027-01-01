import GrossCrossings.Directional.LensBased44

/-! # Binary sums of separated relative representatives -/

noncomputable section

namespace GrossCrossings.Directional.LensBinary44

open LensSphere31 LensNormalize39 LensProductDomain43 LensBased44

variable {p N m n s : ℕ} [Fintype (C p)]

/-- At every point at most one of the two values differs from south. -/
def Apart (f g : Rep p N m n s) : Prop :=
  ∀ x, f.val x = (0,-1) ∨ g.val x = (0,-1)

def base (p N m n s : ℕ) [Fintype (C p)] : Rep p N m n s where
  val _ := (0,-1)
  cont := continuous_const
  unit _ := by simp [normSq]
  left _ _ := rfl
  rightInv _ _ := rfl
  low _ _ := rfl

variable {f g h : Rep p N m n s}

theorem Apart.symm (ha : Apart f g) : Apart g f := fun x => (ha x).symm

theorem apart_base (f : Rep p N m n s) : Apart f (base p N m n s) :=
  fun _ => Or.inr rfl

private theorem add_poles (u : E n × ℝ) : u + (0,-1) + (0,1) = u := by
  apply Prod.ext <;> simp

/-- Pointwise addition with the south pole as unit. -/
def fold (f g : Rep p N m n s) (ha : Apart f g) : Rep p N m n s where
  val x := f.val x + g.val x + (0,1)
  cont := (f.cont.add g.cont).add continuous_const
  unit x := by
    rcases ha x with hf | hg
    · rw [hf, add_comm (0,-1), add_poles]
      exact g.unit x
    · rw [hg, add_poles]
      exact f.unit x
  left := by
    intro a x
    rw [f.left a x, g.left a x]
  rightInv := by
    intro a x
    rw [f.rightInv a x, g.rightInv a x]
  low := by
    intro x hx
    rw [g.low x hx, add_poles, f.low x hx]

theorem fold_apply (f g : Rep p N m n s) (ha : Apart f g) (x : B p N m) :
    (fold f g ha).val x = f.val x + g.val x + (0,1) := rfl

private theorem rep_ext (he : ∀ x, f.val x = g.val x) : f = g := by
  cases f
  cases g
  congr 1
  exact funext he

theorem fold_comm (ha : Apart f g) : fold f g ha = fold g f ha.symm := by
  apply rep_ext
  intro x
  rw [fold_apply, fold_apply, add_comm (f.val x)]

@[simp] theorem fold_base (f : Rep p N m n s) :
    fold f (base p N m n s) (apart_base f) = f :=
  rep_ext fun x => add_poles (f.val x)

theorem apart_fold_left (hfg : Apart f g) (hfh : Apart f h) (hgh : Apart g h) :
    Apart (fold f g hfg) h := by
  intro x
  by_cases hh : h.val x = (0,-1)
  · exact Or.inr hh
  left
  rw [fold_apply, (hgh x).resolve_right hh, add_poles]
  exact (hfh x).resolve_right hh

theorem apart_fold_right (hfg : Apart f g) (hfh : Apart f h) (hgh : Apart g h) :
    Apart f (fold g h hgh) :=
  (apart_fold_left hgh hfg.symm hfh.symm).symm

theorem fold_assoc (hfg : Apart f g) (hfh : Apart f h) (hgh : Apart g h) :
    fold (fold f g hfg) h (apart_fold_left hfg hfh hgh) =
      fold f (fold g h hgh) (apart_fold_right hfg hfh hgh) := by
  apply rep_ext
  intro x
  simp only [fold_apply]
  ac_rfl

#print axioms base
#print axioms fold
#print axioms fold_comm
#print axioms fold_base
#print axioms fold_assoc

end GrossCrossings.Directional.LensBinary44
