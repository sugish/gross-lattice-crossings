import GrossCrossings.Directional.LensRecipes40
import GrossCrossings.Directional.LensOneSlot40

/-!
# Agreement of local representatives in a chart

Replace one representative at a time. Only the slot being changed needs
a homotopy, and the path is required only on that slot's sublevel.
-/

namespace GrossCrossings.Directional.LensRecipes40.Chart

open LensSphere31 LensLocalSlot40

variable {p q r t d w : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}
  {A : Type} (C : Chart A r t d w hs)

/-- Representatives of each individual input can be joined locally. -/
def Paths : Prop :=
  ∀ i a f g, C.rep i a f → C.rep i a g →
    LensOneSlot40.Moves hs (dim C.dims i) d w r f g

variable {x : Fin t → A} {f g : Fin t → Z → E r × ℝ}

private theorem one_agreement (hp : C.Paths) (hf : C.Valid x f) (hg : C.Valid x g)
    (i : Fin t) (he : ∀ j, j ≠ i → f j = g j) :
    LensDescent39.mk (C.eval hf) = LensDescent39.mk (C.eval hg) :=
  LensOneSlot40.fixed (C.eval hf) (C.eval hg) (dim C.dims) d w f g i
    (C.cond hf) C.fixed (fun a b z j => C.equiv _ _ _ (hf j) a b z)
    C.small (fun _ => rfl) (fun _ => rfl) (fun j hj z _ => congrFun (he j hj) z)
    (hp i (x i) _ _ (hf i) (hg i))

private theorem agree_on (hp : C.Paths) (hf : C.Valid x f) (hg : C.Valid x g)
    (s : Finset (Fin t)) (he : ∀ j, j ∉ s → f j = g j) :
    LensDescent39.mk (C.eval hf) = LensDescent39.mk (C.eval hg) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have eq : f = g := funext fun j => he j (Finset.notMem_empty j)
    subst f
    rfl
  | @insert i s _ ih =>
    let u := Function.update f i (g i)
    have hu : C.Valid x u := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [u, Function.update_self] using hg i
      · simpa only [u, Function.update_of_ne hj] using hf j
    refine (C.one_agreement hp hf hu i (fun j hj => (Function.update_of_ne hj _ _).symm)).trans
      (ih hu ?_)
    intro j hj
    by_cases hji : j = i
    · subst j
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne hji _ _).trans
        (he j (fun h => (Finset.mem_insert.mp h).elim hji hj))

/-- Any two valid tuples representing the same inputs give the same class. -/
theorem agreement (hp : C.Paths) (hf : C.Valid x f) (hg : C.Valid x g) :
    LensDescent39.mk (C.eval hf) = LensDescent39.mk (C.eval hg) :=
  C.agree_on hp hf hg Finset.univ (fun j hj => (hj (Finset.mem_univ j)).elim)

theorem independent (hp : C.Paths) : C.Independent :=
  fun {x _} hf => C.agreement hp hf (C.valid x)

#print axioms agreement
#print axioms independent

end GrossCrossings.Directional.LensRecipes40.Chart
