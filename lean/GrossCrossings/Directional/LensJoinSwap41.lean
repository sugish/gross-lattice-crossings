import GrossCrossings.Directional.LensJoinModel41

/-!
# Symmetry from routes in a pair of finite joins

A route permutes the slots at the cost of one extra unit in the dimension
budget. Each representative travels with its slot and is evaluated only
on the original sublevel in the model.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinSwap41

open LensSphere31 LensJoinModel41 LensLocalPath40

variable {p N n d w q t : ℕ} [NeZero p] [Fintype (C p)]
  {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

def Routes (O : Outputs N t hs) (d w : ℕ) : Prop :=
  ∀ σ : Equiv.Perm (Fin t), ∃ F : Fin t → Z × unitInterval → Pair p N,
    (∀ i, Continuous (F i)) ∧ (∀ i z s, Good (F i (z,s))) ∧
    (∀ a b z s i, MovesBy a b (F i (z,s)) (F i (act hs a b z,s))) ∧
    (∀ z s, (∑ i, ht (F i (z,s))) ≤ t*d+w+1) ∧
    (∀ i z, F i (z,0) = O.atSlot i z) ∧
    (∀ i z, F i (z,1) = O.atSlot (σ i) z)

theorem swaps (O : Outputs N t hs) (M : Model p N n d w)
    (h : ∀ z, (∑ i, ht (O.atSlot i z)) ≤ t*d+w) (hr : Routes O d w) :
    (O.chart M h).Swaps := by
  intro x σ
  obtain ⟨F,hF,good,moves,budget,start,finish⟩ := hr σ
  choose u hu using fun i => M.exists_rep (x i)
  let f (i : Fin t) := u (σ i) ∘ O.atSlot i
  let g (i : Fin t) := u i ∘ O.atSlot i
  have hf : (O.chart M h).Valid (x ∘ σ) f := fun i => ⟨_,hu (σ i),rfl⟩
  have hg : (O.chart M h).Valid x g := fun i => ⟨_,hu i,rfl⟩
  refine ⟨f,g,hf,hg,σ,⟨?_⟩⟩
  let height (i : Fin t) (y : Z × unitInterval) := ht (F i y)
  let v (i : Fin t) := u (σ i) ∘ F i
  have D : Conditions height (d+w+1) v (fun _ => d) := {
    hc := fun i k => LensJoinSublevel41.isClosed_add_dim_le (hF i).fst (hF i).snd k
    hb := LensBudget40.constant_of_bound height d w (fun y => budget y.1 y.2)
    hf := fun i => (M.cont _ _ (hu (σ i))).comp (hF i).continuousOn
      (fun y hy => ⟨good i y.1 y.2,hy⟩)
    hu := fun i y hy => M.unit _ _ (hu (σ i)) _ ⟨good i y.1 y.2,hy⟩
    hl := fun i y hy => M.low _ _ (hu (σ i)) _ (good i y.1 y.2) hy }
  refine LensLocalSym40.of_local _ _ σ D
    (fun a b z s i => (moves a b z s i).ht_eq)
    (fun a b z s i hi => M.equiv _ _ (hu (σ i)) a b _ _
      ⟨good i z s,hi⟩ (moves a b z s i)) ?_
    (fun i z => ht (O.atSlot i z)) g (fun _ => rfl) ?_ ?_
  · intro z
    rw [LensLocalSym40.prod_time_slice]
    simp only [height, v, Function.comp_apply, start]
    rfl
  · intro i z
    exact congrArg ht (finish i z)
  · intro i z _
    exact congrArg (u (σ i)) (finish i z)

#print axioms swaps
end GrossCrossings.Directional.LensJoinSwap41
