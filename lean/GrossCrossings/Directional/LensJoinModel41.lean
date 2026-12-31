import GrossCrossings.Directional.LensLayout41
import GrossCrossings.Directional.LensJoinSublevel41

/-!
# Local data on the product of two finite joins

A point is a pair of arrays. Everything in the local input, including
the relation representing an integral label, is independent of the
number and the order of the output slots.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinModel41

open LensSphere31 LensFormal40 LensNormalize39 LensJoinDim41 LensWeightJoin41
open LensLocalPath40

variable {p N n d w q t : ℕ} [NeZero p] [Fintype (C p)]

abbrev Row (p N : ℕ) := Fin N → C p → ℝ
abbrev Pair (p N : ℕ) := Row p N × Row p N

def Good (x : Pair p N) : Prop := Valid x.1 ∧ Valid x.2

def ht (x : Pair p N) : ℕ := dim x.1 + dim x.2

def MovesBy (a b : C p) (x y : Pair p N) : Prop :=
  (∀ i g, y.1 i (a*g) = x.1 i g) ∧ (∀ i g, y.2 i (b*g) = x.2 i g)

omit [NeZero p] in
theorem MovesBy.ht_eq {a b : C p} {x y : Pair p N} (h : MovesBy a b x y) :
    ht y = ht x :=
  congrArg₂ Nat.add (dim_equiv (Equiv.mulLeft a) h.1) (dim_equiv (Equiv.mulLeft b) h.2)

def lowSet (p N m : ℕ) [NeZero p] [Fintype (C p)] : Set (Pair p N) :=
  {x | Good x ∧ ht x ≤ m}

abbrev MapTo (p N n : ℕ) := Pair p N → E n × ℝ

structure Model (p N n d w : ℕ) [NeZero p] [Fintype (C p)] where
  rep : A₀ → MapTo p N n → Prop
  exists_rep : ∀ a, ∃ f, rep a f
  cont : ∀ a f, rep a f → ContinuousOn f (lowSet p N (d+w+1))
  unit : ∀ a f, rep a f → ∀ x ∈ lowSet p N (d+w+1), normSq (f x) = 1
  low : ∀ a f, rep a f → ∀ x, Good x → ht x < d → f x = (0,-1)
  equiv : ∀ a f, rep a f → ∀ u v x y, x ∈ lowSet p N (d+w+1) → MovesBy u v x y →
    f y = (((u⁻¹*v).val : ℂ) • (f x).1, (f x).2)

variable {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

structure Outputs (N t : ℕ) (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z) where
  atSlot : Fin t → Z → Pair p N
  cont : ∀ i, Continuous (atSlot i)
  good : ∀ i z, Good (atSlot i z)
  equiv : ∀ a b z i, MovesBy a b (atSlot i z) (atSlot i (act hs a b z))

def Outputs.dims (O : Outputs N t hs) (z : Z) (i : Fin t) : ℕ × ℕ :=
  (dim (O.atSlot i z).1, dim (O.atSlot i z).2)

def Outputs.chart (O : Outputs N t hs) (M : Model p N n d w)
    (h : ∀ z, (∑ i, ht (O.atSlot i z)) ≤ t*d+w) :
    LensRecipes40.Chart A₀ n t d w hs where
  dims := O.dims
  small := h
  closed i k := LensJoinSublevel41.isClosed_add_dim_le (O.cont i).fst (O.cont i).snd k
  fixed a b z i := (O.equiv a b z i).ht_eq
  rep i a u := ∃ f, M.rep a f ∧ u = f ∘ O.atSlot i
  exists_rep i a := by
    obtain ⟨f,hf⟩ := M.exists_rep a
    exact ⟨_,f,hf,rfl⟩
  cont i a _ h' := by
    obtain ⟨f,hf,rfl⟩ := h'
    exact (M.cont a f hf).comp (O.cont i).continuousOn (fun z hz => ⟨O.good i z,hz⟩)
  unit i a _ h' z hz := by
    obtain ⟨f,hf,rfl⟩ := h'
    exact M.unit a f hf _ ⟨O.good i z,hz⟩
  low i a _ h' z hz := by
    obtain ⟨f,hf,rfl⟩ := h'
    exact M.low a f hf _ (O.good i z) hz
  equiv i a _ h' u v z hz := by
    obtain ⟨f,hf,rfl⟩ := h'
    exact M.equiv a f hf u v _ _ ⟨O.good i z,hz⟩ (O.equiv u v z i)

#print axioms Outputs.chart
end GrossCrossings.Directional.LensJoinModel41
