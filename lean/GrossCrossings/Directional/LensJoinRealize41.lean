import GrossCrossings.Directional.LensFaceRoutes41
import GrossCrossings.Directional.LensJoinPaths41
import GrossCrossings.Directional.LensJoinProject41
import GrossCrossings.Directional.LensJoinSupport41

/-!
# From one model on a pair of finite joins to OnFaces

All of the topological input is on one fixed pair of joins and its
skeleta. It is independent of the output slot, diagonal and permutation.
The existence of these representatives remains a hypothesis.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinRealize41

open LensSphere31 LensJoinModel41 LensFormal40 LensJoinPaths41 LensJoinNorth41
open LensJoinSupport41 LensJoinDim41 LensSkeleton36 LensFaceBudget41

variable {p b : ℕ} [NeZero p]

/-- Support for the extra labels need only be checked on one layer.
Each witness is shared by every slot. -/
structure Family (p N n w : ℕ) [NeZero p] [Fintype (C p)] where
  model : Model p N n (2*n) w
  paths : Paths model
  wedges : Wedges model
  north : North model LensFormal40.Z
  left : ∀ i, i ≤ w+1 → ∀ k : ℤ, ∃ f, model.rep (k • ((p^i : ℕ) • X)) f ∧
    ∀ z ∈ lowSet p N (2*n+w+1), dim z.1 < 2*n+i → f z = (0,-1)
  right : ∃ f, model.rep Y f ∧
    ∀ z ∈ lowSet p N (2*n+w+1), dim z.2 < 2*n → f z = (0,-1)
  extra : ∀ v : A₀, (p : ℤ) ∣ v.1 → (p : ℤ) ∣ v.2.1 →
    ∃ f, model.rep v f ∧ ∀ z, Good z → ht z = 2*n → f z = (0,-1)

section

variable [Fintype (C p)] [DecidableEq (C p)] [Nontrivial (C p)]

def realize (hp : p.Prime) (ho : Odd p) (hb : 1 ≤ b) :
    let c := b*(p-1)
    let q := p^(2*c+b)
    Family p (q*2) (p^b) (2*c-2) → LensRealize40.Local p b (2*c) (2*c-2) q := by
  intro c q D
  let O := outputs p q (p^b-c) (2*p^(2*c)-1) ho
  have h : ∀ z, (∑ i, ht (O.atSlot i z)) ≤ (2*p^(2*c)-1)*(2*p^b)+(2*c-2) :=
    (layout hp ho hb).small
  refine {
    chart := O.chart D.model h
    budget := budget hp ho hb
    paths := paths O D.model h D.paths
    wedges := wedges O D.model h D.wedges
    swaps := LensJoinSwap41.swaps O D.model h (LensFaceRoutes41.permutable hp ho hb)
    north := north O D.model h D.north
    left := ?_
    right := ?_
    extra := ?_ }
  · intro i hi k
    obtain ⟨f,hf,hs⟩ := D.left i hi k
    exact available O D.model h (Available.left hf hs)
  · obtain ⟨f,hf,hs⟩ := D.right
    exact available O D.model h (Available.right hf hs)
  · intro v ha hb'
    obtain ⟨f,hf,hs⟩ := D.extra v ha hb'
    exact available O D.model h (Available.extra hf hs)

end

/-- The fixed-domain input still needed for the unbounded jump theorem. -/
def Families (p : ℕ) [NeZero p] : Prop :=
  ∀ j : ℕ, let b := stride p j
           let c := b*(p-1)
           let q := p^(2*c+b)
           LensRectFrame36.ScalarFrame p (size p j) (p^b) →
           letI : Fintype (C p) := Fintype.ofFinite _
           Nonempty (Family p (q*2) (p^b) (2*c-2))

theorem charts (hp : p.Prime) (ho : Odd p) (hf : Families p) :
    LensRealize40.Charts p := by
  classical
  let _ : Fintype (C p) := Fintype.ofFinite _
  have hc : Nat.card (C p) = p := Complex.card_rootsOfUnity p
  let _ : Nontrivial (C p) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hc]; exact hp.one_lt)
  intro j b c q h
  obtain ⟨D⟩ := hf j h
  exact ⟨realize hp ho (b := b) (by unfold b stride; omega) D⟩

theorem onFaces (hp : p.Prime) (ho : Odd p) (hf : Families p) :
    LensRestriction38.OnFaces p :=
  LensRealize40.onFaces hp (charts hp ho hf)

theorem unbounded (hp : p.Prime) (ho : Odd p) (hf : Families p) (L M : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ L < p^a ∧ LensProfile31.T p (p^a-1) + M < LensProfile31.T p (p^a) :=
  LensRestriction38.unbounded hp ho (onFaces hp ho hf) L M

#print axioms realize
#print axioms charts
#print axioms onFaces
#print axioms unbounded
end GrossCrossings.Directional.LensJoinRealize41
