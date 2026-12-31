import GrossCrossings.Directional.LensSupport38
import GrossCrossings.Directional.LensProduct40
import Mathlib.Data.List.OfFn

/-!
# Dimension obstructions for products of actual sections

A cost is witnessed separately for each slot by a representative of the
input class. At a point where this representative is not south, its two
cell dimensions must cover the left, right and combined demands. A shortage
forces a south factor at every point. Its index may vary with the point.

The application to `LensCost37.Fits` asks for a formula for the product
and a readout sending the south class to zero. There is no hypothesis
asserting that a nonzero product has a common point of support.
-/

namespace GrossCrossings.Directional.LensSlot40

open LensSphere31 LensPoleClass38 LensDescent39 LensSupport38 LensCost37
open LensProduct40 LensWedge39

variable {p q r t Q n w : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x, y) ∈ Z → (a • x, b • y) ∈ Z}

/-- All three bounds hold at every non-south point of this factor. -/
def Slot (dims : Z → Fin t → ℕ × ℕ) (i : Fin t) (s : Sections p q r Z hs)
    (d : ℕ × ℕ × ℕ) : Prop :=
  ∀ z : Z, s.val z ≠ (0, -1) → d.1 ≤ (dims z i).1 ∧ d.2.1 ≤ (dims z i).2 ∧
    d.2.2 ≤ (dims z i).1 + (dims z i).2

def Shortage (Q n w : ℕ) (ds : List (ℕ × ℕ × ℕ)) : Prop :=
  Q * n ≤ (ds.map Prod.fst).sum ∨ Q * n ≤ (ds.map (fun d => d.2.1)).sum ∨
    (2 * Q - 1) * n + w < (ds.map (fun d => d.2.2)).sum

private theorem aligned {α β : Type*} {R : α → β → Prop} {x : Fin t → α} {y : Fin t → β} :
    List.Forall₂ R (List.ofFn x) (List.ofFn y) ↔ ∀ i, R (x i) (y i) := by
  constructor
  · intro h i
    have hx : i.val < (List.ofFn x).length := by simp
    have hy : i.val < (List.ofFn y).length := by simp
    simpa [List.get_eq_getElem] using h.get hx hy
  · intro h
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i h₁ _
    simpa [List.get_eq_getElem] using h ⟨i, by simpa using h₁⟩

private theorem unpack {α : Type*} (l : List α) (h : l.length = t) :
    ∃ x : Fin t → α, l = List.ofFn x := by
  subst t
  exact ⟨l.get, (List.ofFn_get l).symm⟩

variable {dims : Z → Fin t → ℕ × ℕ} {s : Fin t → Sections p q r Z hs}
    {d : Fin t → ℕ × ℕ × ℕ}

/-- If the product class differs from south, one point works for all slots. -/
theorem witness (hslot : ∀ i, Slot dims i (s i) (d i))
    (hne : mk (product s) ≠ south (t * r) hs) :
    ∃ z : Z, Meets (List.ofFn d) (List.ofFn (dims z)) := by
  by_contra h
  apply hne
  have hsouth : product s = southPole (t * r) hs := by
    apply LensProduct40.product_south
    intro z
    by_contra! hnone
    exact h ⟨z, aligned.mpr (fun i => hslot i z (hnone i))⟩
  rw [hsouth]
  rfl

/-- A shortage forces the product itself to be the constant south section. -/
theorem product_south (hslot : ∀ i, Slot dims i (s i) (d i))
    (budget : ∀ z, Budget Q n w (List.ofFn (dims z)))
    (short : Shortage Q n w (List.ofFn d)) :
    product s = southPole (t * r) hs := by
  apply LensProduct40.product_south
  intro z
  by_contra! hnone
  have hm : Meets (List.ofFn d) (List.ofFn (dims z)) :=
    aligned.mpr (fun i => hslot i z (hnone i))
  obtain ⟨hl, hr, ht⟩ := sums hm
  obtain ⟨bl, br, bt⟩ := budget z
  rcases short with h | h | h
  · exact (hl.trans_lt bl).not_ge h
  · exact (hr.trans_lt br).not_ge h
  · exact (ht.trans bt).not_gt h

/-- The original factors need only be homotopic, slot by slot, to ones
with the required support. The original product is south in the quotient. -/
theorem class_south
    (hslot : ∀ i, ∃ u, mk u = mk (s i) ∧ Slot dims i u (d i))
    (budget : ∀ z, Budget Q n w (List.ofFn (dims z)))
    (short : Shortage Q n w (List.ofFn d)) :
    mk (product s) = south (t * r) hs := by
  choose u hu hcost using hslot
  rw [← LensProduct40.class_eq hu, product_south hcost budget short]
  rfl

/-- In the descended monoid, this is equality with the additive zero. -/
theorem class_zero (ht : Triple (t * r) hs) (hc : Congruent (t * r) hs)
    (hslot : ∀ i, ∃ u, mk u = mk (s i) ∧ Slot dims i u (d i))
    (budget : ∀ z, Budget Q n w (List.ofFn (dims z)))
    (short : Shortage Q n w (List.ofFn d)) :
    letI := monoid ht hc
    mk (product s) = 0 :=
  (class_south hslot budget short).trans (south_eq ht hc)

/-- The actual product supplies the support witness for the abstract
filtration argument. Only lists of the specified arity are evaluated. -/
theorem fit_of_product {A B : Type*} [AddCommMonoid B]
    {cost : A → ℕ → ℕ → ℕ → Prop} {Ψ : List A → B}
    (dims : Z → Fin (2 * Q - 1) → ℕ × ℕ) (rep : A → Sections p q r Z hs)
    (readout : Classes p q ((2 * Q - 1) * r) Z hs → B)
    (budget : ∀ z, Budget Q n w (List.ofFn (dims z)))
    (slots : ∀ (x : A) (a b c : ℕ) (i : Fin (2 * Q - 1)), cost x a b c →
      ∃ u, mk u = mk (rep x) ∧ Slot dims i u (a, b, c))
    (heval : ∀ x : Fin (2 * Q - 1) → A, Ψ (List.ofFn x) = readout (mk (product (rep ∘ x))))
    (hzero : readout (south ((2 * Q - 1) * r) hs) = 0) :
    Fits cost Ψ Q n w := by
  apply fit_of_diagonal (fun z => List.ofFn (dims z)) budget
  intro xs ds hlen hds hne
  unfold Live at hds
  obtain ⟨d, rfl⟩ := unpack ds (hds.length_eq.symm.trans hlen)
  obtain ⟨x, rfl⟩ := unpack xs hlen
  have hd := aligned.mp hds
  choose u hu hcost using fun i => slots (x i) _ _ _ i (hd i)
  apply witness (s := u) (d := d) hcost
  intro h
  apply hne
  have hc : mk (product u) = mk (product (rep ∘ x)) := LensProduct40.class_eq hu
  rw [heval, ← hc, h, hzero]

#print axioms product_south
#print axioms class_south
#print axioms class_zero
#print axioms fit_of_product

end GrossCrossings.Directional.LensSlot40
