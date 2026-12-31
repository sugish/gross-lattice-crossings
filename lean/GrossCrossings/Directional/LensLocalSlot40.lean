import GrossCrossings.Directional.LensSupport38
import GrossCrossings.Directional.LensLocalPath40
import GrossCrossings.Directional.LensBorsuk39
import Mathlib.Data.List.OfFn

/-!
# Dimension bounds from local representatives

Slot i is used only where its left and right cell dimensions sum to at
most m. Outside the common region the pasted product is south by definition.
Inside, one south factor suffices. Thus every nonzero product class forces
simultaneous support at one point of the diagonal.

Use `fit_of_local` when representatives can be chosen independently in
each slot. The alternative `fit_of_representatives` allows the diagonal
and the local cutoff to depend on all the chosen demands together. Both
conclusions use Borsuk addition on the actual target components.
-/

namespace GrossCrossings.Directional.LensLocalSlot40

open LensSphere31 LensPoleClass38 LensDescent39 LensSupport38 LensCost37 LensLocalPath40

variable {p q r t Q n w m : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x, y) ∈ Z → (a • x, b • y) ∈ Z}

def dim (dims : Z → Fin t → ℕ × ℕ) (i : Fin t) (z : Z) : ℕ :=
  (dims z i).1 + (dims z i).2

/-- No support condition is imposed outside the local domain of this slot. -/
def Slot (dims : Z → Fin t → ℕ × ℕ) (m : ℕ) (i : Fin t) (f : Z → E r × ℝ)
    (d : ℕ × ℕ × ℕ) : Prop :=
  ∀ z, dim dims i z ≤ m → f z ≠ (0, -1) →
    d.1 ≤ (dims z i).1 ∧ d.2.1 ≤ (dims z i).2 ∧ d.2.2 ≤ dim dims i z

/-- A presentation uses the actual pasted smash, including its continuity
and equivariance on the indicated sublevels. -/
def Presents (dims : Z → Fin t → ℕ × ℕ) (m : ℕ) (f : Fin t → Z → E r × ℝ)
    (v : Classes p q (t * r) Z hs) : Prop :=
  ∃ (d : Fin t → ℕ) (D : Conditions (dim dims) m f d)
    (hd : ∀ a b z i, dim dims i (act hs a b z) = dim dims i z)
    (he : ∀ a b z i, dim dims i z ≤ m →
      f i (act hs a b z) = (((a⁻¹ * b).val : ℂ) • (f i z).1, (f i z).2)),
    mk (make hs D hd he) = v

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

variable {dims : Z → Fin t → ℕ × ℕ} {f : Fin t → Z → E r × ℝ}
    {d : Fin t → ℕ × ℕ × ℕ} {v : Classes p q (t * r) Z hs}

/-- If no point meets all demands, the pasted representative is constantly south. -/
theorem make_south {low : Fin t → ℕ} (D : Conditions (dim dims) m f low)
    (hd : ∀ a b z i, dim dims i (act hs a b z) = dim dims i z)
    (he : ∀ a b z i, dim dims i z ≤ m →
      f i (act hs a b z) = (((a⁻¹ * b).val : ℂ) • (f i z).1, (f i z).2))
    (slots : ∀ i, Slot dims m i (f i) (d i))
    (hmiss : ¬∃ z, Meets (List.ofFn d) (List.ofFn (dims z))) :
    make hs D hd he = LensWedge39.southPole (t * r) hs := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  rw [make_apply]
  by_cases hz : ∀ i, dim dims i z ≤ m
  · by_cases h : ∃ i, f i z = (0, -1)
    · obtain ⟨i, hi⟩ := h
      exact LensLocalSmash40.south _ _ _ D.hu i z hi
    · exact (hmiss ⟨z, aligned.mpr fun i =>
        slots i z (hz i) (fun hi => h ⟨i, hi⟩)⟩).elim
  · exact LensLocalSmash40.prod_out _ _ _ z hz

theorem class_zero (hc : IsClosed Z) (hq : q < t * r)
    (h : Presents dims m f v) (slots : ∀ i, Slot dims m i (f i) (d i))
    (hmiss : ¬∃ z, Meets (List.ofFn d) (List.ofFn (dims z))) :
    letI := LensBorsuk39.addition hc hq hs
    v = 0 := by
  obtain ⟨_, D, hd, he, rfl⟩ := h
  rw [make_south D hd he slots hmiss]
  exact LensBorsuk39.zero hc hq

variable {A : Type*} {cost : A → ℕ → ℕ → ℕ → Prop}
    {Ψ : List A → Classes p q ((2 * Q - 1) * r) Z hs}

theorem fit_of_representatives (hc : IsClosed Z) (hq : q < (2 * Q - 1) * r)
    (reps : ∀ (x : Fin (2 * Q - 1) → A) (d : Fin (2 * Q - 1) → ℕ × ℕ × ℕ),
      (∀ i, cost (x i) (d i).1 (d i).2.1 (d i).2.2) →
      ∃ (dims : Z → Fin (2 * Q - 1) → ℕ × ℕ) (m : ℕ) (f : Fin (2 * Q - 1) → Z → E r × ℝ),
        (∀ z, Budget Q n w (List.ofFn (dims z))) ∧
        (∀ i, Slot dims m i (f i) (d i)) ∧ Presents dims m f (Ψ (List.ofFn x))) :
    letI := LensBorsuk39.addition hc hq hs
    Fits cost Ψ Q n w := by
  let _ := LensBorsuk39.addition hc hq hs
  intro xs i j k hlen hb hne
  obtain ⟨ds, hd, rfl, rfl, rfl⟩ := demands hb
  unfold Live at hd
  obtain ⟨d, rfl⟩ := unpack ds (hd.length_eq.symm.trans hlen)
  obtain ⟨x, rfl⟩ := unpack xs hlen
  obtain ⟨dims, m, f, budget, slots, h⟩ := reps x d (aligned.mp hd)
  have hpoint : ∃ z, Meets (List.ofFn d) (List.ofFn (dims z)) := by
    by_contra hmiss
    exact hne (class_zero hc hq h slots hmiss)
  obtain ⟨z, hz⟩ := hpoint
  obtain ⟨ha, hb, ht⟩ := sums hz
  obtain ⟨bl, br, bt⟩ := budget z
  exact ⟨ha.trans_lt bl, hb.trans_lt br, ht.trans bt⟩

/-- Each slot may choose its own local representative for the requested cost.
The rule identifies the class of any such product, independently of the choices. -/
theorem fit_of_local (hc : IsClosed Z) (hq : q < (2 * Q - 1) * r)
    (dims : Z → Fin (2 * Q - 1) → ℕ × ℕ) (m : ℕ)
    (rep : Fin (2 * Q - 1) → A → (Z → E r × ℝ) → Prop)
    (budget : ∀ z, Budget Q n w (List.ofFn (dims z)))
    (slots : ∀ (x : A) (a b c : ℕ) (i : Fin (2 * Q - 1)), cost x a b c →
      ∃ u, rep i x u ∧ Slot dims m i u (a, b, c))
    (rule : ∀ (x : Fin (2 * Q - 1) → A) (f : Fin (2 * Q - 1) → Z → E r × ℝ),
      (∀ i, rep i (x i) (f i)) → Presents dims m f (Ψ (List.ofFn x))) :
    letI := LensBorsuk39.addition hc hq hs
    Fits cost Ψ Q n w := by
  apply fit_of_representatives hc hq
  intro x d hd
  choose f hf hslot using fun i => slots (x i) _ _ _ i (hd i)
  exact ⟨dims, m, f, budget, hslot, rule x f hf⟩

#print axioms make_south
#print axioms class_zero
#print axioms fit_of_representatives
#print axioms fit_of_local

end GrossCrossings.Directional.LensLocalSlot40
