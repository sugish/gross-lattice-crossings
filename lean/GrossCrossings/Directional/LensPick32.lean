import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.MinMax
import Mathlib.Data.ZMod.Basic

/-!
# Selection by the least color

The earliest element of the least color supplies the value. This convention
is equivariant even when distinct entries with the same color have different
values. If the values agree within each color, every sublist or rearrangement
retaining the set of colors gives the same value.
-/

namespace GrossCrossings.Directional.LensPick32

variable {X : Type*} {p r : ℕ}

/-- The value at the first entry of least color, with zero on the empty list. -/
def L (col : X → Fin r) (val : X → ZMod p) (s : List X) : ZMod p :=
  ((s.argmin col).map val).getD 0

@[simp]
theorem L_nil (col : X → Fin r) (val : X → ZMod p) : L col val [] = 0 := rfl

/-- A color-preserving map preserves the selected occurrence, including ties. -/
private theorem argmin_map (col : X → Fin r) (g : X → X)
    (hcol : ∀ x, col (g x) = col x) (s : List X) :
    (s.map g).argmin col = (s.argmin col).map g := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [List.map_cons, List.argmin_cons, ih, List.argmin_cons]
    cases s.argmin col with
    | none => rfl
    | some y =>
      by_cases h : col y < col x <;> simp [hcol, h]

/-- Translation by a common value on the entries translates the selected value. -/
theorem L_map (col : X → Fin r) (val : X → ZMod p) (g : X → X) (a : ZMod p)
    (hcol : ∀ x, col (g x) = col x) (hval : ∀ x, val (g x) = val x + a)
    (s : List X) (hs : s ≠ []) :
    L col val (s.map g) = L col val s + a := by
  unfold L
  rw [argmin_map col g hcol]
  cases h : s.argmin col with
  | none => exact (hs (List.argmin_eq_none.mp h)).elim
  | some x => exact hval x

/-- A witness for the selected value in a nonempty list. -/
theorem L_spec (col : X → Fin r) (val : X → ZMod p) (s : List X) (hs : s ≠ []) :
    ∃ x ∈ s, (∀ y ∈ s, col x ≤ col y) ∧ L col val s = val x := by
  cases h : s.argmin col with
  | none => exact (hs (List.argmin_eq_none.mp h)).elim
  | some x =>
    have hx : x ∈ s.argmin col := h
    exact ⟨x, List.argmin_mem hx, fun _ hy => List.le_of_mem_argmin hy hx,
      by simp [L, h]⟩

/-- Inclusion of entries and equality of color sets suffice. There is no
assumption about multiplicities or the order of the second list. -/
theorem L_eq (col : X → Fin r) (val : X → ZMod p) (s : List X)
    (h : ∀ x ∈ s, ∀ y ∈ s, col x = col y → val x = val y)
    (t : List X) (hsub : ∀ x ∈ t, x ∈ s)
    (hcolors : (t.map col).toFinset = (s.map col).toFinset) :
    L col val t = L col val s := by
  by_cases hs : s = []
  · have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons x xs =>
        have hx := hsub x (by simp)
        simp [hs] at hx
    rw [hs, ht]
  obtain ⟨x, hx, hmin, hL⟩ := L_spec col val s hs
  have hxt : col x ∈ (t.map col).toFinset := by
    rw [hcolors, List.mem_toFinset]
    exact List.mem_map_of_mem hx
  obtain ⟨y, hy, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hxt)
  have ht : t ≠ [] := by intro ht; simp [ht] at hy
  obtain ⟨z, hz, hmin', hL'⟩ := L_spec col val t ht
  have hzs := hsub z hz
  rw [hL, hL']
  exact h z hzs x hx (le_antisymm ((hmin' y hy).trans_eq he) (hmin z hzs))

end GrossCrossings.Directional.LensPick32
