import GrossCrossings.Directional.LensPick32
import GrossCrossings.Directional.LensSupport32
import GrossCrossings.Directional.LensFlag32

/-!
# Vanishing on lists with too few colours

Each application of the even operation raises the required number of
colours by two. The final odd operation raises it by one. The consistency
condition is only needed on the list under consideration.
-/

namespace GrossCrossings.Directional.LensVanish32

open LensFlag32

variable {Y : Type*} {p r : ℕ} [NeZero p]

/-- Vanishing for any number of iterations when fewer colours occur than
there are entries in the list. -/
theorem vanish_iter (m : ℕ) (col : Y → Fin r) (val : Y → ZMod p) (s : List Y)
    (hs : ∀ x ∈ s, ∀ y ∈ s, col x = col y → val x = val y)
    (hlen : s.length = 2 * m + 2) (hcol : (s.map col).toFinset.card < 2 * m + 2) :
    let ℓ := LensPick32.L col val
    odd ℓ ((even ℓ)^[m] b0) s = 0 := by
  let ℓ := LensPick32.L col val
  let Good := fun t : List Y => ∀ x ∈ t, ∀ y ∈ t, col x = col y → val x = val y
  have her : ∀ t u, Good t → (∀ x ∈ u, x ∈ t) → Good u :=
    fun _ _ ht h x hx y hy => ht x (h x hx) y (h y hy)
  have hl : ∀ t u, Good t → (∀ x ∈ u, x ∈ t) →
      (u.map col).toFinset = (t.map col).toFinset → ℓ u = ℓ t :=
    fun t u h => LensPick32.L_eq col val t h u
  let van := fun (n : ℕ) (b : Cochain p Y) =>
    ∀ t : List Y, Good t → t.length = n → (t.map col).toFinset.card < n → b t = 0
  have step (i : ℕ) :
      Closed ((even ℓ)^[i] b0) (2 * i + 1) ∧ van (2 * i + 1) ((even ℓ)^[i] b0) := by
    induction i with
    | zero =>
      refine ⟨b0_closed, ?_⟩
      intro t _ ht hc
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp ht
      simp at hc
    | succ i ih =>
      rw [Function.iterate_succ_apply', show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega]
      exact ⟨even_closed _ _ _,
        LensSupport32.even_vanish her hl ih.1 ih.2 LensCarry32.c⟩
  exact LensSupport32.odd_vanish her hl (step m).1 (step m).2 s hs hlen hcol

/-- The obstruction in degree 4k+1 vanishes on consistent lists of
length 4k+2 with at most 4k+1 colours. -/
theorem vanish {k : ℕ} (col : Y → Fin (4 * k + 1)) (val : Y → ZMod p)
    (s : List Y) (hs : ∀ x ∈ s, ∀ y ∈ s, col x = col y → val x = val y)
    (hlen : s.length = 4 * k + 2) :
    let ℓ := LensPick32.L col val
    odd ℓ ((even ℓ)^[2 * k] b0) s = 0 := by
  apply vanish_iter (2 * k) col val s hs (by omega)
  refine lt_of_le_of_lt (Finset.card_le_univ _) ?_
  rw [Fintype.card_fin]
  omega

#print axioms vanish

end GrossCrossings.Directional.LensVanish32
