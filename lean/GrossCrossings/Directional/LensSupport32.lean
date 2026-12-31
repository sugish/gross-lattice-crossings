import GrossCrossings.Directional.LensPrism32
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

/-! # Colour support of the cyclic cochain operations

On a good list with fewer colours than entries, each face either has too
few colours to support the cocycle or retains the full colour set. In the
second case the label is unchanged. This lets us take a function of the
label outside the alternating sum.
-/

namespace GrossCrossings.Directional.LensSupport32

variable {X : Type*} {p r : ℕ} [NeZero p]

open LensPrism32 (δ)

theorem δ_sub (a b : List X → ZMod p) (s : List X) :
    δ (fun t => a t - b t) s = δ a s - δ b s := LensPrism32.δ_sub a b s

theorem δδ (c : List X → ZMod p) (s : List X) : δ (δ c) s = 0 :=
  LensPrism32.δ_δ _ _

theorem δ_const_mul (k : ZMod p) (b : List X → ZMod p) (s : List X) :
    δ (fun t => k * b t) s = k * δ b s := by
  induction s generalizing b with
  | nil => simp
  | cons x s ih => simp only [LensPrism32.δ_cons, ih, mul_sub]

/-- Only the values on faces matter. The membership condition allows
repetitions of vertices, so no `Nodup` assumption is needed. -/
theorem δ_congr_faces {a b : List X → ZMod p} (s : List X)
    (h : ∀ t : List X, t.length + 1 = s.length → (∀ y ∈ t, y ∈ s) → a t = b t) :
    δ a s = δ b s := by
  induction s generalizing a b with
  | nil => rfl
  | cons x s ih =>
    simp only [LensPrism32.δ_cons, h s rfl (fun _ hy => List.mem_cons_of_mem x hy)]
    apply congrArg (b s - ·)
    apply ih
    intro t ht hsub
    apply h
    · simpa using ht
    · intro y hy
      rcases List.mem_cons.mp hy with hxy | hy
      · exact List.mem_cons.mpr (.inl hxy)
      · exact List.mem_cons_of_mem x (hsub y hy)

private theorem color_eq {col : X → Fin r} {s t : List X} {m : ℕ}
    (hsub : ∀ x ∈ t, x ∈ s) (hcol : (s.map col).toFinset.card < m + 1)
    (hfull : ¬(t.map col).toFinset.card < m) :
    (t.map col).toFinset = (s.map col).toFinset := by
  have hsubset : (t.map col).toFinset ⊆ (s.map col).toFinset := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hsub y hy, rfl⟩)
  exact Finset.eq_of_subset_of_card_le hsubset
    ((Nat.le_of_lt_succ hcol).trans (Nat.le_of_not_lt hfull))

variable {col : X → Fin r} {Good : List X → Prop} {L b : List X → ZMod p} {n : ℕ}
    (hGood : ∀ s t, Good s → (∀ x ∈ t, x ∈ s) → Good t)
    (hL : ∀ s t, Good s → (∀ x ∈ t, x ∈ s) →
      (t.map col).toFinset = (s.map col).toFinset → L t = L s)
    (hb : ∀ s : List X, s.length = n + 1 → δ b s = 0)
    (hz : ∀ s : List X, Good s → s.length = n → (s.map col).toFinset.card < n → b s = 0)

include hGood hL hb hz

theorem weighted_vanish (f : ZMod p → ZMod p) (s : List X) (hs : Good s)
    (hlen : s.length = n + 1) (hcol : (s.map col).toFinset.card < n + 1) :
    δ (fun t => f (L t) * b t) s = 0 := by
  calc
    _ = δ (fun t => f (L s) * b t) s := by
      apply δ_congr_faces
      intro t ht hsub
      have htlen : t.length = n := Nat.succ.inj (ht.trans hlen)
      by_cases hfew : (t.map col).toFinset.card < n
      · rw [hz t (hGood s t hs hsub) htlen hfew, mul_zero, mul_zero]
      · rw [hL s t hs hsub (color_eq hsub hcol hfew)]
    _ = 0 := by rw [δ_const_mul, hb s hlen, mul_zero]

theorem odd_vanish (s : List X) (hs : Good s)
    (hlen : s.length = n + 1) (hcol : (s.map col).toFinset.card < n + 1) :
    δ (fun t => L t * b t) s = 0 :=
  weighted_vanish hGood hL hb hz (fun z => z) s hs hlen hcol

/-- The outer label can be frozen on every contributing face. The two
alternating sums then cancel, for an arbitrary two-variable weight. -/
theorem even_vanish (F : ZMod p → ZMod p → ZMod p) (s : List X) (hs : Good s)
    (hlen : s.length = n + 2) (hcol : (s.map col).toFinset.card < n + 2) :
    δ (fun t => δ (fun u => F (L t) (L u) * b u) t) s = 0 := by
  calc
    _ = δ (δ (fun u => F (L s) (L u) * b u)) s := by
      apply δ_congr_faces
      intro t ht hsub
      have htlen : t.length = n + 1 := Nat.succ.inj (ht.trans hlen)
      by_cases hfew : (t.map col).toFinset.card < n + 1
      · have hv (z : ZMod p) := weighted_vanish hGood hL hb hz (F z) t
          (hGood s t hs hsub) htlen hfew
        rw [hv, hv]
      · rw [hL s t hs hsub (color_eq hsub hcol hfew)]
    _ = 0 := δδ _ _

end GrossCrossings.Directional.LensSupport32
