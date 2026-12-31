import GrossCrossings.Directional.LensPrism30
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

/-! # Colour support of the cyclic cochain operations

On a good list with fewer colours than entries, each face either has too
few colours to support the cocycle or retains the full colour set. In the
second case the label is unchanged. This lets us take a function of the
label outside the alternating sum.
-/

namespace GrossCrossings.Directional.LensSupport30

variable {X : Type*}

open LensPrism30 (δ)

theorem δ_sub (a b : List X → ZMod 3) (s : List X) :
    δ (fun t => a t - b t) s = δ a s - δ b s := LensPrism30.δ_sub a b s

theorem δδ (c : List X → ZMod 3) (s : List X) : δ (δ c) s = 0 :=
  LensPrism30.δ_δ _ _

theorem δ_const_mul (k : ZMod 3) (b : List X → ZMod 3) (s : List X) :
    δ (fun t => k * b t) s = k * δ b s := by
  induction s generalizing b with
  | nil => simp
  | cons x s ih => simp only [LensPrism30.δ_cons, ih, mul_sub]

/-- Only the values on faces matter. The membership condition allows
repetitions of vertices, so no `Nodup` assumption is needed. -/
theorem δ_congr_faces {a b : List X → ZMod 3} (s : List X)
    (h : ∀ t : List X, t.length + 1 = s.length → (∀ y ∈ t, y ∈ s) → a t = b t) :
    δ a s = δ b s := by
  induction s generalizing a b with
  | nil => rfl
  | cons x s ih =>
    simp only [LensPrism30.δ_cons, h s rfl (fun _ hy => List.mem_cons_of_mem x hy)]
    apply congrArg (b s - ·)
    apply ih
    intro t ht hsub
    apply h
    · simpa using ht
    · intro y hy
      rcases List.mem_cons.mp hy with hxy | hy
      · exact List.mem_cons.mpr (.inl hxy)
      · exact List.mem_cons_of_mem x (hsub y hy)

def odd (L b : List X → ZMod 3) : List X → ZMod 3 :=
  δ (fun s => L s * b s)

def even (L b : List X → ZMod 3) : List X → ZMod 3 :=
  δ (fun s =>
    L s * δ (fun t => (L t * (L t - 1) / 2) * b t) s -
    (L s * (L s + 1) / 2) * δ (fun t => L t * b t) s)

variable {col : X → Fin 5} {Good : List X → Prop} {L b : List X → ZMod 3} {n : ℕ}
    (hGood : ∀ s t, Good s → (∀ x ∈ t, x ∈ s) → Good t)
    (hL : ∀ s t, Good s → (∀ x ∈ t, x ∈ s) →
      (t.map col).toFinset = (s.map col).toFinset → L t = L s)
    (hb : ∀ s : List X, s.length = n + 1 → δ b s = 0)
    (hz : ∀ s : List X, Good s → s.length = n → (s.map col).toFinset.card < n → b s = 0)

include hGood hL hb hz

theorem weighted_vanish (f : ZMod 3 → ZMod 3) (s : List X) (hs : Good s)
    (hlen : s.length = n + 1) (hcol : (s.map col).toFinset.card < n + 1) :
    δ (fun t => f (L t) * b t) s = 0 := by
  calc
    _ = δ (fun t => f (L s) * b t) s := by
      apply δ_congr_faces
      intro t ht hsub
      have htlen : t.length = n := Nat.succ.inj (ht.trans hlen)
      by_cases hfew : (t.map col).toFinset.card < n
      · rw [hz t (hGood s t hs hsub) htlen hfew, mul_zero, mul_zero]
      · have hsubset : (t.map col).toFinset ⊆ (s.map col).toFinset := by
          intro i hi
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hsub y hy, rfl⟩)
        have heq := Finset.eq_of_subset_of_card_le hsubset
          ((Nat.le_of_lt_succ hcol).trans (Nat.le_of_not_lt hfew))
        rw [hL s t hs hsub heq]
    _ = 0 := by rw [δ_const_mul, hb s hlen, mul_zero]

theorem odd_vanish (s : List X) (hs : Good s)
    (hlen : s.length = n + 1) (hcol : (s.map col).toFinset.card < n + 1) :
    odd L b s = 0 :=
  weighted_vanish hGood hL hb hz (fun z => z) s hs hlen hcol

theorem even_vanish (s : List X) (hs : Good s)
    (hlen : s.length = n + 2) (hcol : (s.map col).toFinset.card < n + 2) :
    even L b s = 0 := by
  have twice (f g : ZMod 3 → ZMod 3) :
      δ (fun t => g (L t) * δ (fun u => f (L u) * b u) t) s = 0 :=
    weighted_vanish (n := n + 1) (b := δ (fun u => f (L u) * b u)) hGood hL
      (fun t _ => δδ _ t) (weighted_vanish hGood hL hb hz f) g s hs hlen hcol
  unfold even
  rw [δ_sub, twice (fun z => z * (z - 1) / 2) (fun z => z),
    twice (fun z => z) (fun z => z * (z + 1) / 2), sub_zero]

end GrossCrossings.Directional.LensSupport30
