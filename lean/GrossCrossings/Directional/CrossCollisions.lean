import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Coprime.Basic

open Finset

namespace GrossCrossings.Directional.CrossCollisions

/-!
# Two shifts and a finite collision bound

The solution and both shifts are recoverable from the pair of triples.
All counts are unweighted cardinalities, so no positivity normalization
or division by the number of shifts is needed.
-/

def matchingPairs {α β : Type*} (S : Finset α) (T : Finset β) (f : α → ℤ) (g : β → ℤ) :
    Finset (α × β) := (S ×ˢ T).filter fun x => f x.1 = g x.2

def collisions {α : Type*} (S : Finset α) (f : α → ℤ) : ℕ :=
  (matchingPairs S S f f).card

private theorem fibre_count {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → ℤ) (g : β → ℤ) (B : Finset ℤ) (hs : ∀ a ∈ S, f a ∈ B) :
    (matchingPairs S T f g).card =
      ∑ b ∈ B, (S.filter fun a => f a = b).card * (T.filter fun z => g z = b).card := by
  have hmap : Set.MapsTo (fun p : α × β => f p.1) (matchingPairs S T f g) B := by
    intro p hp
    exact hs _ (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl ?_
  intro b _
  rw [← card_product]
  apply congrArg Finset.card
  ext ⟨x,y⟩
  simp only [matchingPairs, mem_product, mem_filter]
  exact ⟨fun ⟨⟨⟨hx,hy⟩,hxy⟩,hb⟩ => ⟨⟨hx,hb⟩,hy,hxy.symm.trans hb⟩,
         fun ⟨⟨hx,hb⟩,hy,hyb⟩ => ⟨⟨⟨hx,hy⟩,hb.trans hyb.symm⟩,hb⟩⟩

/-- Cauchy-Schwarz for the exact multiplicities of two maps. -/
theorem collision_cauchy {α β : Type*} (S : Finset α) (T : Finset β)
    (f : α → ℤ) (g : β → ℤ) :
    (matchingPairs S T f g).card ^ 2 ≤ collisions S f * collisions T g := by
  let B := S.image f ∪ T.image g
  have hs : ∀ a ∈ S, f a ∈ B := fun a ha => mem_union_left _ (mem_image_of_mem f ha)
  have ht : ∀ a ∈ T, g a ∈ B := fun a ha => mem_union_right _ (mem_image_of_mem g ha)
  unfold collisions
  rw [fibre_count S T f g B hs, fibre_count S S f f B hs, fibre_count T T g g B ht]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq B
    (fun b => (S.filter fun a => f a = b).card)
    (fun b => (T.filter fun z => g z = b).card)

abbrev Pair := ℤ × ℤ
abbrev Triple := ℤ × ℤ × ℤ

def input (q : ℤ) (p : Pair) : ℤ :=
  3*q^2 + 4*q*(p.1-p.2) - 4*p.1^2

def leftValue (c d q s : ℤ) (x : Triple) : ℤ :=
  c * input q (x.1,x.2.1) + 4*d*s*x.2.2

def rightValue (c d q s : ℤ) (x : Triple) : ℤ :=
  d * input s (x.1,x.2.1) - 4*c*q*x.2.2

def shiftPair (x : (Pair × Pair) × Pair) : Triple × Triple :=
  ((x.1.1.1, x.1.1.2 + x.2.1, x.2.2), (x.1.2.1, x.1.2.2 - x.2.2, x.2.1))

theorem shiftPair_injective : Function.Injective shiftPair := by
  let recover : Triple × Triple → (Pair × Pair) × Pair := fun p =>
    (((p.1.1,p.1.2.1-p.2.2.2),(p.2.1,p.2.2.1+p.1.2.2)),(p.2.2.2,p.1.2.2))
  have h : Function.LeftInverse recover shiftPair := by
    rintro ⟨⟨⟨j,l⟩,i,t⟩,h,k⟩
    simp [shiftPair, recover]
  exact h.injective

def expanded (J : Finset ℤ) (H : ℤ) : Finset Triple :=
  J ×ˢ Icc (-3*H) (3*H+1) ×ˢ Icc 1 H

/-- Two shifts in [1,H], including both endpoints.
The second coordinates of both input pairs lie in [H,2H+1], allowing H to be
the floor of a real length. -/
theorem shifted_collisions (c d q s H : ℤ) (J I : Finset ℤ) (S T : Finset Pair)
    (hS : ∀ p ∈ S, p.1 ∈ J ∧ H ≤ p.2 ∧ p.2 ≤ 2*H+1)
    (hT : ∀ p ∈ T, p.1 ∈ I ∧ H ≤ p.2 ∧ p.2 ≤ 2*H+1) :
    ((matchingPairs S T (fun p => c * input q p) (fun p => d * input s p)).card *
      H.toNat ^ 2)^2 ≤
    collisions (expanded J H) (leftValue c d q s) *
    collisions (expanded I H) (rightValue c d q s) := by
  let A := matchingPairs S T (fun p => c * input q p) (fun p => d * input s p)
  let B := matchingPairs (expanded J H) (expanded I H) (leftValue c d q s) (rightValue c d q s)
  have hm : Set.MapsTo shiftPair (A ×ˢ (Icc 1 H ×ˢ Icc 1 H) : Finset _) B := by
    rintro ⟨⟨⟨j,l⟩,i,t⟩,h,k⟩ hx
    change _ ∈ (A ×ˢ (Icc 1 H ×ˢ Icc 1 H) : Finset _) at hx
    simp only [A, matchingPairs, mem_product, mem_filter, mem_Icc] at hx
    obtain ⟨⟨⟨hp,hw⟩,he⟩,hh,hk⟩ := hx
    obtain ⟨hj,hl⟩ := hS _ hp
    obtain ⟨hi,ht⟩ := hT _ hw
    change _ ∈ B
    simp only [B, matchingPairs, expanded, shiftPair, mem_product, mem_filter, mem_Icc]
    refine ⟨⟨⟨hj, ⟨?_, ?_⟩, hk⟩, hi, ⟨?_, ?_⟩, hh⟩, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · unfold leftValue rightValue
      simp only [input] at he ⊢
      calc
        _ = c * (3*q^2 + 4*q*(j-l) - 4*j^2) - 4*c*q*h + 4*d*s*k := by ring
        _ = _ := by rw [he]; ring
  have hle := card_le_card_of_injOn shiftPair hm shiftPair_injective.injOn
  rw [card_product, card_product, Int.card_Icc, add_sub_cancel_right, ← sq] at hle
  exact le_trans (Nat.pow_le_pow_left hle 2) (collision_cauchy _ _ _ _)

/-- The congruence for a left self-collision, with the full integer
quotient displayed. The right collision follows after swapping rows
and negating its third coordinate. -/
theorem left_collision_difference {c d q s j y k j' y' k' : ℤ}
    (hc : c ≠ 0) (hcop : IsCoprime c (d*s))
    (he : leftValue c d q s (j,y,k) = leftValue c d q s (j',y',k')) :
    ∃ w : ℤ, k-k' = c*w ∧ j^2-j'^2 = q*(j-j'-y+y') + d*s*w := by
  simp only [leftValue, input] at he
  have hid : d*s*(k-k') = c*(j^2-j'^2 - q*(j-j'-y+y')) := by linarith only [he]
  obtain ⟨w, hw⟩ := hcop.dvd_of_dvd_mul_left (show c ∣ d*s*(k-k') from ⟨_, hid⟩)
  refine ⟨w,hw,?_⟩
  rw [hw] at hid
  apply mul_left_cancel₀ hc
  linarith only [hid]

theorem right_as_left (c d q s j y k : ℤ) :
    rightValue c d q s (j,y,k) = leftValue d c s q (j,y,-k) := by
  simp only [leftValue, rightValue]
  ring

/-- No nonzero multiple of the positive modulus lies in this open window. -/
theorem small_multiple {q u : ℤ} (hd : q ∣ u) (hs : |u| < q) : u = 0 := by
  by_contra hu
  have hd' : q ∣ |u| := by
    rcases le_total 0 u with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      obtain ⟨t,ht⟩ := hd
      exact ⟨-t, by rw [ht]; ring⟩
  exact (not_le_of_gt hs) (Int.le_of_dvd (abs_pos.mpr hu) hd')

/-- Write the two moduli as g*b and g*v.
Here b is the reduced modulus and the difference w is smaller than b. -/
theorem nonzero_square_difference {g b v d w j j' z : ℤ} (hg : g ≠ 0)
    (hcop : IsCoprime b (d*v)) (hw : w ≠ 0) (hs : |w| < b)
    (he : j^2-j'^2 = (g*b)*z + d*(g*v)*w) :
    j^2-j'^2 ≠ 0 := by
  intro hz
  have he' : d*v*w = b*(-z) := by
    apply mul_left_cancel₀ hg
    linarith only [he,hz]
  exact hw (small_multiple (hcop.dvd_of_dvd_mul_left ⟨-z,he'⟩) hs)

/-- Two differences in the short window with the same residue coincide. -/
theorem unique_difference {q a b : ℤ} (ha : 2*|a| < q) (hb : 2*|b| < q)
    (hd : q ∣ a-b) : a = b := by
  apply sub_eq_zero.mp
  apply small_multiple hd
  linarith only [abs_sub a b, ha, hb]

end GrossCrossings.Directional.CrossCollisions
