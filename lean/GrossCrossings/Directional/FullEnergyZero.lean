import GrossCrossings.Directional.EnergySkew
import GrossCrossings.Directional.EnergyPlane
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.GCongr

/-!
# The zero Gram-difference case in the full-denominator energy

All four vectors are signed and may include zero. Each coordinate
identity is estimated by factoring a difference of squares.
-/

namespace GrossCrossings.Directional.FullEnergy
open Finset EnergySelect

abbrev Pt := ℤ × ℤ
abbrev Pair := Pt × Pt
abbrev Quad := Pair × Pair
abbrev Sym := ℤ × ℤ × ℤ

def peak (N : ℕ) : ℕ := (Icc 1 N).sup (fun n => n.divisors.card)

theorem peak_bound {N : ℕ} {d : ℕ} (hd : 0 < d) (hn : d ≤ N) :
    d.divisors.card ≤ peak N :=
  le_sup (f := fun n : ℕ => n.divisors.card) (mem_Icc.mpr ⟨hd,hn⟩)

theorem count_by {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) {B : ℕ}
    (hm : ∀ x ∈ S, f x ∈ T)
    (hc : ∀ t ∈ T, ∀ L : Finset α, (∀ x ∈ L, x ∈ S ∧ f x = t) → L.card ≤ B) :
    S.card ≤ T.card * B := by
  let F (t : β) := S.filter fun x => f x = t
  calc
    _ ≤ (T.biUnion F).card := card_le_card fun x hx =>
      mem_biUnion.mpr ⟨f x,hm x hx,mem_filter.mpr ⟨hx,rfl⟩⟩
    _ ≤ ∑ t ∈ T, (F t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ T, B := sum_le_sum fun t ht => hc t ht (F t) fun _ h => mem_filter.mp h
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem split_count {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p]
    {A B : ℕ}
    (hy : ∀ L : Finset α, (∀ x ∈ L, x ∈ S ∧ p x) → L.card ≤ A)
    (hn : ∀ L : Finset α, (∀ x ∈ L, x ∈ S ∧ ¬ p x) → L.card ≤ B) :
    S.card ≤ A+B := by
  rw [← S.card_filter_add_card_filter_not p]
  exact Nat.add_le_add (hy _ fun _ h => mem_filter.mp h) (hn _ fun _ h => mem_filter.mp h)

def segment (V : ℕ) := Icc (-(V:ℤ)) (V:ℤ)

theorem card_segment (V : ℕ) : (segment V).card = 2*V+1 := by
  rw [segment,Int.card_Icc]
  omega

theorem mem_segment {x : ℤ} {V : ℕ} : x ∈ segment V ↔ |x| ≤ (V:ℤ) := by
  rw [segment,mem_Icc,abs_le]

def signs (x : ℤ) : Finset ℤ := {x,-x}

theorem card_signs (x : ℤ) : (signs x).card ≤ 2 := by
  unfold signs
  exact (card_insert_le _ _).trans (by simp)

theorem sign_sq {x y : ℤ} (h : x^2 = y^2) : y ∈ signs x := by
  have he : (x-y)*(x+y) = 0 := by nlinarith only [h]
  rw [mul_eq_zero] at he
  rw [signs, mem_insert, mem_singleton]
  omega

private def signedDivisors (z : ℤ) :=
  z.natAbs.divisors.biUnion fun n => signs (n:ℤ)

theorem card_signed (z : ℤ) : (signedDivisors z).card ≤ z.natAbs.divisors.card * 2 := by
  unfold signedDivisors
  refine card_biUnion_le.trans ?_
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum (s := z.natAbs.divisors) fun n _ => card_signs (n:ℤ))

theorem mem_signed {z d : ℤ} (h : d ∣ z) (hn : z ≠ 0) : d ∈ signedDivisors z := by
  unfold signedDivisors
  refine mem_biUnion.mpr ⟨d.natAbs,Nat.mem_divisors.mpr
    ⟨Int.natAbs_dvd_natAbs.mpr h,by omega⟩,?_⟩
  rw [signs,mem_insert,mem_singleton]
  omega

def signedRow (V : ℕ) : Finset Pair :=
  let B := segment V ×ˢ segment V
  (B ×ˢ B).filter fun t => t.1.1^2 + t.1.2^2 = t.2.1^2 + t.2.2^2

private theorem row_mem {V : ℕ} {p : Pair} (h : p ∈ signedRow V) :
    (p.1 ∈ segment V ×ˢ segment V ∧ p.2 ∈ segment V ×ˢ segment V) ∧
      p.1.1^2 + p.1.2^2 = p.2.1^2 + p.2.2^2 :=
  ⟨mem_product.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

private theorem fixed_row (z : ℤ) (hz : z ≠ 0) (s : Finset Pt)
    (hs : ∀ p ∈ s, p.1^2 - p.2^2 = z) :
    s.card ≤ z.natAbs.divisors.card * 2 := by
  apply le_trans _ (card_signed z)
  refine card_le_card_of_injOn (fun p => p.1+p.2) ?_ ?_
  · intro p hp
    exact mem_signed ⟨p.1-p.2,by linarith only [hs p hp]⟩ hz
  · intro p hp q hq he
    change p.1+p.2 = q.1+q.2 at he
    have h₁ : (p.1+p.2)*(p.1-p.2) = z := by linarith only [hs p hp]
    have h₂ : (q.1+q.2)*(q.1-q.2) = z := by linarith only [hs q hq]
    rw [← he] at h₂
    have h₃ := mul_left_cancel₀ (left_ne_zero_of_mul (show (p.1+p.2)*(p.1-p.2) ≠ 0 by rw [h₁]; exact hz)) (h₁.trans h₂.symm)
    exact Prod.ext (by omega) (by omega)

/-- Signed equation in a row, without a positivity restriction on its coordinates. -/
theorem row_count {V N : ℕ} (hN : V^2 ≤ N) :
    (signedRow V).card ≤ (2*V+1)^2 * (4+peak N*2) := by
  let B := segment V ×ˢ segment V
  have hB : B.card = (2*V+1)^2 := by unfold B; rw [card_product,card_segment,sq]
  rw [mul_add,← hB]
  refine split_count _ (fun p => p.1.1^2 = p.2.1^2) ?_ ?_
  · intro S hs
    refine count_by S B Prod.fst (fun p hp => (row_mem (hs p hp).1).1.1) ?_
    intro t _ L hL
    have h : L.card ≤ ((signs t.1) ×ˢ (signs t.2)).card := by
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        obtain ⟨hp₀,he⟩ := hL p hp
        rw [← he]
        obtain ⟨hr,hx⟩ := hs p hp₀
        exact mem_product.mpr ⟨sign_sq hx,sign_sq (by linarith only [(row_mem hr).2,hx])⟩
      · intro p hp q hq he
        exact Prod.ext ((hL _ hp).2.trans (hL _ hq).2.symm) he
    rw [card_product] at h
    exact h.trans (Nat.mul_le_mul (card_signs _) (card_signs _))
  · intro S hs
    refine count_by S B (fun p => (p.1.1,p.2.1)) ?_ ?_
    · intro p hp
      obtain ⟨hp₁,hp₂⟩ := (row_mem (hs p hp).1).1
      exact mem_product.mpr ⟨(mem_product.mp hp₁).1,(mem_product.mp hp₂).1⟩
    intro t ht L hL
    let z := t.2^2 - t.1^2
    by_cases hz : z = 0
    · have hL₀ : L = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun p hp => by
          have h := (hL p hp).2
          unfold z at hz
          rw [← h] at hz
          exact (hs p (hL p hp).1).2 (sub_eq_zero.mp hz).symm
      simp [hL₀]
    have hzN : z.natAbs ≤ N := by
      obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
      have h₁ : t.1^2 ≤ (V:ℤ)^2 := by nlinarith [abs_le.mp (mem_segment.mp ht₁)]
      have h₂ : t.2^2 ≤ (V:ℤ)^2 := by nlinarith [abs_le.mp (mem_segment.mp ht₂)]
      have hv : (V:ℤ)^2 ≤ (N:ℤ) := by exact_mod_cast hN
      have hp := sq_nonneg t.1
      have hq := sq_nonneg t.2
      unfold z
      omega
    let f (p : Pair) := (p.1.2,p.2.2)
    have hi : Set.InjOn f (L : Set Pair) := by
      intro p hp q hq he
      have he₁ := (hL _ hp).2.trans (hL _ hq).2.symm
      simp only [f, Prod.mk.injEq] at he he₁
      exact Prod.ext (Prod.ext he₁.1 he.1) (Prod.ext he₁.2 he.2)
    rw [← card_image_of_injOn hi]
    refine (fixed_row z hz _ ?_).trans (Nat.mul_le_mul_right _ (peak_bound (by omega) hzN))
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have hp' := (row_mem (hs p (hL p hp).1).1).2
    unfold z
    rw [← (hL p hp).2]
    dsimp [f]
    linarith only [hp']

def gram (q : Quad) : Sym :=
  (xx q.1.1 q.1.2 - xx q.2.1 q.2.2, xy q.1.1 q.1.2 - xy q.2.1 q.2.2,
    yy q.1.1 q.1.2 - yy q.2.1 q.2.2)

def square (N : ℕ) : Finset Pt := segment N ×ˢ segment N

def quads (V : ℕ) := (square V ×ˢ square V) ×ˢ (square V ×ˢ square V)

def inBox (V : ℕ) (x : Pt) : Prop := |x.1| ≤ (V:ℤ) ∧ |x.2| ≤ (V:ℤ)

theorem mem_square {V : ℕ} {x : Pt} :
    x ∈ square V ↔ inBox V x := by
  rw [square,mem_product,mem_segment,mem_segment,inBox]

theorem mem_quads {V : ℕ} {p : Quad} : p ∈ quads V ↔
    (inBox V p.1.1 ∧ inBox V p.1.2) ∧ (inBox V p.2.1 ∧ inBox V p.2.2) := by
  simp only [quads,mem_product,mem_square]

def transpose (q : Quad) : Quad :=
  (((q.1.1.1,q.1.2.1),(q.2.1.1,q.2.2.1)),((q.1.1.2,q.1.2.2),(q.2.1.2,q.2.2.2)))

/-- The two rows can be counted separately at zero Gram difference. -/
theorem zero_gram {V N : ℕ} (hN : V^2 ≤ N) (S : Finset Quad)
    (h : ∀ q ∈ S, q ∈ quads V ∧ gram q = 0) :
    S.card ≤ ((2*V+1)^2 * (4+peak N*2))^2 := by
  have hsub : S.image transpose ⊆ signedRow V ×ˢ signedRow V := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨h₁,h₂⟩ := h p hp
    simp only [quads, square, mem_product] at h₁
    have hxx : xx p.1.1 p.1.2 - xx p.2.1 p.2.2 = 0 :=
      congrArg Prod.fst h₂
    have hyy : yy p.1.1 p.1.2 - yy p.2.1 p.2.2 = 0 :=
      congrArg (fun z : Sym => z.2.2) h₂
    refine mem_product.mpr ⟨mem_filter.mpr ⟨?_,sub_eq_zero.mp hxx⟩,
      mem_filter.mpr ⟨?_,sub_eq_zero.mp hyy⟩⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨h₁.1.1.1,h₁.1.2.1⟩,
        mem_product.mpr ⟨h₁.2.1.1,h₁.2.2.1⟩⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨h₁.1.1.2,h₁.1.2.2⟩,
        mem_product.mpr ⟨h₁.2.1.2,h₁.2.2.2⟩⟩
  have hi : Function.Injective transpose := fun _ _ he => congrArg transpose (congrArg transpose he)
  have hle := card_le_card hsub
  rw [card_image_of_injOn hi.injOn,card_product] at hle
  rw [pow_two (_ * _)]
  exact hle.trans (Nat.mul_le_mul (row_count hN) (row_count hN))

end GrossCrossings.Directional.FullEnergy
