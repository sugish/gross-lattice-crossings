import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A uniform fourth-moment coefficient bound

Count ordered solutions of x² + y² − z² − w² = l in the positive box.
When y² − w² vanishes, (x,y) determines the solution. Otherwise
(x,z,y+w) determines it, and y+w divides a nonzero integer of
absolute value at most U², independently of l.
-/

namespace GrossCrossings.Directional.FourthDifference
open Finset

abbrev Pair := ℤ × ℤ

def box (U : ℕ) : Finset Pair :=
  Icc (1 : ℤ) U ×ˢ Icc (1 : ℤ) U

def solutions (U : ℕ) (l : ℤ) : Finset (Pair × Pair) :=
  (box U ×ˢ box U).filter (fun p => p.1.1 ^ 2 + p.1.2 ^ 2 - p.2.1 ^ 2 - p.2.2 ^ 2 = l)

theorem card_box (U : ℕ) : (box U).card = U^2 := by
  simp [box, card_product, Int.card_Icc, pow_two]

private theorem mem_solutions {x y z w l : ℤ} {U : ℕ} :
    ((x,y),(z,w)) ∈ solutions U l ↔
      (((1 ≤ x ∧ x ≤ U) ∧ (1 ≤ y ∧ y ≤ U)) ∧
       ((1 ≤ z ∧ z ≤ U) ∧ (1 ≤ w ∧ w ≤ U))) ∧
        x^2 + y^2 - z^2 - w^2 = l := by
  simp only [solutions, box, mem_filter, mem_product, mem_Icc]

/-- The zero residual l − x² + z² gives exactly y = w in the positive box. -/
theorem residual_zero {x y z w l : ℤ} {U : ℕ}
    (h : ((x,y),(z,w)) ∈ solutions U l) :
    l - x^2 + z^2 = 0 ↔ y = w := by
  obtain ⟨⟨⟨_,⟨hy,_⟩⟩,⟨_,⟨hw,_⟩⟩⟩,he⟩ := mem_solutions.mp h
  rw [show l - x^2 + z^2 = (y+w)*(y-w) by linarith only [he],mul_eq_zero]
  omega

theorem diagonal (U : ℕ) (l : ℤ) :
    ((solutions U l).filter (fun p => p.1.2 = p.2.2)).card ≤ U^2 := by
  rw [← card_box]
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ hp ⟨⟨x',y'⟩,⟨z',w'⟩⟩ hq he
    change (x,y) = (x',y') at he
    cases he
    obtain ⟨hp,hw⟩ := mem_filter.mp hp
    obtain ⟨hq,hw'⟩ := mem_filter.mp hq
    have hz := ((mem_solutions.mp hp).1.2.1).1
    have hz' := ((mem_solutions.mp hq).1.2.1).1
    have hr := (residual_zero hp).mpr hw
    have hr' := (residual_zero hq).mpr hw'
    have h : (z+z')*(z-z') = 0 := by linarith only [hr,hr']
    rw [mul_eq_zero] at h
    change y = w at hw
    change y = w' at hw'
    have hez : z = z' := by omega
    rw [hez, ← hw, ← hw']

private theorem divisor_mem {x y z w l : ℤ} {U : ℕ}
    (h : ((x,y),(z,w)) ∈ solutions U l) (hne : y ≠ w) :
    (l - x^2 + z^2).natAbs ∈ Icc 1 (U^2) ∧
      (y+w).natAbs ∈ (l - x^2 + z^2).natAbs.divisors := by
  have hn := mt (residual_zero h).mp hne
  obtain ⟨⟨⟨_,⟨hy,hy'⟩⟩,⟨_,⟨hw,hw'⟩⟩⟩,he⟩ := mem_solutions.mp h
  have h₁ : y^2 ≤ (U:ℤ)^2 := by nlinarith
  have h₂ : w^2 ≤ (U:ℤ)^2 := by nlinarith
  have h₃ := sq_nonneg y
  have h₄ := sq_nonneg w
  have h₅ : (U:ℤ)^2 = ((U^2:ℕ):ℤ) := by simp
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩, Nat.mem_divisors.mpr ⟨?_,by omega⟩⟩
  apply Int.natAbs_dvd_natAbs.mpr
  exact ⟨y-w,by linarith only [he]⟩

private def encode (p : Pair × Pair) : Pair × ℕ :=
  ((p.1.1,p.2.1),(p.1.2+p.2.2).natAbs)

private theorem encode_inj (U : ℕ) (l : ℤ) :
    Set.InjOn encode (solutions U l : Set (Pair × Pair)) := by
  rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ hp ⟨⟨x',y'⟩,⟨z',w'⟩⟩ hq he
  simp only [encode, Prod.mk.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,ha⟩ := he
  obtain ⟨⟨⟨_,⟨hy,_⟩⟩,⟨_,⟨hw,_⟩⟩⟩,he⟩ := mem_solutions.mp hp
  obtain ⟨⟨⟨_,⟨hy',_⟩⟩,⟨_,⟨hw',_⟩⟩⟩,he'⟩ := mem_solutions.mp hq
  have hs : y+w = y'+w' := by omega
  have hm : (y+w)*(y-w) = (y'+w')*(y'-w') := by linarith only [he,he']
  rw [← hs] at hm
  have hd := mul_left_cancel₀ (show y+w ≠ 0 by omega) hm
  have hyy : y = y' := by omega
  have hww : w = w' := by omega
  rw [hyy,hww]

theorem off_diagonal {U B : ℕ} (l : ℤ)
    (hB : ∀ m ∈ Icc 1 (U^2), m.divisors.card ≤ B) :
    ((solutions U l).filter (fun p => ¬p.1.2 = p.2.2)).card ≤ U^2 * B := by
  let d (q : Pair) := (l - q.1^2 + q.2^2).natAbs
  let F (q : Pair) : Finset (Pair × ℕ) :=
    if d q ∈ Icc 1 (U^2) then {q} ×ˢ (d q).divisors else ∅
  calc
    _ ≤ ((box U).biUnion F).card := by
      apply card_le_card_of_injOn encode
      · rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ hp
        obtain ⟨hp,hne⟩ := mem_filter.mp hp
        obtain ⟨hm,hd⟩ := divisor_mem hp hne
        obtain ⟨⟨⟨hx,_⟩,⟨hz,_⟩⟩,_⟩ := mem_solutions.mp hp
        refine mem_biUnion.mpr ⟨(x,z),mem_product.mpr ⟨mem_Icc.mpr hx,mem_Icc.mpr hz⟩,?_⟩
        unfold F
        rw [if_pos (show d (x,z) ∈ Icc 1 (U^2) from hm)]
        exact mem_product.mpr ⟨mem_singleton_self _,hd⟩
      · exact (encode_inj U l).mono (show _ ⊆ (solutions U l : Set (Pair × Pair)) from
          fun _ h => (mem_filter.mp h).1)
    _ ≤ ∑ q ∈ box U, (F q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ box U, B := by
      apply sum_le_sum
      intro q _
      by_cases hq : d q ∈ Icc 1 (U^2)
      · simpa only [F,if_pos hq,card_product,card_singleton,one_mul] using hB (d q) hq
      · simp only [F,if_neg hq,card_empty,Nat.zero_le]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_box,Nat.cast_id]

/-- Uniform in the integer level. The divisor maximum depends only on the box. -/
theorem card_solutions (U : ℕ) (l : ℤ) :
    (solutions U l).card ≤ U^2 * (1 + (Icc 1 (U^2)).sup (fun m => m.divisors.card)) := by
  rw [← (solutions U l).card_filter_add_card_filter_not (fun p => p.1.2 = p.2.2),
    mul_add,mul_one]
  exact Nat.add_le_add (diagonal U l)
    (off_diagonal l (fun _ h => le_sup (f := fun m : ℕ => m.divisors.card) h))

end GrossCrossings.Directional.FourthDifference
