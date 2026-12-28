import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pairs whose product is in one residue class

Use all positive factors, including nonunits. The bound is uniform in
the residue and dominates the count on every subset of the rectangle.
-/

namespace GrossCrossings.Directional.GapProduct
open Finset

def products (N a d : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => n ≡ a [MOD d])

def pairs (G P a d : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 G ×ˢ Icc 1 P).filter (fun x => x.1*x.2 ≡ a [MOD d])

/-- A residue and the integer quotient determine the product. -/
theorem card_products (N a d : ℕ) :
    (products N a d).card ≤ N/d+1 := by
  rw [← card_range (N/d+1)]
  apply card_le_card_of_injOn (fun n => n/d)
  · intro n hn
    have h := (mem_Icc.mp (mem_filter.mp hn).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
  · intro n hn m hm he
    have hr := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
    change n%d = m%d at hr
    change n/d = m/d at he
    have h := Nat.mod_add_div n d
    rw [hr,he,Nat.mod_add_div] at h
    exact h.symm

/-- Grouping by the exact product costs at most its divisor count. -/
theorem divisor_sum (G P a d : ℕ) :
    (pairs G P a d).card ≤ ∑ n ∈ products (G*P) a d, n.divisors.card := by
  let F (n : ℕ) := (Icc 1 G ×ˢ Icc 1 P).filter (fun x => x.1*x.2 = n)
  calc
    _ ≤ ((products (G*P) a d).biUnion F).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hb,hr⟩ := mem_filter.mp hx
      obtain ⟨hg,ht⟩ := mem_product.mp hb
      have h := mem_Icc.mpr (show 1 ≤ x.1*x.2 ∧ x.1*x.2 ≤ G*P from
        ⟨Nat.mul_pos (mem_Icc.mp hg).1 (mem_Icc.mp ht).1,
        Nat.mul_le_mul (mem_Icc.mp hg).2 (mem_Icc.mp ht).2⟩)
      exact mem_biUnion.mpr ⟨x.1*x.2,mem_filter.mpr ⟨h,hr⟩,mem_filter.mpr ⟨hb,rfl⟩⟩
    _ ≤ ∑ n ∈ products (G*P) a d, (F n).card := card_biUnion_le
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      have hpn : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
      apply card_le_card_of_injOn Prod.fst
      · intro x hx
        exact Nat.mem_divisors.mpr ⟨⟨x.2,(mem_filter.mp hx).2.symm⟩,hpn.ne'⟩
      · intro x hx y hy he
        have hg : 0 < x.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hx).1).1).1
        have h₁ : x.1*x.2 = n := (mem_filter.mp hx).2
        have h₂ : y.1*y.2 = n := (mem_filter.mp hy).2
        change x.1 = y.1 at he
        rw [← he] at h₂
        exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hg (h₁.trans h₂.symm))

theorem card_pairs_le {G P B : ℕ} (a d : ℕ)
    (hB : ∀ n ∈ Icc 1 (G*P), n.divisors.card ≤ B) :
    (pairs G P a d).card ≤ (G*P/d+1)*B := by
  apply (divisor_sum G P a d).trans
  calc
    _ ≤ ∑ _n ∈ products (G*P) a d, B := by
      apply sum_le_sum
      intro n hn
      exact hB n (mem_filter.mp hn).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right B (card_products _ _ _)

/-- The explicit maximum is zero if the rectangle is empty.
For positive moduli this is the usual residue class estimate. -/
theorem card_pairs (G P a d : ℕ) :
    (pairs G P a d).card ≤
      (G*P/d+1)*(Icc 1 (G*P)).sup (fun n => n.divisors.card) :=
  card_pairs_le a d (fun _ hn => le_sup (f := fun n : ℕ => n.divisors.card) hn)

theorem shell_bound (S : Finset (ℕ × ℕ)) {G P a d : ℕ}
    (hs : ∀ x ∈ S, (1 ≤ x.1 ∧ x.1 ≤ G) ∧ (1 ≤ x.2 ∧ x.2 ≤ P) ∧
      x.1*x.2 ≡ a [MOD d]) :
    S.card ≤ (G*P/d+1)*(Icc 1 (G*P)).sup (fun n => n.divisors.card) := by
  apply le_trans _ (card_pairs G P a d)
  apply card_le_card
  intro x hx
  obtain ⟨hg,ht,hr⟩ := hs x hx
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr hg,mem_Icc.mpr ht⟩,hr⟩

end GrossCrossings.Directional.GapProduct
