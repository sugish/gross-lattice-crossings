import GrossCrossings.Directional.SourceMassPrimorial
import GrossCrossings.Directional.PartnerMultiplicity

/-!
# Removing genuinely repeated determinants

Discard a block if some block in the full rectangle has the same
signed determinant and a different diagonal product. The remaining
fibres have at most four elements, accounting for both diagonal orders
and both signs of the shear. This is a bound on full fibres, even when
the retained blocks themselves were sought in a smaller rectangle.
-/

open Finset
namespace GrossCrossings.Directional.SourceMass
open CriticalDensity PartnerMultiplicity
open DiagonalTrace (det)
open ReturnArithmetic (minor)

noncomputable section

def flatten (x : Block) : DiagonalTrace.Block := (x.1.1, x.1.2, x.2)

def fibre (P : Finset Block) (D : ℕ) := (P.filter fun x => detAbs x = D).image flatten

def pairsOff (P : Finset Block) :=
  (collisions (P.image flatten)).filter fun p => prod (PartnerMultiplicity.diagonal p.1) ≠ prod (PartnerMultiplicity.diagonal p.2)

def unflatten (x : DiagonalTrace.Block) : Block := ((x.1,x.2.1),x.2.2)

def excluded (P : Finset Block) := (pairsOff P).image (fun p => unflatten p.1)

theorem excluded_card (P : Finset Block) (Q : Finset Diag) {L : ℕ}
    (hP : ∀ x ∈ P, x.1 ∈ Q) (hQ : ∀ q ∈ Q, 0 < prod q ∧ prod q ≤ (L:ℤ)) :
    (excluded P).card ≤ Q.card^2 * (2 * tauMax L) := by
  have hm : ∀ p ∈ pairsOff P, quad p ∈ Q ×ˢ Q := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨x,hx,he⟩ := mem_image.mp ha
    obtain ⟨y,hy,hf⟩ := mem_image.mp hb
    rw [quad,← he,← hf]
    exact mem_product.mpr ⟨hP x hx,hP y hy⟩
  have hh : ∀ q ∈ Q ×ˢ Q, ((pairsOff P).filter fun p => quad p = q).card ≤ 2*tauMax L := by
    intro q hq
    by_cases he : prod q.1 = prod q.2
    · have hz : ((pairsOff P).filter fun p => quad p = q) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨h,hs⟩ := mem_filter.mp hp
        apply (mem_filter.mp h).2
        rw [← hs] at he
        exact he
      rw [hz,card_empty]
      exact Nat.zero_le _
    obtain ⟨h₁,h₂⟩ := mem_product.mp hq
    have hu : (prod q.1-prod q.2).natAbs ≤ L := by
      have := hQ _ h₁
      have := hQ _ h₂
      omega
    have ht : (prod q.1-prod q.2).natAbs.divisors.card ≤ tauMax L :=
      le_sup (f := fun n : ℕ => n.divisors.card)
        (mem_Icc.mpr ⟨Int.natAbs_pos.mpr (sub_ne_zero.mpr he),hu⟩)
    refine le_trans (different_product _ q ?_ he) (Nat.mul_le_mul_left 2 ht)
    intro p hp
    obtain ⟨h,hs⟩ := mem_filter.mp hp
    exact ⟨hs,(mem_filter.mp (mem_filter.mp h).1).2⟩
  refine card_image_le.trans ?_
  rw [card_eq_sum_card_fiberwise hm]
  exact (sum_le_sum hh).trans_eq (by rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_product,sq])

/-- All determinant signs in this family agree with their absolute
values, and equal diagonal products force equal traces. -/
structure Narrow (P : Finset Block) : Prop where
  positive : ∀ p ∈ P, det (flatten p) = (detAbs p:ℤ)
  trace : ∀ x ∈ P, ∀ y ∈ P, prod x.1 = prod y.1 → x.1.1 + x.1.2 = y.1.1 + y.1.2

variable {P S : Finset Block} {x y : Block}

theorem orbit (hn : Narrow P) (hx : x ∈ P) (hgood : x ∉ excluded P)
    (hy : y ∈ P) (he : detAbs y = detAbs x) :
    (y.1 = x.1 ∨ y.1 = (x.1.2,x.1.1)) ∧ (y.2 = x.2 ∨ y.2 = -x.2) := by
  have hd : det (flatten x) = det (flatten y) := by
    rw [hn.positive _ hx, hn.positive _ hy, he]
  have hp : prod x.1 = prod y.1 := by
    by_contra h
    apply hgood
    exact mem_image.mpr ⟨(flatten x, flatten y),mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩,hd⟩,h⟩,rfl⟩
  have htr := hn.trace x hx y hy hp
  obtain ⟨⟨a,b⟩,u⟩ := x
  obtain ⟨⟨c,d⟩,v⟩ := y
  simp only [flatten,det,minor,prod] at hd hp htr
  constructor
  · have hl := DiagonalTrace.product_difference htr
    rw [hp,sub_self] at hl
    simp only [Prod.mk.injEq]
    rcases mul_eq_zero.mp hl.symm with h | h <;> omega
  have hv : (u-v)*(u+v) = 0 := by linarith only [hd,hp]
  rcases mul_eq_zero.mp hv with h | h <;> omega

theorem fibre_card (hn : Narrow P) (hx : x ∈ P) (hgood : x ∉ excluded P) :
    (P.filter fun y => detAbs y = detAbs x).card ≤ 4 := by
  let A : Finset Diag := {x.1,(x.1.2,x.1.1)}
  let B : Finset ℤ := {x.2,-x.2}
  have ha : A.card ≤ 2 := card_insert_le .. |>.trans (by simp)
  have hb : B.card ≤ 2 := card_insert_le .. |>.trans (by simp)
  have ht : (P.filter fun y => detAbs y = detAbs x) ⊆ A ×ˢ B := by
    intro y hy
    obtain ⟨hm,he⟩ := mem_filter.mp hy
    have ho := orbit hn hx hgood hm he
    simpa only [A,B,mem_product,mem_insert,mem_singleton] using ho
  exact (card_le_card ht).trans ((card_product ..).le.trans (Nat.mul_le_mul ha hb))

theorem image_lower (hn : Narrow P) (hS : S ⊆ P) :
    S.card ≤ (excluded P).card + (S \ excluded P |>.image detAbs).card * 4 := by
  let G := S \ excluded P
  have hg : G.card ≤ (G.image detAbs).card * 4 := by
    rw [card_eq_sum_card_fiberwise (f := detAbs) (fun x (hx : x ∈ G) => mem_image_of_mem detAbs hx)]
    have ht : ∀ D ∈ G.image detAbs, (G.filter fun y => detAbs y = D).card ≤ 4 := by
      intro D hD
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hD
      refine le_trans (card_le_card (filter_subset_filter _ (Subset.trans (sdiff_subset ..) hS))) ?_
      exact fibre_card hn (hS (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2
    exact (sum_le_sum ht).trans_eq (by rw [sum_const,nsmul_eq_mul,Nat.cast_id])
  have ht : S ⊆ excluded P ∪ G := fun x hx => mem_union.mpr
    (or_iff_not_imp_left.mpr fun h => mem_sdiff.mpr ⟨hx,h⟩)
  exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add_left hg _))

end
end GrossCrossings.Directional.SourceMass
