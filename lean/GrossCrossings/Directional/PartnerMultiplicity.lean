import GrossCrossings.Directional.DiagonalTrace
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Multiplicities of minors in arbitrary boxes

The diagonal entries are positive integers, in either order. The shear
may have either sign or vanish. No condition on the width of the box or
on the ratio of the shear and diagonal scales is used. Any restriction
to primitive blocks, parity classes or a smaller region is allowed.
-/

namespace GrossCrossings.Directional.PartnerMultiplicity

open Finset DiagonalTrace ReturnArithmetic

abbrev Diag := ℤ × ℤ
abbrev Pair := Block × Block

def diagonal (p : Block) : Diag := (p.1,p.2.1)

def prod (q : Diag) : ℤ := q.1 * q.2

def quad (p : Pair) : Diag × Diag := (diagonal p.1,diagonal p.2)

def collisions (P : Finset Block) : Finset Pair :=
  (P ×ˢ P).filter fun p => det p.1 = det p.2

def mult (P : Finset Block) (D : ℕ) : ℕ :=
  (P.filter fun p => det p = (D:ℤ)).card

def tauMax (L : ℕ) : ℕ := (Icc 1 L).sup (fun n => n.divisors.card)

private theorem tau_bound {z : ℤ} {L : ℕ} (hn : z ≠ 0) (hl : z.natAbs ≤ L) :
    z.natAbs.divisors.card ≤ tauMax L :=
  le_sup (f := fun n : ℕ => n.divisors.card) (mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn,hl⟩)

/-- Each fixed first block has at most two partners per positive
divisor of its diagonal product in the equal-product case. -/
theorem same_product (S : Finset Pair) (x : Block)
    (h : ∀ p ∈ S, p.1 = x ∧ det p.1 = det p.2 ∧
      prod (diagonal p.1) = prod (diagonal p.2) ∧ 0 < p.2.1)
    (hx : prod (diagonal x) ≠ 0) :
    S.card ≤ 2 * (prod (diagonal x)).natAbs.divisors.card := by
  let f : Pair → Bool × ℕ := fun p => (decide (p.2.2.2 < 0),p.2.1.natAbs)
  let T := (univ : Finset Bool) ×ˢ (prod (diagonal x)).natAbs.divisors
  have hm : Set.MapsTo f S T := by
    intro p hp
    obtain ⟨he,_,hd,_⟩ := h p hp
    rw [he] at hd
    exact mem_product.mpr ⟨mem_univ _,Nat.mem_divisors.mpr
      ⟨⟨p.2.2.1.natAbs,by rw [hd]; exact Int.natAbs_mul _ _⟩,Int.natAbs_ne_zero.mpr hx⟩⟩
  have hi : Set.InjOn f S := by
    rintro ⟨p,a,b,u⟩ hp ⟨q,c,d,v⟩ hq he
    obtain ⟨hp',hd,hprod,ha⟩ := h _ hp
    obtain ⟨hq',hd',hprod',hc⟩ := h _ hq
    simp only [f,Prod.mk.injEq] at he
    dsimp only at hp' hq' ha hc
    subst p
    subst q
    dsimp only [prod,diagonal] at hprod hprod'
    have hac : a = c := by omega
    subst c
    have hbd := mul_left_cancel₀ ha.ne' (hprod.symm.trans hprod')
    subst d
    dsimp only [det,minor] at hd hd'
    have hsq : (u-v)*(u+v) = 0 := by linarith only [hd,hd']
    have huv : u = v := by
      rcases mul_eq_zero.mp hsq with h | h
      · omega
      · by_cases hu : u < 0 <;> by_cases hv : v < 0 <;> simp [hu,hv] at he <;> omega
    subst v
    rfl
  have hle := card_le_card_of_injOn f hm hi
  rw [show T = (univ : Finset Bool) ×ˢ (prod (diagonal x)).natAbs.divisors from rfl,
    card_product] at hle
  exact hle

/-- For different products, the absolute value and sign of the nonzero
sum of the shears determine their difference and hence the ordered pair. -/
theorem different_product (S : Finset Pair) (x : Diag × Diag)
    (h : ∀ p ∈ S, quad p = x ∧ det p.1 = det p.2)
    (hx : prod x.1 ≠ prod x.2) :
    S.card ≤ 2 * (prod x.1-prod x.2).natAbs.divisors.card := by
  let f : Pair → Bool × ℕ := fun p =>
    (decide (p.1.2.2+p.2.2.2 < 0),(p.1.2.2+p.2.2.2).natAbs)
  let T := (univ : Finset Bool) ×ˢ (prod x.1-prod x.2).natAbs.divisors
  have heq : ∀ p ∈ S, prod x.1-prod x.2 =
      (p.1.2.2+p.2.2.2)*(p.1.2.2-p.2.2.2) := by
    intro p hp
    obtain ⟨he,hd⟩ := h p hp
    rw [← he]
    dsimp only [prod,quad,diagonal,det,minor] at hd ⊢
    linarith only [hd]
  have hm : Set.MapsTo f S T := by
    intro p hp
    exact mem_product.mpr ⟨mem_univ _,Nat.mem_divisors.mpr
      ⟨⟨(p.1.2.2-p.2.2.2).natAbs,by rw [heq p hp]; exact Int.natAbs_mul _ _⟩,
        Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hx)⟩⟩
  have hi : Set.InjOn f S := by
    rintro ⟨⟨a,b,u⟩,c,d,v⟩ hp ⟨⟨a',b',u'⟩,c',d',v'⟩ hq he
    have hdi := (h _ hp).1.trans (h _ hq).1.symm
    simp only [quad,diagonal,Prod.mk.injEq] at hdi
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := hdi
    simp only [f,Prod.mk.injEq] at he
    have hsum : u+v = u'+v' := by
      by_cases hu : u+v < 0 <;> by_cases hv : u'+v' < 0 <;> simp [hu,hv] at he <;> omega
    have h1 := heq _ hp
    have h2 := heq _ hq
    dsimp only at h1 h2
    rw [← hsum] at h2
    have hn : u+v ≠ 0 := left_ne_zero_of_mul (h1 ▸ sub_ne_zero.mpr hx)
    have hdiff := mul_left_cancel₀ hn (h1.symm.trans h2)
    have huu : u = u' := by omega
    have hvv : v = v' := by omega
    subst u'
    subst v'
    rfl
  have hle := card_le_card_of_injOn f hm hi
  rw [show T = (univ : Finset Bool) ×ˢ (prod x.1-prod x.2).natAbs.divisors from rfl,
    card_product] at hle
  exact hle


private theorem card_bound {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (N : ℕ)
    (hm : ∀ x ∈ s, f x ∈ t) (hc : ∀ y ∈ t, (s.filter fun x => f x = y).card ≤ N) :
    s.card ≤ t.card * N := by
  calc
    _ = ∑ x ∈ s, (1:ℕ) := by simp
    _ = ∑ y ∈ t, ∑ _x ∈ s.filter (fun x => f x = y), (1:ℕ) :=
      (sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))).symm
    _ ≤ ∑ _y ∈ t, N := by
      apply sum_le_sum
      intro y hy
      simpa using hc y hy
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]

/-- Counts all ordered collisions, even when the determinant is not positive. -/
theorem collision_bound (P : Finset Block) {L : ℕ}
    (h : ∀ p ∈ P, 0 < p.1 ∧ 0 < prod (diagonal p) ∧ prod (diagonal p) ≤ (L:ℤ)) :
    (collisions P).card ≤
      2 * tauMax L * (P.card + (P.image diagonal).card^2) := by
  let eq : Pair → Prop := fun p => prod (diagonal p.1) = prod (diagonal p.2)
  let _ : DecidablePred eq := fun p => decEq _ _
  have same : ((collisions P).filter eq).card ≤ P.card * (2 * tauMax L) := by
    apply card_bound _ _ Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    intro x hx
    obtain ⟨_,hp,hl⟩ := h _ hx
    refine le_trans (same_product _ x ?_ hp.ne') (Nat.mul_le_mul_left 2 (tau_bound hp.ne' (by omega)))
    intro p hmem
    obtain ⟨hm,he⟩ := mem_filter.mp hmem
    obtain ⟨hm,hprod⟩ := mem_filter.mp hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    exact ⟨he,hd,hprod,(h _ (mem_product.mp hm).2).1⟩
  have diff : ((collisions P).filter fun x => ¬eq x).card ≤
      ((P.image diagonal) ×ˢ (P.image diagonal)).card * (2 * tauMax L) := by
    apply card_bound _ _ quad
    · intro p hp
      obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩
    intro x hx
    by_cases he : prod x.1 = prod x.2
    · have hempty : ((collisions P).filter (fun p => ¬ eq p)).filter
          (fun p => quad p = x) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨hm,hs⟩ := mem_filter.mp hp
        apply (mem_filter.mp hm).2
        rw [← hs] at he
        exact he
      rw [hempty,card_empty]
      exact Nat.zero_le _
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
    obtain ⟨p,hp,hp'⟩ := mem_image.mp hx₁
    obtain ⟨q,hq,hq'⟩ := mem_image.mp hx₂
    have hbound : (prod x.1-prod x.2).natAbs ≤ L := by
      rw [← hp',← hq']
      have hs := (h _ hp).2
      have ht := (h _ hq).2
      omega
    refine le_trans (different_product _ x ?_ he)
      (Nat.mul_le_mul_left 2 (tau_bound (sub_ne_zero.mpr he) hbound))
    intro p hp
    obtain ⟨hm,hquad⟩ := mem_filter.mp hp
    exact ⟨hquad,(mem_filter.mp (mem_filter.mp hm).1).2⟩
  rw [← (collisions P).card_filter_add_card_filter_not eq]
  rw [card_product] at diff
  exact (Nat.add_le_add same diff).trans_eq (by ring)

private theorem sum_fibres_le {α : Type*} (P : Finset α) (f : α → ℤ) (S : Finset ℕ) :
    (∑ D ∈ S, (P.filter fun p => f p = (D:ℤ)).card) ≤ P.card := by
  let F (D : ℕ) := P.filter fun p => f p = (D:ℤ)
  have hm : Set.MapsTo (fun z : (Σ _ : ℕ, α) => z.2) (S.sigma F) P :=
    fun z hz => (mem_filter.mp (mem_sigma.mp hz).2).1
  have hi : Set.InjOn (fun z : (Σ _ : ℕ, α) => z.2) (S.sigma F) := by
    rintro ⟨d,p⟩ hp ⟨e,q⟩ hq he
    change p = q at he
    subst q
    have hd : f p = d := (mem_filter.mp (mem_sigma.mp hp).2).2
    have he' : f p = e := (mem_filter.mp (mem_sigma.mp hq).2).2
    have hde : d = e := by omega
    subst e
    rfl
  have hh := card_le_card_of_injOn _ hm hi
  rw [card_sigma] at hh
  exact hh

theorem first_moment (P : Finset Block) (S : Finset ℕ) :
    (∑ D ∈ S, mult P D) ≤ P.card :=
  sum_fibres_le P det S

theorem second_le_collisions (P : Finset Block) (S : Finset ℕ) :
    (∑ D ∈ S, (mult P D)^2) ≤ (collisions P).card := by
  apply le_trans _ (sum_fibres_le (collisions P) (fun p => det p.1) S)
  apply sum_le_sum
  intro D _
  unfold mult
  rw [sq,← card_product]
  apply card_le_card
  intro p hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hd.trans he.symm⟩,hd⟩

theorem second_moment (P : Finset Block) (S : Finset ℕ) {L : ℕ}
    (h : ∀ p ∈ P, 0 < p.1 ∧ 0 < prod (diagonal p) ∧ prod (diagonal p) ≤ (L:ℤ)) :
    (∑ D ∈ S, (mult P D)^2) ≤ 2 * tauMax L * (P.card + (P.image diagonal).card^2) :=
  (second_le_collisions P S).trans (collision_bound P h)


/-- A finite rectangular version for an arbitrary subset of the box. -/
theorem rectangle (A B U : Finset ℤ) (P : Finset Block) (S : Finset ℕ) {L : ℕ}
    (hbox : P ⊆ A ×ˢ B ×ˢ U)
    (h : ∀ p ∈ P, 0 < p.1 ∧ 0 < prod (diagonal p) ∧ prod (diagonal p) ≤ (L:ℤ)) :
    (∑ D ∈ S, mult P D) ≤ A.card*B.card*U.card ∧
    (∑ D ∈ S, (mult P D)^2) ≤
      2 * tauMax L * (A.card*B.card*U.card + (A.card*B.card)^2) := by
  have hp : P.card ≤ A.card*B.card*U.card := by
    simpa only [card_product,Nat.mul_assoc] using card_le_card hbox
  have hd : P.image diagonal ⊆ A ×ˢ B := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb⟩ := mem_product.mp (hbox hp)
    exact mem_product.mpr ⟨ha,(mem_product.mp hb).1⟩
  have hcard := card_le_card hd
  rw [card_product] at hcard
  exact ⟨(first_moment P S).trans hp,(second_moment P S h).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add hp (Nat.pow_le_pow_left hcard 2)))⟩

def interval (R H : ℕ) : Finset ℤ := Icc ((R:ℤ)-H) ((R:ℤ)+H)

theorem card_interval (R H : ℕ) : (interval R H).card = 2*H+1 := by
  rw [interval,Int.card_Icc]
  omega

def box (R H U : ℕ) : Finset Block :=
  interval R H ×ˢ interval R H ×ˢ interval 0 U

/-- The full signed integer box, including both diagonal orders,
with arbitrary parity, primitivity or other filters allowed via P. -/
theorem box_moments {R H U : ℕ} (hR : H < R) (P : Finset Block) (S : Finset ℕ)
    (hbox : P ⊆ box R H U) :
    (∑ D ∈ S, mult P D) ≤ (2*H+1)^2 * (2*U+1) ∧
    (∑ D ∈ S, (mult P D)^2) ≤
      2 * tauMax ((R+H)^2) * ((2*H+1)^2 * (2*U+1) + (2*H+1)^4) := by
  have h : ∀ p ∈ P, 0 < p.1 ∧ 0 < prod (diagonal p) ∧
      prod (diagonal p) ≤ (((R+H)^2 : ℕ) : ℤ) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp (hbox hp)
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp (mem_product.mp hb).1
    have ha0 : 0 < p.1 := by omega
    have hb0 : 0 < p.2.1 := by omega
    refine ⟨ha0, mul_pos ha0 hb0, ?_⟩
    rw [Nat.cast_pow,Nat.cast_add,sq]
    exact mul_le_mul ha₂ hb₂ hb0.le (ha0.le.trans ha₂)
  have hr := rectangle (interval R H) (interval R H) (interval 0 U) P S hbox h
  rw [card_interval,card_interval,← sq,← pow_mul] at hr
  exact hr

end GrossCrossings.Directional.PartnerMultiplicity
