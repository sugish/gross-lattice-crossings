import GrossCrossings.Directional.DiagonalTrace

/-!
# All collisions of ordered blocks in a narrow box

Repeated leading minors have an exact divisor-sum upper bound. Ordered
diagonals and positive shear remove the deterministic permutation and
sign symmetries. The divisor count of zero is zero in this formula.
-/

namespace GrossCrossings.Directional.DiagonalTrace

open ReturnArithmetic Finset

def InWindow (R H : ℝ) (p : Block) : Prop :=
  |(p.1:ℝ)-R| ≤ H ∧ |(p.2.1:ℝ)-R| ≤ H

theorem product_divisor_count {R H : ℝ} (hR : 2 * H^2 < R)
    (A B C D : Finset ℤ) (S : Finset (Block × Block))
    (hbox : ∀ p ∈ S, p.1.1 ∈ A ∧ p.1.2.1 ∈ B ∧ p.2.1 ∈ C ∧ p.2.2.1 ∈ D)
    (h : ∀ p ∈ S, Ordered p.1 ∧ Ordered p.2 ∧ InWindow R H p.1 ∧ InWindow R H p.2 ∧
      p.1 ≠ p.2 ∧ det p.1 = det p.2) :
    S.card ≤ ∑ t ∈ A ×ˢ B ×ˢ C ×ˢ D,
      (t.1*t.2.1-t.2.2.1*t.2.2.2).natAbs.divisors.card := by
  let T := A ×ˢ B ×ˢ C ×ˢ D
  let divs : ℤ × ℤ × ℤ × ℤ → Finset ℕ := fun t =>
    (t.1*t.2.1-t.2.2.1*t.2.2.2).natAbs.divisors
  let f : Block × Block → (Σ _ : ℤ × ℤ × ℤ × ℤ, ℕ) := fun p =>
    ⟨(p.1.1,p.1.2.1,p.2.1,p.2.2.1),(p.1.2.2+p.2.2.2).natAbs⟩
  have hm : Set.MapsTo f S (T.sigma divs) := by
    rintro ⟨⟨a,b,u⟩,a',b',u'⟩ hp
    obtain ⟨ha,hb,hc,hd'⟩ := hbox _ hp
    obtain ⟨⟨ho,hu⟩,⟨ho',hu'⟩,⟨hx,hy⟩,⟨hx',hy'⟩,hne,hd⟩ := h _ hp
    refine mem_sigma.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr
      ⟨hb,mem_product.mpr ⟨hc,hd'⟩⟩⟩,?_⟩
    have hne' : a*b - a'*b' ≠ 0 := by
      intro he
      exact hne (same_block hR hx hy hx' hy' (sub_eq_zero.mp he) hd ho ho' hu hu')
    have he : a*b - a'*b' = (u+u')*(u-u') := by
      simp only [det,minor] at hd
      linarith only [hd]
    change (u+u').natAbs ∈ (a*b-a'*b').natAbs.divisors
    exact Nat.mem_divisors.mpr
      ⟨⟨(u-u').natAbs,by rw [he,Int.natAbs_mul]⟩,Int.natAbs_ne_zero.mpr hne'⟩
  have hi : Set.InjOn f S := by
    rintro ⟨⟨a,b,u⟩,a',b',u'⟩ hp ⟨⟨c,d,v⟩,c',d',v'⟩ hq he
    obtain ⟨⟨_,hu⟩,⟨_,hu'⟩,_,_,_,hd⟩ := h _ hp
    obtain ⟨⟨_,hv⟩,⟨_,hv'⟩,_,_,_,hd'⟩ := h _ hq
    have hs : (a,b,a',b') = (c,d,c',d') := congrArg Sigma.fst he
    have hs' : (u+u').natAbs = (v+v').natAbs := congrArg (fun z => z.2) he
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hs
    dsimp only at hu hu' hv hv'
    have he' : u+u' = v+v' := by omega
    have ha : (u+u')*(u-u') = (v+v')*(v-v') := by
      simp only [det,minor] at hd hd'
      linarith only [hd,hd']
    rw [← he'] at ha
    have hdif := mul_left_cancel₀ (show u+u' ≠ 0 by omega) ha
    have huv : u = v := by omega
    have huv' : u' = v' := by omega
    rw [huv,huv']
  have hle := card_le_card_of_injOn f hm hi
  rw [card_sigma] at hle
  exact hle

end GrossCrossings.Directional.DiagonalTrace
