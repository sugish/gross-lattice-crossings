import GrossCrossings.Directional.ReturnArithmetic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination

/-!
# Ordered blocks with repeated determinant

Equal diagonal products imply equal traces in a narrow interval of
arbitrary real centre. For equal traces the fourth diagonal entry is forced,
and a positive sum of off-diagonal entries divides the product difference.
-/

namespace GrossCrossings.Directional.DiagonalTrace

open ReturnArithmetic Finset

variable {a b a' b' u u' : ℤ} {R H : ℝ}

theorem same_trace (hR : 2 * H^2 < R) (ha : |(a:ℝ)-R| ≤ H)
    (hb : |(b:ℝ)-R| ≤ H) (ha' : |(a':ℝ)-R| ≤ H) (hb' : |(b':ℝ)-R| ≤ H)
    (hp : a*b = a'*b') : a+b = a'+b' := by
  have hpos : 0 < R := lt_of_le_of_lt (by nlinarith [sq_nonneg H]) hR
  have h₁ : |((a:ℝ)-R)*((b:ℝ)-R)| ≤ H^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₂ : |((a':ℝ)-R)*((b':ℝ)-R)| ≤ H^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul ha' hb' (abs_nonneg _) ((abs_nonneg _).trans ha')
  have hp' : (a:ℝ)*b = (a':ℝ)*b' := by exact_mod_cast hp
  have he : R * ((a+b-(a'+b') : ℤ) : ℝ) =
      ((a':ℝ)-R)*((b':ℝ)-R) - ((a:ℝ)-R)*((b:ℝ)-R) := by
    push_cast
    linarith only [hp']
  have hs := abs_sub (((a':ℝ)-R)*((b':ℝ)-R)) (((a:ℝ)-R)*((b:ℝ)-R))
  rw [← he,abs_mul,abs_of_pos hpos] at hs
  by_contra h
  have hmin : (1:ℝ) ≤ |((a+b-(a'+b') : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  linarith only [hR,h₁,h₂,hs,mul_le_mul_of_nonneg_left hmin hpos.le]

theorem fourth_entry (ht : a+b = a'+b') : b' = a+b-a' := by omega

theorem product_difference (ht : a+b = a'+b') :
    a*b - a'*b' = (a-a')*(b-a') := by
  rw [fourth_entry ht]
  ring

theorem ordered_eq (ht : a+b = a'+b') (hp : a*b = a'*b')
    (ho : a ≤ b) (ho' : a' ≤ b') : a = a' ∧ b = b' := by
  have he := product_difference ht
  rw [hp, sub_self] at he
  rcases mul_eq_zero.mp he.symm with h | h <;> omega

theorem positive_eq (hd : minor a b u = minor a' b' u')
    (hp : a*b = a'*b') (hu : 0 < u) (hu' : 0 < u') : u = u' := by
  have he : (u-u')*(u+u') = 0 := by
    unfold minor at hd
    linarith only [hp,hd]
  rcases mul_eq_zero.mp he with h | h <;> omega

theorem same_block (hR : 2 * H^2 < R) (ha : |(a:ℝ)-R| ≤ H)
    (hb : |(b:ℝ)-R| ≤ H) (ha' : |(a':ℝ)-R| ≤ H) (hb' : |(b':ℝ)-R| ≤ H)
    (hp : a*b = a'*b') (hd : minor a b u = minor a' b' u')
    (ho : a ≤ b) (ho' : a' ≤ b') (hu : 0 < u) (hu' : 0 < u') :
    (a,b,u) = (a',b',u') := by
  obtain ⟨h₁,h₂⟩ := ordered_eq (same_trace hR ha hb ha' hb' hp) hp ho ho'
  exact Prod.ext h₁ (Prod.ext h₂ (positive_eq hd hp hu hu'))

/-- No restriction is needed on the fourth diagonal. -/
theorem trace_count (A B C : Finset ℤ) (S : Finset (ℤ × ℤ × ℤ × ℤ))
    (h : ∀ p ∈ S, p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2.1 ∈ C ∧
       p.1+p.2.1 = p.2.2.1+p.2.2.2) :
    S.card ≤ A.card * (B.card * C.card) := by
  let f : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun p =>
    (p.1,p.2.1,p.2.2,p.1+p.2.1-p.2.2)
  have hsub : S ⊆ (A ×ˢ B ×ˢ C).image f := by
    rintro ⟨a,b,c,d⟩ hp
    obtain ⟨ha,hb,hc,ht⟩ := h _ hp
    exact mem_image.mpr ⟨(a,b,c),mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,
      congrArg (fun t => (a,b,c,t)) (fourth_entry ht).symm⟩
  simpa only [card_product] using (card_le_card hsub).trans card_image_le

theorem sum_divisor (ht : a+b = a'+b') (hd : minor a b u = minor a' b' u')
    (ho : a ≤ b) (ho' : a' ≤ b') (hu : 0 < u) (hu' : 0 < u')
    (hne : (a,b,u) ≠ (a',b',u')) :
    (u+u').natAbs ∈ ((a-a')*(b-a')).natAbs.divisors := by
  have hne' : a*b - a'*b' ≠ 0 := by
    intro h
    have hp := sub_eq_zero.mp h
    obtain ⟨h₁,h₂⟩ := ordered_eq ht hp ho ho'
    exact hne (Prod.ext h₁ (Prod.ext h₂ (positive_eq hd hp hu hu')))
  rw [← product_difference ht, Nat.mem_divisors]
  have he : a*b - a'*b' = (u+u')*(u-u') := by
    unfold minor at hd
    linarith only [hd]
  exact ⟨⟨(u-u').natAbs,by rw [he,Int.natAbs_mul]⟩,Int.natAbs_ne_zero.mpr hne'⟩

abbrev Block := ℤ × ℤ × ℤ

def Ordered (p : Block) : Prop := p.1 ≤ p.2.1 ∧ 0 < p.2.2

def det (p : Block) := minor p.1 p.2.1 p.2.2

def trace (p : Block) := p.1 + p.2.1

/-- Ordered pairs of distinct positive-shear blocks in a common determinant
and common trace fiber. The divisor count does not charge the diagonal. -/
theorem trace_divisor_count (A B C : Finset ℤ) (S : Finset (Block × Block))
    (hbox : ∀ p ∈ S, p.1.1 ∈ A ∧ p.1.2.1 ∈ B ∧ p.2.1 ∈ C)
    (h : ∀ p ∈ S, Ordered p.1 ∧ Ordered p.2 ∧ p.1 ≠ p.2 ∧
      trace p.1 = trace p.2 ∧ det p.1 = det p.2) :
    S.card ≤ ∑ t ∈ A ×ˢ B ×ˢ C,
      ((t.1-t.2.2)*(t.2.1-t.2.2)).natAbs.divisors.card := by
  let T := A ×ˢ B ×ˢ C
  let divs : Block → Finset ℕ := fun t => ((t.1-t.2.2)*(t.2.1-t.2.2)).natAbs.divisors
  let f : Block × Block → (Σ _ : Block, ℕ) := fun p =>
    ⟨(p.1.1,p.1.2.1,p.2.1),(p.1.2.2+p.2.2.2).natAbs⟩
  have hm : Set.MapsTo f S (T.sigma divs) := by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := hbox _ hp
    obtain ⟨⟨ho,hu⟩,⟨ho',hu'⟩,hne,ht,hd⟩ := h _ hp
    exact mem_sigma.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,
      sum_divisor ht hd ho ho' hu hu' hne⟩
  have hi : Set.InjOn f S := by
    rintro ⟨⟨a,b,u⟩,a',b',u'⟩ hp ⟨⟨c,d,v⟩,c',d',v'⟩ hq he
    obtain ⟨⟨_,hu⟩,⟨_,hu'⟩,_,ht,hd⟩ := h _ hp
    obtain ⟨⟨_,hv⟩,⟨_,hv'⟩,_,ht',hd'⟩ := h _ hq
    have hs : (a,b,a') = (c,d,c') := congrArg Sigma.fst he
    have hs' : (u+u').natAbs = (v+v').natAbs := congrArg (fun z => z.2) he
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl,rfl,rfl⟩ := hs
    dsimp only [trace] at ht ht'
    dsimp only at hu hu' hv hv'
    have hbd : b' = d' := by omega
    subst d'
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
