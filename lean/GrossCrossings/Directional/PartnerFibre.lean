import GrossCrossings.Directional.GapProduct
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residue fibres of the actual partner frequencies

For a Möbius divisor b the integer frequency is t(E/b). Its class
modulo D, after multiplication by b, is the class of t(E-D). We use
this implication directly, including for the zero residue, without
requiring b to divide E-D. For fixed signs of t and t(E-D), the
remaining factors lie in one of the positive rectangles counted by
`GapProduct`.
-/

namespace GrossCrossings.Directional.PartnerFibre

open Finset

abbrev Mode := ℕ × ℤ

def frequency (b : ℕ) (p : Mode) : ℤ := p.2 * ((p.1 / b : ℕ) : ℤ)

def shifted (D : ℕ) (p : Mode) : ℤ := p.2 * ((p.1:ℤ) - D)

def signs (D : ℕ) (p : Mode) : Bool × Bool :=
  (decide (p.2 < 0), decide (shifted D p < 0))

def factors (D : ℕ) (p : Mode) : ℕ × ℕ :=
  (p.2.natAbs, ((p.1:ℤ) - D).natAbs)

def residue (D : ℕ) (r : ℤ) (s : Bool) : ℕ :=
  ((if s then -r else r) % (D:ℤ)).toNat

variable {D b T B : ℕ} {r : ℤ} {p q : Mode}

theorem shift_mod (hb : b ∣ p.1) (h : frequency b p ≡ r [ZMOD D]) :
    shifted D p ≡ (b:ℤ)*r [ZMOD D] := by
  have hid : (b:ℤ) * ((p.1 / b : ℕ) : ℤ) = p.1 := by
    exact_mod_cast Nat.mul_div_cancel' hb
  apply Int.ModEq.trans _ (h.mul_left (b:ℤ))
  rw [Int.modEq_iff_dvd]
  unfold frequency shifted
  refine ⟨p.2,?_⟩
  linarith only [congrArg (fun v => p.2*v) hid]

theorem shifted_ne_zero (hd : 1 < D) (hc : D.Coprime p.1) (ht : p.2 ≠ 0) :
    shifted D p ≠ 0 := by
  have hne : p.1 ≠ D := by
    intro he
    have h := hc.gcd_eq_one
    rw [he,Nat.gcd_self] at h
    omega
  exact mul_ne_zero ht (sub_ne_zero.mpr (by omega))

private theorem nat_res {x : ℕ} (h : (x:ℤ) ≡ r [ZMOD D]) :
    x ≡ (r % (D:ℤ)).toNat [MOD D] := by
  change (x:ℤ) % (D:ℤ) = r % (D:ℤ) at h
  change x % D = (r % (D:ℤ)).toNat % D
  rw [← h, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_mod]

private theorem signed_res {x : ℤ} (h : x ≡ r [ZMOD D]) :
    x.natAbs ≡ residue D r (decide (x < 0)) [MOD D] := by
  unfold residue
  by_cases hx : x < 0
  · rw [if_pos (by simp [hx])]
    apply nat_res
    rw [show (x.natAbs:ℤ) = -x by omega]
    exact h.neg
  · rw [if_neg (by simp [hx])]
    apply nat_res
    rw [show (x.natAbs:ℤ) = x by omega]
    exact h

private theorem signed_inj {x y : ℤ} (hs : decide (x < 0) = decide (y < 0))
    (ha : x.natAbs = y.natAbs) : x = y := by
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [hx,hy] at hs <;> omega

theorem factors_inj (ht : p.2 ≠ 0) (hs : signs D p = signs D q)
    (hf : factors D p = factors D q) : p = q := by
  simp only [signs,Prod.mk.injEq] at hs
  simp only [factors,Prod.mk.injEq] at hf
  have he := signed_inj hs.1 hf.1
  have hv : (shifted D p).natAbs = (shifted D q).natAbs := by
    unfold shifted
    rw [Int.natAbs_mul,Int.natAbs_mul,hf.1,hf.2]
  have hp := signed_inj hs.2 hv
  unfold shifted at hp
  rw [← he] at hp
  exact Prod.ext (by have hz := mul_left_cancel₀ ht hp; omega) he

theorem mem_positive_pair (hd : 1 < D) (hc : D.Coprime p.1) (hb : b ∣ p.1)
    (ht : p.2 ≠ 0) (htop : p.2.natAbs ≤ T) (hbase : ((p.1:ℤ)-D).natAbs ≤ B)
    (h : frequency b p ≡ r [ZMOD D]) :
    factors D p ∈ GapProduct.pairs T B (residue D ((b:ℤ)*r) (signs D p).2) D := by
  have hn := shifted_ne_zero hd hc ht
  have hprod := signed_res (shift_mod hb h)
  unfold shifted at hn
  have hp := right_ne_zero_of_mul hn
  rw [show (shifted D p).natAbs = p.2.natAbs * ((p.1:ℤ)-D).natAbs
    by exact Int.natAbs_mul _ _] at hprod
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr ht,htop⟩,mem_Icc.mpr ⟨Int.natAbs_pos.mpr hp,hbase⟩⟩,
    hprod⟩


/-- A shell in t and a finite list of determinants. The zero mode is
excluded, but the residue of a contributing frequency may be zero. -/
def modes (S : Finset ℕ) (L : Finset ℤ) (D b : ℕ) : Finset Mode :=
  (S ×ˢ L).filter fun p => D.Coprime p.1 ∧ b ∣ p.1 ∧ p.2 ≠ 0

def fibre (S : Finset ℕ) (L : Finset ℤ) (D b : ℕ) (r : ℤ) : Finset Mode :=
  (modes S L D b).filter fun p => frequency b p ≡ r [ZMOD D]

def bound (D T B : ℕ) : ℕ :=
  4 * ((T*B/D+1) * (Icc 1 (T*B)).sup (fun n => n.divisors.card))

/-- All four choices of signs are retained even in the zero class.
The bound includes overlapping or asymmetric selections of signed modes. -/
theorem fibre_le (S : Finset ℕ) (L : Finset ℤ) (b : ℕ) (r : ℤ)
    (hd : 1 < D) (ht : ∀ t ∈ L, t.natAbs ≤ T)
    (he : ∀ E ∈ S, ((E:ℤ)-D).natAbs ≤ B) :
    (fibre S L D b r).card ≤ bound D T B := by
  let F : Bool × Bool → Finset (ℕ × ℕ) := fun s =>
    GapProduct.pairs T B (residue D ((b:ℤ)*r) s.2) D
  let f : Mode → (Σ _ : Bool × Bool, ℕ × ℕ) := fun p => ⟨signs D p, factors D p⟩
  have hm : Set.MapsTo f (fibre S L D b r) (univ.sigma F) := by
    intro p hp
    obtain ⟨hm,hr⟩ := mem_filter.mp hp
    obtain ⟨hp',hc,hb,hne⟩ := mem_filter.mp hm
    obtain ⟨hs,hl⟩ := mem_product.mp hp'
    exact mem_sigma.mpr ⟨mem_univ _,mem_positive_pair hd hc hb hne (ht _ hl) (he _ hs) hr⟩
  have hi : Set.InjOn f (fibre S L D b r) := by
    intro p hp q _ hpq
    have ht := (mem_filter.mp (mem_filter.mp hp).1).2.2.2
    exact factors_inj (D := D) ht (congrArg Sigma.fst hpq)
      (congrArg (fun z : (Σ _ : Bool × Bool, ℕ × ℕ) => z.2) hpq)
  calc
    _ ≤ (univ.sigma F).card := card_le_card_of_injOn f hm hi
    _ = ∑ s, (F s).card := card_sigma _ _
    _ ≤ ∑ _s : Bool × Bool, (T*B/D+1) *
        (Icc 1 (T*B)).sup (fun n => n.divisors.card) :=
      sum_le_sum (fun s _ => GapProduct.card_pairs _ _ _ _)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      rfl

end GrossCrossings.Directional.PartnerFibre
