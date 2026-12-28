import GrossCrossings.Directional.CriticalDensityTail
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Int

/-!
# Individual-prime bound for actual integral blocks

The off-diagonal entry can be negative. No squarefree, parity or
primitivity conditions are needed for the upper bound. It remains true
at the prime two, and if the two possible roots coincide.
-/

namespace GrossCrossings.Directional.CriticalDensity
open Finset
noncomputable section

variable {p U : ℕ} {l : ℤ}

/-- Fix one solution. Every other solution is congruent to it or its
negative, even when the right side is zero modulo p. -/
theorem two_roots {a b x y : ℤ} (hp : Nat.Prime p)
    (hx : (p : ℤ) ∣ a*b-x^2) (hy : (p : ℤ) ∣ a*b-y^2) :
    x ≡ y [ZMOD (p : ℤ)] ∨ x ≡ -y [ZMOD (p : ℤ)] := by
  have h : (p : ℤ) ∣ (y-x)*(y+x) := by
    rw [show (y-x)*(y+x) = (a*b-x^2)-(a*b-y^2) by ring]
    exact dvd_sub hx hy
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h₁ | h₂
  · exact Or.inl (Int.modEq_iff_dvd.mpr h₁)
  · apply Or.inr
    rw [Int.modEq_iff_dvd,show -y-x = -(y+x) by ring]
    exact dvd_neg.mpr h₂

private theorem residue_count (s : Finset ℤ) (hp : 0 < p)
    (hs : ∀ x ∈ s, l ≤ x ∧ x ≤ l + U) (r : ℤ) :
    (s.filter (fun x => x ≡ r [ZMOD (p : ℤ)])).card ≤ U/p + 1 := by
  let T := s.filter (fun x => x ≡ r [ZMOD (p : ℤ)])
  let slot := fun x : ℤ => (x-l)/(p : ℤ)
  have hi : Set.InjOn slot (T : Set ℤ) := by
    intro x hx y hy he
    have hm := ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm).sub_right l
    change (x-l) % (p : ℤ) = (y-l) % p at hm
    change (x-l) / (p : ℤ) = (y-l) / p at he
    have h1 := Int.emod_add_mul_ediv (x-l) p
    have h2 := Int.emod_add_mul_ediv (y-l) p
    rw [hm,he] at h1
    omega
  have hsub : T.image slot ⊆ Icc (0 : ℤ) ((U/p : ℕ) : ℤ) := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    have hb := hs x (mem_filter.mp hx).1
    rw [mem_Icc,Int.natCast_ediv]
    exact ⟨Int.ediv_nonneg (by omega) (Int.natCast_nonneg _),
      Int.ediv_le_ediv (by omega) (by omega)⟩
  have hcount := card_le_card hsub
  rw [card_image_of_injOn hi, Int.card_Icc] at hcount
  simpa [-Int.natCast_ediv] using hcount

/-- Count any subset of the integral interval with span U. -/
theorem two_root_count (s : Finset ℤ) (hp : Nat.Prime p)
    (hs : ∀ x ∈ s, l ≤ x ∧ x ≤ l + U) {a b : ℤ}
    (hm : ∀ x ∈ s, (p : ℤ) ∣ a*b-x^2) :
    s.card ≤ 2*(U/p+1) := by
  rcases s.eq_empty_or_nonempty with h | ⟨r,hr⟩
  · simp [h]
  let part (z : ℤ) := s.filter (fun x => x ≡ z [ZMOD (p : ℤ)])
  have hsub : s ⊆ part r ∪ part (-r) := by
    intro x hx
    rcases two_roots hp (hm x hx) (hm r hr) with hh|hh
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,hh⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx,hh⟩))
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add (residue_count s hp.pos hs r) (residue_count s hp.pos hs (-r))))

abbrev Block := (ℤ × ℤ) × ℤ

def detAbs (C : Block) : ℕ := (C.1.1 * C.1.2 - C.2^2).natAbs

def blockMass (B : Finset Block) (T : ℝ) (D : ℕ) : ℝ :=
  ((B.filter (fun C => detAbs C = D)).card : ℝ) / T

/-- Sum the two-root bound over the distinct diagonal pairs.
The block family can be any subset of the box. -/
theorem block_count (B : Finset Block) (hp : Nat.Prime p)
    (hs : ∀ C ∈ B, l ≤ C.2 ∧ C.2 ≤ l + U) :
    (B.filter (fun C => p ∣ detAbs C)).card ≤
      (B.image Prod.fst).card * (2 * (U / p + 1)) := by
  let T := B.filter (fun C => p ∣ detAbs C)
  have hsub : Set.MapsTo Prod.fst (T : Set Block) (B.image Prod.fst : Set (ℤ × ℤ)) :=
    fun C h => mem_image_of_mem _ (mem_filter.mp h).1
  change T.card ≤ _
  rw [card_eq_sum_card_fiberwise hsub]
  refine le_trans (sum_le_sum (g := fun _ => 2 * (U/p+1)) ?_) (by simp)
  intro d _
  let V := T.filter (fun C => C.1 = d)
  have inj : Set.InjOn Prod.snd (V : Set Block) := by
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  change V.card ≤ _
  rw [← card_image_of_injOn inj]
  refine two_root_count (a := d.1) (b := d.2) (l := l) _ hp ?_ ?_
  · intro x hx
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hx
    exact hs C (mem_filter.mp (mem_filter.mp hC).1).1
  · intro x hx
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hx
    obtain ⟨hc,rfl⟩ := mem_filter.mp hC
    exact Int.natCast_dvd.mpr (mem_filter.mp hc).2

/-- The normalized mass used in the prime-tail estimate, before
replacing the number of diagonal pairs by its box upper bound. -/
theorem block_mass_bound (B : Finset Block) (s : Finset ℕ) {T : ℝ}
    (hT : 0 < T) (hp : Nat.Prime p) (hs : ∀ C ∈ B, l ≤ C.2 ∧ C.2 ≤ l + U) :
    divisibleMass s (blockMass B T) p ≤
      (2 * (B.image Prod.fst).card * (U : ℝ) / T) * (1 / p) +
      2 * (B.image Prod.fst).card / T := by
  have hcard : (∑ D ∈ s with p ∣ D, (B.filter (fun C => detAbs C = D)).card) ≤
      (B.image Prod.fst).card * (2 * (U / p + 1)) := by
    rw [sum_card_fiberwise_eq_card_filter B _ detAbs]
    refine (card_le_card ?_).trans (block_count B hp hs)
    intro C h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp (mem_filter.mp h).2).2⟩
  have hd : ((U / p : ℕ) : ℝ) ≤ (U : ℝ) / p := by
    apply (le_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mpr
    exact_mod_cast Nat.div_mul_le_self U p
  unfold divisibleMass blockMass
  rw [← sum_div, ← Nat.cast_sum]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hT.le).trans ?_
  push_cast
  have hn : (0 : ℝ) ≤ (B.image Prod.fst).card := by positivity
  calc
    _ ≤ (B.image Prod.fst).card * (2 * ((U : ℝ)/p+1)) / T := by gcongr
    _ = _ := by ring

/-- Two integer intervals of spans H₁ and H₂ control the diagonal pairs. -/
theorem diagonal_count {B : Finset Block} {x y : ℤ} {H₁ H₂ : ℕ}
    (ha : ∀ C ∈ B, x ≤ C.1.1 ∧ C.1.1 ≤ x+H₁)
    (hb : ∀ C ∈ B, y ≤ C.1.2 ∧ C.1.2 ≤ y+H₂) :
    (B.image Prod.fst).card ≤ (H₁+1)*(H₂+1) := by
  have h : B.image Prod.fst ⊆ Icc x (x+H₁) ×ˢ Icc y (y+H₂) := by
    intro d hd
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hd
    exact mem_product.mpr ⟨mem_Icc.mpr (ha C hc),mem_Icc.mpr (hb C hc)⟩
  simpa [card_product,Int.card_Icc,
    show x + (H₁ : ℤ) + 1 - x = ↑(H₁ + 1) by omega,
    show y + (H₂ : ℤ) + 1 - y = ↑(H₂ + 1) by omega] using card_le_card h

/-- The number of distinct prime factors is logarithmic, with an
absolute constant, including nonsquarefree determinants. -/
theorem card_log {D Q : ℕ} (hd : D ≠ 0) (h : D ≤ Q) :
    (D.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log Q := by
  have he : 2^D.primeFactors.card ≤ Q := by
    calc
      _ = ∏ _ ∈ D.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ D.primeFactors, p :=
        prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ Q := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd D)).trans h
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast he)

end
end GrossCrossings.Directional.CriticalDensity
