import GrossCrossings.Directional.EnergyHNF

/-!
# Exact divisor sum and the restrictions on the Smith content

The candidates for a single axial vector are distinct. Requiring further
columns can only decrease this cardinality.
-/

namespace GrossCrossings.Directional.EnergyHNF
open Finset

theorem horizontal_unique {d q b d' q' b' : ℕ}
    (hq : 0 < q) (hq' : 0 < q')
    (h : triangle d q b = triangle d' q' b') : d = d' := by
  have ht (c : ℕ) : d ∣ c ↔ d' ∣ c := by
    rw [← axial_iff (b := b) hq,h,axial_iff hq']
  exact Nat.dvd_antisymm ((ht d').mpr (dvd_refl _)) ((ht d).mp (dvd_refl _))

theorem residue_unique {d q b b' : ℕ}
    (hq : 0 < q) (hb : b < d) (hb' : b' < d)
    (h : triangle d q b = triangle d q b') : b = b' := by
  have hv : ((b:ℤ),(q:ℤ)) ∈ triangle d q b' := by
    rw [← h,mem_triangle]
    exact ⟨0,1,by simp⟩
  obtain ⟨s,t,he⟩ := mem_triangle.mp hv
  simp only [Prod.mk.injEq] at he
  have ht : t = 1 := mul_right_cancel₀ (show (q:ℤ) ≠ 0 by omega)
    (he.2.symm.trans (one_mul _).symm)
  rw [ht,one_mul] at he
  have hm : (b':ℤ) ≡ (b:ℤ) [ZMOD (d:ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨s,by linarith only [he.1]⟩
  change (b':ℤ) % d = (b:ℤ) % d at hm
  rw [Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at hm
  omega

/-- Exact count of all index-n lattices containing (c,0), for positive n. -/
theorem card_candidates_exact (n c : ℕ) (hn : 0 < n) :
    (candidates n c).card = ∑ d ∈ (n.gcd c).divisors, d := by
  classical
  have hq {d : ℕ} (hd : d ∈ (n.gcd c).divisors) : 0 < n/d :=
    Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd
      ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left n c))) hn
  unfold candidates
  rw [card_biUnion]
  · apply sum_congr rfl
    intro d hd
    have hi : Set.InjOn (triangle d (n/d)) (range d : Set ℕ) := by
      intro b hb b' hb' h
      exact residue_unique (hq hd) (mem_range.mp hb) (mem_range.mp hb') h
    rw [card_image_of_injOn hi,card_range]
  · intro d hd d' hd' hne
    apply disjoint_left.mpr
    intro L hL hL'
    obtain ⟨b,_,he⟩ := mem_image.mp hL
    obtain ⟨b',_,he'⟩ := mem_image.mp hL'
    exact hne (horizontal_unique (hq hd) (hq hd') (he.trans he'.symm))

/-- Any injective realization in the post-Smith coordinates inherits the
sharper divisor-sum bound. -/
theorem count_by_coordinates {α : Type*} (S : Finset α) (f : α → Lattice)
    (hf : Set.InjOn f (S : Set α)) {n c : ℕ} (hn : 0 < n)
    (hS : ∀ i ∈ S, (f i).index = n ∧ ((c:ℤ),0) ∈ f i) :
    S.card ≤ ∑ d ∈ (n.gcd c).divisors, d := by
  rw [← card_candidates_exact n c hn]
  exact card_le_card_of_injOn f (fun i hi => (mem_candidates hn).mpr (hS i hi)) hf

/-- For the displayed transformed matrix M*, take c to be its content.
The sign of the progression in z is fixed by its lower left entry. -/
theorem smith_restrictions (n c : ℕ) (a b w k z : ℤ)
    (ha : (c:ℤ) ∣ a) (hb : (c:ℤ) ∣ k*(b+z))
    (hz : (c:ℤ) ∣ b-z) (hw : (c:ℤ) ∣ k*w) :
    let g := n.gcd c
    g ∣ n ∧ g ∣ c ∧ z ≡ b [ZMOD (g:ℤ)] ∧
      (g:ℤ) ∣ a ∧ (g:ℤ) ∣ 2*k*b ∧ (g:ℤ) ∣ k*w := by
  have hg := Nat.gcd_dvd_right n c
  have hd := Int.natCast_dvd_natCast.mpr hg
  refine ⟨Nat.gcd_dvd_left n c,hg,Int.modEq_iff_dvd.mpr (hd.trans hz),
    hd.trans ha,hd.trans ?_,hd.trans hw⟩
  rw [show 2*k*b = k*(b+z)+k*(b-z) by ring]
  exact dvd_add hb (dvd_mul_of_dvd_right hz _)

end GrossCrossings.Directional.EnergyHNF
