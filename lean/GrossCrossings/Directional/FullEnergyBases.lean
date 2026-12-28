import GrossCrossings.Directional.FullEnergySelect

/-!
# Short bases at a fixed absolute determinant

The longer column, the sign of the determinant and one integer in
{-1,0,1} determine the other column. This avoids a decomposition by
the length of the longer column.
-/

namespace GrossCrossings.Directional.FullEnergy
open Finset EnergySelect EnergyPlane

private def coord (v w : Pt) : ℤ := if |v.2| ≤ |v.1| then w.1 else w.2

private theorem height_eq (v : Pt) : |coord v v| = height v := by
  by_cases h : |v.2| ≤ |v.1|
  · simp [coord,height,h]
  · simp [coord,height,h,max_eq_right (le_of_not_ge h)]

private theorem coord_le (v w : Pt) : |coord v w| ≤ height w := by
  unfold coord height
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem pos_height {v w : Pt} (hne : area v w ≠ 0) : 0 < height v := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  apply hne
  simp [area,abs_nonpos_iff.mp h₁,abs_nonpos_iff.mp h₂]

private theorem small_quotient {v w : Pt} (hne : area v w ≠ 0)
    (h : height w ≤ height v) : coord v w / height v ∈ segment 1 := by
  have hv := pos_height hne
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((coord_le v w).trans h)
  apply mem_Icc.mpr
  refine ⟨?_,?_⟩
  · exact (Int.le_ediv_iff_mul_le hv).mpr (by simpa using h₁)
  · simpa [Int.ediv_self hv.ne'] using Int.ediv_le_ediv hv h₂

private theorem coord_inj {v w t : Pt}
    (h₁ : area v w ≠ 0) (he : area v t = area v w)
    (hd : area v w ∣ area w t)
    (hc : coord v w / height v = coord v t / height v) :
    w = t := by
  obtain ⟨k,hk⟩ := hd
  have h (z : Pt → ℤ)
      (hid : z v * area w t = z w * area v t - z t * area v w) :
      z w - z t = z v * k := by
    apply mul_right_cancel₀ h₁
    rw [he,hk] at hid
    linarith only [hid]
  have hx := h Prod.fst (by unfold area; ring)
  have hy := h Prod.snd (by unfold area; ring)
  have hz : coord v w - coord v t = coord v v * k := by
    unfold coord
    split
    · exact hx
    · exact hy
  have hv := pos_height h₁
  have hlt : |coord v w - coord v t| < height v := by
    have hq := Int.emod_add_mul_ediv (coord v w) (height v)
    rw [hc] at hq
    have hr := Int.emod_add_mul_ediv (coord v t) (height v)
    have x₁ := Int.emod_nonneg (coord v w) hv.ne'
    have x₂ := Int.emod_lt_of_pos (coord v w) hv
    have y₁ := Int.emod_nonneg (coord v t) hv.ne'
    have y₂ := Int.emod_lt_of_pos (coord v t) hv
    rw [abs_lt]
    omega
  rw [hz,abs_mul,height_eq] at hlt
  have hk₀ : k = 0 := by
    by_contra hn
    exact hlt.not_ge (le_mul_of_one_le_right hv.le (show 1 ≤ |k| by rcases lt_or_gt_of_ne hn with hkn|hkn <;> simp [abs_of_neg,abs_of_pos, *] <;> omega))
  rw [hk₀,mul_zero] at hx hy
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)

def aligned (q : Pair) (h : ℕ) : Prop := (area q.1 q.2).natAbs = h

private theorem base_ordered {U : Finset Pt} {h : ℕ} (hp : 0 < h)
    (hd : ∀ x ∈ U, ∀ y ∈ U, (h:ℤ) ∣ area x y)
    (S : Finset Pair) (hs : ∀ p ∈ S, p.1 ∈ U ∧ p.2 ∈ U ∧ aligned p h ∧
      height p.2 ≤ height p.1) : S.card ≤ U.card * 6 := by
  let f (p : Pair) := ((p.1,area p.1 p.2), coord p.1 p.2 / height p.1)
  have hn (p : Pair) (h₀ : aligned p h) : area p.1 p.2 ≠ 0 := by
    unfold aligned at h₀
    omega
  have hc : S.card ≤ ((U ×ˢ signs h) ×ˢ segment 1).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hq
      obtain ⟨hx,_,ha,hh⟩ := hs _ hq
      refine mem_product.mpr ⟨mem_product.mpr ⟨hx,?_⟩,small_quotient (hn p ha) hh⟩
      change area p.1 p.2 ∈ signs _
      unfold aligned at ha
      rw [signs,mem_insert,mem_singleton]
      omega
    · rintro ⟨v,w⟩ hq ⟨v',t⟩ ht he
      simp only [f,Prod.mk.injEq] at he
      obtain ⟨⟨rfl,he⟩,hc⟩ := he
      obtain ⟨_,hw,ha,_⟩ := hs _ hq
      have hdv : area v w ∣ area w t := by
        apply Int.natAbs_dvd_natAbs.mp
        rw [show (area v w).natAbs = h from ha]
        simpa using Int.natAbs_dvd_natAbs.mpr (hd w hw t (hs _ ht).2.1)
      exact Prod.ext rfl (coord_inj (hn (v,w) ha) he.symm hdv hc)
  rw [card_product, card_product, card_segment] at hc
  exact hc.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_signs _))).trans_eq
    (by ring))

/-- A sup-norm square of radius V and a common lattice of index h. -/
theorem bases {V h : ℕ} (hp : 0 < h) (U : Finset Pt)
    (hv : ∀ x ∈ U, height x ≤ (V:ℤ))
    (hd : ∀ x ∈ U, ∀ y ∈ U, (h:ℤ) ∣ area x y)
    (S : Finset Pair) (hs : ∀ p ∈ S, p.1 ∈ U ∧ p.2 ∈ U ∧ aligned p h) :
    S.card*h ≤ 216*V^2 := by
  by_cases hS : S.Nonempty
  · obtain ⟨p,hp'⟩ := hS
    obtain ⟨h₁,h₂,h₃⟩ := hs p hp'
    have he : det p.1 p.2 ≠ 0 := by
      unfold aligned area at h₃
      unfold det
      omega
    have hc : U.card*h ≤ 18*V^2 := by
      exact_mod_cast EnergyPlane.rank_two (show 0 < (h:ℤ) by omega) hv hd
        ⟨_, h₁, _, h₂, he⟩
    have ha : S.card ≤ U.card*6 + U.card*6 := by
      refine split_count _ (fun p => height p.2 ≤ height p.1) ?_ ?_
      · intro L hL
        exact base_ordered hp hd L (fun q hq => by
          obtain ⟨hq,ht⟩ := hL _ hq
          obtain ⟨ha,hb,hc⟩ := hs _ hq
          exact ⟨ha,hb,hc,ht⟩)
      · intro L hL
        rw [← card_image_of_injOn Prod.swap_injective.injOn]
        refine base_ordered hp hd _ ?_
        intro t ht
        obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
        obtain ⟨hq,hl⟩ := hL _ hq
        obtain ⟨ha,hb,he⟩ := hs _ hq
        refine ⟨hb,ha,?_,le_of_not_ge hl⟩
        change (area q.2 q.1).natAbs = h
        rw [show area q.2 q.1 = -area q.1 q.2 by unfold area; ring, Int.natAbs_neg]
        exact he
    linarith only [Nat.mul_le_mul_right h ha,hc]
  · simp [not_nonempty_iff_eq_empty.mp hS]

end GrossCrossings.Directional.FullEnergy
