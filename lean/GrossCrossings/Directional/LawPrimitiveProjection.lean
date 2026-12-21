import GrossCrossings.Directional.LawShortShell

/-!
# Primitive binary rows determine the first differing layer

A primitive triple can have nonprimitive binary projection. Dividing
the projection by its content and matching that primitive row transfers
the original triple, including its actual height. In the other direction
a missing primitive row has a short witness, even if the other model
has a nonprimitive projection at the same residue.
-/

namespace GrossCrossings.Directional.LongAxis

variable {A B : ShortLabel} {d m T t x y z : ℤ}

theorem proj_scale (A : ShortLabel) (a x y : ℤ) :
    proj A (a*x) (a*y) = a^2 * proj A x y := by
  obtain ⟨k,W,b,v,u⟩ := A
  simp only [proj]
  ring

theorem rowShift_scale (A : ShortLabel) (a x y : ℤ) :
    rowShift A (a*x) (a*y) = a * rowShift A x y := by
  obtain ⟨k,W,b,v,u⟩ := A
  simp only [rowShift]
  ring

private theorem split_projection (hx : 0 < proj A x y) :
    ∃ (g : ℕ) (a b : ℤ), 0 < g ∧ x = (g:ℤ)*a ∧ y = (g:ℤ)*b ∧
      Nat.gcd a.natAbs b.natAbs = 1 := by
  let g := Int.gcd x y
  have hg : 0 < g := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    obtain ⟨k,W,b,v,u⟩ := A
    simp [proj] at hx
  obtain ⟨a,ha⟩ : (g:ℤ) ∣ x := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ : (g:ℤ) ∣ y := Int.gcd_dvd_right x y
  refine ⟨g,a,b,hg,ha,hb,?_⟩
  have he : g = g * Nat.gcd a.natAbs b.natAbs := by
    calc
      g = Nat.gcd x.natAbs y.natAbs := rfl
      _ = _ := by rw [ha,hb,Int.natAbs_mul,Int.natAbs_mul,
        Int.natAbs_natCast,Nat.gcd_mul_left]
  exact Nat.mul_left_cancel hg (he.symm.trans (Nat.mul_one g).symm)

private theorem primitive_scale (g : ℕ) (h : Nat.gcd x.natAbs y.natAbs = 1) :
    sixPrimitive ((g:ℤ)*x,(g:ℤ)*y,z) ↔ Nat.gcd g z.natAbs = 1 := by
  simp only [sixPrimitive, ← Nat.gcd_assoc, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.gcd_mul_left, h, mul_one]

private theorem change_height {g : ℕ} (h : Nat.gcd g z.natAbs = 1) (w : ℤ) :
    Nat.gcd g (z+(g:ℤ)*w).natAbs = 1 := by
  let a := Nat.gcd g (z+(g:ℤ)*w).natAbs
  have ha : a ∣ g := Nat.gcd_dvd_left _ _
  have hb : (a:ℤ) ∣ z+(g:ℤ)*w := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hc : (a:ℤ) ∣ (g:ℤ)*w := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr ha) _
  have hdiv : (a:ℤ) ∣ z := by simpa only [add_sub_cancel_right] using dvd_sub hb hc
  exact Nat.dvd_one.mp ((Nat.dvd_gcd ha (Int.natCast_dvd.mp hdiv)).trans h.dvd)

/-- Matching all primitive projection rows through m transfers every
primitive lift at m, with its exact T and no size restriction on T. -/
theorem lifted_transfer (hm : 0 < m) (hA : lifted A d m T)
    (hdom : ∀ j t : ℤ, 0 < j → j ≤ m → primitiveRow A d j t → primitiveRow B d j t) :
    lifted B d m T := by
  obtain ⟨x,y,z,he,hT,hprim⟩ := hA
  obtain ⟨g,a,b,hg,rfl,rfl,hab⟩ := split_projection (A:=A) (x:=x) (y:=y) (he.symm ▸ hm)
  rw [proj_scale] at he
  rw [rowShift_scale] at hT
  have hj : 0 < proj A a b := pos_of_mul_pos_right (he.symm ▸ hm) (sq_nonneg _)
  have hjm : proj A a b ≤ m := by
    rw [←he]
    exact le_mul_of_one_le_left hj.le (by nlinarith only [show 1 ≤ (g:ℤ) by omega])
  obtain ⟨s,t,hb,ht,hst⟩ := hdom (proj A a b) (rowShift A a b) hj hjm
    ⟨a,b,rfl,Int.ModEq.refl _,hab⟩
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp ht.symm
  refine ⟨(g:ℤ)*s,(g:ℤ)*t,z+(g:ℤ)*w,?_,?_,?_⟩
  · rw [proj_scale,hb,he]
  · rw [hT, rowShift_scale]
    linarith only [congrArg (fun u : ℤ => g*u) hw]
  · exact (primitive_scale g hst).mpr (change_height ((primitive_scale g hab).mp hprim) w)

theorem lifted_difference (hm : 0 < m) (hA : lifted A d m T) (hB : ¬lifted B d m T) :
    ∃ j t : ℤ, 0 < j ∧ j ≤ m ∧ primitiveRow A d j t ∧ ¬primitiveRow B d j t := by
  by_contra! hn
  exact hB (lifted_transfer hm hA hn)

theorem primitiveRow.at_height (h : primitiveRow A d m t) (he : T ≡ t [ZMOD d]) :
    lifted A d m T := by
  obtain ⟨x,y,hx,ht,hg⟩ := h
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (he.trans ht).symm
  refine ⟨x,y,z,hx,by linarith only [hz],?_⟩
  simp only [sixPrimitive, ← Nat.gcd_assoc, hg, Nat.gcd_one_left]

theorem lifted.raw (h : lifted A d m T) :
    ∃ x y : ℤ, proj A x y = m ∧ T ≡ rowShift A x y [ZMOD d] := by
  obtain ⟨x,y,z,hx,ht,_⟩ := h
  exact ⟨x,y,hx,Int.modEq_iff_dvd.mpr ⟨-z,by rw [ht]; ring⟩⟩

variable {p : ℕ}

/-- The chosen height lies in the comparison range even on the last layer. -/
theorem small_height (hlarge : 10000000 ≤ p) (hd : d < 300) (hm : 8*m < d)
    (hT : 0 ≤ T) (hT' : T < 6*d) :
    2*(4*(p:ℤ)*m+T^2) < d*(p:ℤ) := by
  have ht : 2*T^2 < (p:ℤ) := by
    nlinarith only [hT,show T ≤ 1800 by omega,show (10000000:ℤ) ≤ p by omega]
  linarith only [ht, mul_le_mul_of_nonneg_right (show 8*m+1 ≤ d by omega)
    (Int.natCast_nonneg p)]

/-- In this range a nonprimitive triple precludes a primitive triple of
the same layer and height. The uniqueness lemma applies to *all* vectors. -/
private theorem no_other_lift (hp : p.Prime) (hlarge : 10000000 ≤ p)
    (hd : 3 ≤ d) (hd' : d < 300) (hb : B ∈ labels ((p:ℤ)%d) d) (hm : 8*m < d)
    (hT : 0 ≤ T) (hT' : T < 6*d) (hxy : proj B x y = m)
    (hz : T = d*z + rowShift B x y) (hn : ¬sixPrimitive (x,y,z)) :
    ¬ lifted B d m T := by
  rintro ⟨i,j,k,hu,hv,hp'⟩
  have hs : ShortModel p d (complete p d B) := (models_iff_labels hd hd').mpr ⟨B,hb,rfl⟩
  have hnorm (a b c : ℤ) (hm' : proj B a b = m) (he : T = d*c + rowShift B a b) :
      d * WitnessBridge.norm (complete p d B) (a,b,c) = 4*(p:ℤ)*m+T^2 := by
    rw [label_completion hb,hm',←he]
  have h₁ := hnorm x y z hxy hz
  have h₂ := hnorm i j k hu hv
  have he := mul_left_cancel₀ (show d ≠ 0 by omega) (h₂.trans h₁.symm)
  have hlt : WitnessBridge.norm (complete p d B) (x,y,z) < (p:ℤ) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ d by omega)
    linarith only [small_height hlarge hd' hm hT hT', h₁,
      mul_nonneg (show 0 ≤ d by omega) (Int.natCast_nonneg p)]
  have hR := WitnessBridge.right_of_admissible hp.pos (hs.admissible (by omega))
  apply hn
  rcases WitnessBridge.short_unique (Nat.prime_iff_prime_int.mp hp) (by omega)
      hR he hlt with h|h
  · rwa [h] at hp'
  · rw [h] at hp'
    simpa [sixPrimitive] using hp'

private theorem emod_rep (s q : ℤ) : s % q ≡ s [ZMOD q] := Int.emod_emod _ _

/-- A difference of primitive rows yields an actual primitive difference
at this same layer, with a uniformly short height. In the nonprimitive
case we deliberately make the last coordinate divisible by the content
of the second projection. -/
theorem primitive_difference (hp : p.Prime) (hlarge : 10000000 ≤ p)
    (hd : 3 ≤ d) (hd' : d < 300) (hb : B ∈ labels ((p:ℤ)%d) d)
    (hm : 0 < m) (hm' : 8*m < d) (hA : primitiveRow A d m t) (hB : ¬primitiveRow B d m t) :
    ∃ T : ℤ, 0 ≤ T ∧ T < 6*d ∧ lifted A d m T ∧ ¬lifted B d m T := by
  by_cases h : ∃ x y : ℤ, proj B x y = m ∧ t ≡ rowShift B x y [ZMOD d]
  swap
  · have h₁ := emod_rep t d
    refine ⟨t%d,Int.emod_nonneg _ (by omega),?_,hA.at_height h₁,?_⟩
    · have := Int.emod_lt_of_pos t (show 0 < d by omega)
      omega
    · intro hl
      obtain ⟨x,y,he,hs⟩ := hl.raw
      exact h ⟨x,y,he,h₁.symm.trans hs⟩
  obtain ⟨x,y,he,hs⟩ := h
  obtain ⟨g,a,b,hg,rfl,rfl,hab⟩ := split_projection (A:=B) (x:=x) (y:=y) (he.symm ▸ hm)
  have hg₂ : 2 ≤ g := by
    by_contra! h
    have hg₁ : g = 1 := by omega
    apply hB
    refine ⟨_,_,he,hs,?_⟩
    simpa only [hg₁,Nat.cast_one,one_mul] using hab
  have hg₆ : (g:ℤ) ≤ 6 := by
    have he' := (proj_scale B (g:ℤ) a b).symm.trans he
    have ha : 0 < proj B a b := pos_of_mul_pos_right (he'.symm ▸ hm) (sq_nonneg _)
    have hsq : (g:ℤ)^2 ≤ m := by
      rw [←he']
      exact le_mul_of_one_le_right (sq_nonneg _) (by omega)
    by_contra! h
    nlinarith only [hsq,show m ≤ 37 by omega,show 7 ≤ (g:ℤ) by omega]
  let s := rowShift B ((g:ℤ)*a) ((g:ℤ)*b)
  let U := s % (d*(g:ℤ))
  have hdg : 0 < d*(g:ℤ) := mul_pos (by omega) (by omega)
  have hU : 0 ≤ U := Int.emod_nonneg _ hdg.ne'
  have hU' : U < 6*d := by
    have hh : U < d*(g:ℤ) := Int.emod_lt_of_pos _ hdg
    linarith only [hh, mul_le_mul_of_nonneg_left hg₆ (show 0 ≤ d by omega)]
  have hu : U ≡ s [ZMOD d*(g:ℤ)] := emod_rep _ _
  refine ⟨U,hU,hU',hA.at_height ((hu.of_dvd (dvd_mul_right _ _)).trans hs.symm),?_⟩
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp hu.symm
  apply no_other_lift (z:=(g:ℤ)*w) hp hlarge hd hd' hb hm' hU hU' he
  · change U = d*((g:ℤ)*w)+s
    linarith only [hw]
  · intro hprim
    have hv := (primitive_scale g hab).mp hprim
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hv
    have hh : g ∣ 1 := (Nat.dvd_gcd (dvd_refl g) (dvd_mul_right _ w.natAbs)).trans hv.dvd
    exact (by omega : g ≠ 1) (Nat.dvd_one.mp hh)

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.lifted_difference
#print axioms GrossCrossings.Directional.LongAxis.primitive_difference
