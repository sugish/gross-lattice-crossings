import GrossCrossings.Directional.FullEnergyBases
import GrossCrossings.Directional.FullEnergyIndex
import GrossCrossings.Directional.FullEnergyRotate
import GrossCrossings.Directional.EnergyHNF

/-!
# Short bases with a prescribed lattice vector

Rotate only the *lattice index*, leaving both short vectors in their
original square. The size of the unimodular change of basis does not enter.
-/

namespace GrossCrossings.Directional.FullEnergy
open Finset EnergySelect EnergyPlane

private theorem divides {h : ℕ} {p : Pair} (ha : aligned p h) {x y : Pt}
    (hx : x ∈ columnLattice p.1 p.2) (hy : y ∈ columnLattice p.1 p.2) :
    (h:ℤ) ∣ area x y := by
  obtain ⟨r,s,rfl⟩ := mem_columnLattice.mp hx
  obtain ⟨t,u,rfl⟩ := mem_columnLattice.mp hy
  have ht : (h:ℤ) ∣ area p.1 p.2 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [show (area p.1 p.2).natAbs = h from ha,Int.natAbs_natCast]
  refine ht.trans ⟨r*u-s*t,?_⟩
  simp only [area]
  ring

/-- Count ordered pairs of short columns with fixed absolute determinant
whose lattice contains the vector z. -/
theorem short_lattices {h V : ℕ} (hp : 0 < h) (z : Pt)
    (hz : z.1 ≠ 0 ∨ z.2 ≠ 0) (S : Finset Pair)
    (hs : ∀ p ∈ S, height p.1 ≤ (V:ℤ) ∧ height p.2 ≤ (V:ℤ) ∧
      aligned p h ∧ z ∈ columnLattice p.1 p.2) :
    S.card*h ≤ h.gcd (Int.gcd z.1 z.2)*h.divisors.card * (216*V^2) := by
  classical
  obtain ⟨e,he,_,hi⟩ := rotate z.1 z.2 hz
  let f (p : Pair) := (columnLattice p.1 p.2).map e.toAddMonoidHom
  let T := EnergyHNF.candidates h (Int.gcd z.1 z.2)
  have hm : ∀ p ∈ S, f p ∈ T := by
    intro p hq
    obtain ⟨_,_,ha,hz'⟩ := hs p hq
    refine (EnergyHNF.mem_candidates hp).mpr ⟨?_,?_⟩
    · have hn : area p.1 p.2 ≠ 0 := by unfold aligned at ha; omega
      unfold f
      rw [hi,column_index _ _ hn]
      exact ha
    · exact ⟨z,hz',he⟩
  have hc : S.card ≤ T.card * (216*V^2/h) := by
    refine count_by S T f hm ?_
    intro t _ L hL
    by_cases hne : L.Nonempty
    · obtain ⟨p,hp'⟩ := hne
      have ha := (hs _ (hL _ hp').1).2.2.1
      let U := L.image Prod.fst ∪ L.image Prod.snd
      have hU (x : Pt) (hx : x ∈ U) :
          height x ≤ (V:ℤ) ∧ x ∈ columnLattice p.1 p.2 := by
        have ht : height x ≤ (V:ℤ) ∧ e x ∈ t := by
          rcases mem_union.mp hx with hx|hx
          · obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
            obtain ⟨hq,hf⟩ := hL _ hq
            rw [← hf]
            exact ⟨(hs _ hq).1,_,mem_columnLattice.mpr ⟨1,0,by simp⟩,rfl⟩
          · obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
            obtain ⟨hq,hf⟩ := hL _ hq
            rw [← hf]
            exact ⟨(hs _ hq).2.1,_,mem_columnLattice.mpr ⟨0,1,by simp⟩,rfl⟩
        rw [← (hL _ hp').2] at ht
        obtain ⟨hx,y,hy,hxy⟩ := ht
        exact ⟨hx,e.injective (show e y = e x from hxy) ▸ hy⟩
      apply (Nat.le_div_iff_mul_le hp).mpr
      refine bases hp U (fun x hx => (hU x hx).1)
        (fun x hx y hy => divides ha (hU _ hx).2 (hU _ hy).2) _ ?_
      intro q hq
      exact ⟨mem_union_left _ (mem_image_of_mem Prod.fst hq),
        mem_union_right _ (mem_image_of_mem Prod.snd hq),(hs _ (hL _ hq).1).2.2.1⟩
    · simp [not_nonempty_iff_eq_empty.mp hne]
  refine (Nat.mul_le_mul_right h hc).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul (EnergyHNF.card_candidates _ _ hp) (Nat.div_mul_le_self _ _)

end GrossCrossings.Directional.FullEnergy
