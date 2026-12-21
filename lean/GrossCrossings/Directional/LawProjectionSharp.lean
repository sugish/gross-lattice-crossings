import GrossCrossings.Directional.LawPrimitiveTable

/-!
# Exactly fourteen signed primitive directions occur

The two directions (2,-1) and (-2,1) cannot lie below the cutoff.
All other candidates are witnessed by just two short labels with
unit residues. This counts directions, prior to possible coincidences
of layers and residues.
-/

namespace GrossCrossings.Directional.LongAxis

def activeDirections : Finset (ℤ × ℤ) :=
  primitiveDirections \ {(2,-1),(-2,1)}

theorem activeDirections_card : activeDirections.card = 14 := by decide +kernel

theorem active_of_label {r d x y : ℤ} {A : ShortLabel} (hd : 3 ≤ d)
    (hd' : d < 300) (ha : A ∈ labels r d) (hm : 0 < proj A x y)
    (hm' : 8*proj A x y < d) (hg : Nat.gcd x.natAbs y.natAbs = 1) :
    (x,y) ∈ activeDirections := by
  obtain ⟨hx,hy⟩ := primitive_proj_bounds hd hd' ha hm hm' hg
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_,hg⟩,?_⟩
  · change (x,y) ∈ ({-2,-1,0,1,2} : Finset ℤ) ×ˢ ({-2,-1,0,1,2} : Finset ℤ)
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    rw [abs_le] at hx hy
    omega
  · obtain ⟨k,W,b,v,u⟩ := A
    obtain ⟨he,hk,hb,hw,_⟩ := (show fits r d (k,W,b,v,u) from ha.2)
    have hxk := (proj_squares (x := x) (y := y) hd he hk hb hm').1
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      norm_num [proj] at hxk hm' <;> omega

private theorem label260 : ((9,8,9,0,-1) : ShortLabel) ∈ labels 251 260 := by
  norm_num [labels,labelBox,Set.mem_Icc,fits]

private theorem label299 : ((5,1,15,0,-1) : ShortLabel) ∈ labels 294 299 := by
  norm_num [labels,labelBox,Set.mem_Icc,fits]

theorem activeDirections_iff (x y : ℤ) :
    (x,y) ∈ activeDirections ↔
      ∃ (r d : ℤ) (A : ShortLabel), 3 ≤ d ∧ d < 300 ∧ IsCoprime r d ∧
        A ∈ labels r d ∧ 0 < proj A x y ∧ 8*proj A x y < d ∧
        Nat.gcd x.natAbs y.natAbs = 1 := by
  constructor
  · intro h
    have ht : ∀ z ∈ activeDirections,
        (0 < proj (9,8,9,0,-1) z.1 z.2 ∧ 8*proj (9,8,9,0,-1) z.1 z.2 < 260) ∨
        (0 < proj (5,1,15,0,-1) z.1 z.2 ∧ 8*proj (5,1,15,0,-1) z.1 z.2 < 299) := by
      decide +kernel
    have hg := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    rcases ht _ h with hp|hp
    · exact ⟨251,260,_,by decide,by decide,⟨-29,28,by decide⟩,label260,hp.1,hp.2,hg⟩
    · exact ⟨294,299,_,by decide,by decide,⟨-60,59,by decide⟩,label299,hp.1,hp.2,hg⟩
  · rintro ⟨_,_,_,hd,hd',_,ha,hm,hm',hg⟩
    exact active_of_label hd hd' ha hm hm' hg

/-- The full lift box really needs |y| = 6. Its binary projection
has content six, although the ternary vector is primitive. -/
theorem projection_y_six :
    ∃ (r d : ℤ) (A : ShortLabel), 3 ≤ d ∧ d < 300 ∧ IsCoprime r d ∧ A ∈ labels r d ∧
      0 < proj A 0 6 ∧ 8*proj A 0 6 < d ∧ sixPrimitive (0,6,1) := by
  refine ⟨298,299,(1,1,75,0,-1),by decide,by decide,⟨-1,1,by decide⟩,?_⟩
  norm_num [labels,labelBox,Set.mem_Icc,fits,proj,sixPrimitive]

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.activeDirections_iff
#print axioms GrossCrossings.Directional.LongAxis.projection_y_six
