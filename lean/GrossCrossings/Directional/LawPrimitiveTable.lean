import GrossCrossings.Directional.LawProjectionTable

/-!
# The short-axis primitive projection table

A nonzero x and |y| at least 3 would force 8 b + 46 k < d, impossible
for d below 300. If x vanishes, primitivity forces |y| = 1. Thus the
primitive row test needs only the 16 coprime pairs in the smaller box.
Both signs are retained. The output pairs record the layer and the
residue of the shift, without any lift correction.
-/

namespace GrossCrossings.Directional.LongAxis

theorem primitive_proj_bounds {r d x y : ℤ} {A : ShortLabel} (hd : 3 ≤ d)
    (hd' : d < 300) (ha : A ∈ labels r d) (hm : 0 < proj A x y)
    (hm' : 8*proj A x y < d) (hg : Nat.gcd x.natAbs y.natAbs = 1) :
    |x| ≤ 2 ∧ |y| ≤ 2 := by
  refine ⟨(proj_bounds hd hd' ha hm hm').1, ?_⟩
  by_cases hx : x = 0
  · subst x
    simp at hg
    apply abs_le.mpr
    omega
  obtain ⟨k,W,b,v,u⟩ := A
  obtain ⟨he,hk,hb,hw,hw',_⟩ := (show fits r d (k,W,b,v,u) from ha.2)
  change 8*(b*x^2-W*x*y+k*y^2) < d at hm'
  have hx' : 1 ≤ x^2 := by
    rcases lt_or_gt_of_ne hx with h | h
    · nlinarith only [show x ≤ -1 by omega]
    · nlinarith only [show 1 ≤ x by omega]
  by_contra! hy
  have hy' : 9 ≤ y^2 := by
    rcases lt_abs.mp hy with h | h
    · nlinarith only [show 3 ≤ y by omega]
    · nlinarith only [show y ≤ -3 by omega]
  have h : 8*b+46*k < d := by
    linarith only [hm', mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left hy' hk.le,
      mul_nonneg (sub_nonneg.mpr hw') (add_nonneg (sq_nonneg (2*x)) (sq_nonneg y)),
      mul_nonneg hw (sq_nonneg (2*x-y))]
  rcases show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega with
    h₁|h₁|h₁|h₁|h₁ <;> subst k <;> linarith only [h, he, sq_nonneg W, hd', hb]

private def coords : Finset ℤ := {-2,-1,0,1,2}

private theorem mem_coords {x : ℤ} : x ∈ coords ↔ -2 ≤ x ∧ x ≤ 2 := by
  simp only [coords, Finset.mem_insert, Finset.mem_singleton]
  omega

def primitiveDirections : Finset (ℤ × ℤ) :=
  (coords ×ˢ coords).filter
    fun p => Nat.gcd p.1.natAbs p.2.natAbs = 1

theorem primitiveDirections_card : primitiveDirections.card = 16 := by decide +kernel

def projectionTable (A : ShortLabel) (d : ℤ) : Finset (ℤ × ℤ) :=
  (primitiveDirections.filter fun p =>
    0 < proj A p.1 p.2 ∧ 8 * proj A p.1 p.2 < d).image fun p =>
      (proj A p.1 p.2, rowShift A p.1 p.2 % d)

theorem mem_projectionTable {r d m T : ℤ} {A : ShortLabel} (hd : 3 ≤ d)
    (hd' : d < 300) (ha : A ∈ labels r d) :
    (m, T % d) ∈ projectionTable A d ↔
      0 < m ∧ 8*m < d ∧ primitiveRow A d m T := by
  simp only [projectionTable, Finset.mem_image, Finset.mem_filter,
    primitiveDirections, Finset.mem_product, mem_coords, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨_,hg⟩,hm,hmd⟩,hF,hT⟩
    subst m
    exact ⟨hm,hmd,x,y,rfl,hT.symm,hg⟩
  · rintro ⟨hm,hmd,x,y,rfl,hT,hg⟩
    obtain ⟨hx,hy⟩ := primitive_proj_bounds hd hd' ha hm hmd hg
    exact ⟨(x,y),⟨⟨⟨abs_le.mp hx,abs_le.mp hy⟩,hg⟩,hm,hmd⟩,rfl,
      (show T % d = rowShift A x y % d from hT).symm⟩

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.primitive_proj_bounds
#print axioms GrossCrossings.Directional.LongAxis.primitiveDirections_card
#print axioms GrossCrossings.Directional.LongAxis.mem_projectionTable
