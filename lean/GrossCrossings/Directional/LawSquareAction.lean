import GrossCrossings.Directional.LawLayerDef

/-!
# Transporting the primitive rows by a unit

A change of the gluing coordinates can multiply the row shifts by
a unit up to sign. The sign is immaterial because both orientations
are included. Multiplication by the unit preserves directed differences
at each layer, including layers with empty rows.
-/

namespace GrossCrossings.Directional.LongAxis

variable {A B A' B' : ShortLabel} {d a m t t' : ℤ}

theorem primitiveRow.modEq (h : primitiveRow A d m t) (ht : t ≡ t' [ZMOD d]) :
    primitiveRow A d m t' := by
  obtain ⟨x,y,hp,hT,hg⟩ := h
  exact ⟨x,y,hp,ht.symm.trans hT,hg⟩

theorem primitiveRow.neg (h : primitiveRow A d m t) : primitiveRow A d m (-t) := by
  obtain ⟨x,y,hp,hT,hg⟩ := h
  obtain ⟨k,W,b,v,u⟩ := A
  refine ⟨-x,-y,?_,?_,by simpa using hg⟩
  · simp only [proj] at hp ⊢
    linarith only [hp]
  · have he : rowShift (k,W,b,v,u) (-x) (-y) = -rowShift (k,W,b,v,u) x y := by
      simp only [rowShift]
      ring
    rw [he]
    exact hT.neg

def RowScale (A A' : ShortLabel) (a d : ℤ) : Prop :=
  ∀ m t, primitiveRow A d m t ↔ primitiveRow A' d m (a*t)

private theorem cancel_scale (ha : IsCoprime a d) (h : a*t ≡ a*t' [ZMOD d]) :
    t ≡ t' [ZMOD d] := by
  obtain ⟨u,v,huv⟩ := ha
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  exact Int.modEq_iff_dvd.mpr ⟨u*z+v*(t'-t),by
    linarith only [congrArg (fun l => l*(t'-t)) huv, congrArg (fun l => u*l) hz]⟩

private theorem scale_of_shift (ha : IsCoprime a d)
    (hp : ∀ x y, proj A' x y = proj A x y)
    (hs : ∀ x y, rowShift A' x y ≡ a*rowShift A x y [ZMOD d]) :
    RowScale A A' a d := by
  intro m t
  constructor
  · rintro ⟨x,y,he,ht,hg⟩
    exact ⟨x,y,(hp x y).trans he, (ht.mul_left a).trans (hs x y).symm,hg⟩
  · rintro ⟨x,y,he,ht,hg⟩
    exact ⟨x,y,(hp x y).symm.trans he,cancel_scale ha (ht.trans (hs x y)),hg⟩

theorem scale_of_signed_shift (ha : IsCoprime a d)
    (hp : ∀ x y, proj A' x y = proj A x y)
    (hs : (∀ x y, rowShift A' x y ≡ a*rowShift A x y [ZMOD d]) ∨
      (∀ x y, rowShift A' x y ≡ -(a*rowShift A x y) [ZMOD d])) :
    RowScale A A' a d := by
  rcases hs with h|h
  · exact scale_of_shift ha hp h
  have hn : RowScale A A' (-a) d :=
    scale_of_shift ha.neg_left hp (fun x y => by rw [neg_mul]; exact h x y)
  intro m t
  rw [hn m t, neg_mul]
  exact ⟨fun h' => by simpa only [neg_neg] using h'.neg, primitiveRow.neg⟩

theorem scale_difference (ha : IsCoprime a d) (hA : RowScale A A' a d)
    (hB : RowScale B B' a d) :
    (∃ t, primitiveRow A d m t ∧ ¬ primitiveRow B d m t) ↔
    (∃ t, primitiveRow A' d m t ∧ ¬ primitiveRow B' d m t) := by
  constructor
  · rintro ⟨t,ht,hn⟩
    exact ⟨a*t,(hA m t).mp ht,fun h => hn ((hB m t).mpr h)⟩
  · rintro ⟨t,ht,hn⟩
    obtain ⟨u,v,huv⟩ := ha
    have hi : t ≡ a*(u*t) [ZMOD d] := Int.modEq_iff_dvd.mpr
      ⟨-v*t,by linarith only [congrArg (fun l => l*t) huv]⟩
    exact ⟨u*t,(hA m _).mpr (ht.modEq hi),fun h => hn (((hB m _).mp h).modEq hi.symm)⟩

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.scale_of_signed_shift
#print axioms GrossCrossings.Directional.LongAxis.scale_difference
