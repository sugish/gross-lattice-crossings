import GrossCrossings.Directional.LawLayerDef

/-!
# Transport of a short label under square scaling

Scale the gluing entries, center the two shifts independently and orient
them by one common sign. This works for every multiplier. Invertibility is
only needed later to compare both directions of a row difference.
-/

namespace GrossCrossings.Directional.LongAxis

private theorem scale_glue_dvd {r s d a k W b v u : ℤ}
    (he : d = 4*k*b-W^2) (hrs : s ≡ a^2*r [ZMOD d])
    (h : d ∣ r+k*u^2-W*u*v+b*v^2) (i j : ℤ) :
    let X := a*v-2*k*i-W*j
    let Y := a*u-W*i-2*b*j
    d ∣ s+k*Y^2-W*Y*X+b*X^2 := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hrs.symm
  obtain ⟨c,hc⟩ := h
  refine ⟨z+a^2*c+k*i^2+W*i*j+b*j^2-a*v*i-a*u*j,?_⟩
  rw [show s = d*z+a^2*r by linarith only [hz],
    show r = d*c-k*u^2+W*u*v-b*v^2 by linarith only [hc],he]
  ring

/-- Recenter the scaled gluing entries without changing the binary form.
The same sign relates the shifts of every projected vector. -/
theorem recenter_scale {r s d a : ℤ} {A : ShortLabel} (hd : 3 ≤ d) (hd' : d < 300)
    (hrs : s ≡ a^2*r [ZMOD d]) (hA : A ∈ labels r d) :
    ∃ B ∈ labels s d, (∀ x y : ℤ, proj B x y = proj A x y) ∧
      ((∀ x y : ℤ, rowShift B x y ≡ a*rowShift A x y [ZMOD d]) ∨
       (∀ x y : ℤ, rowShift B x y ≡ -(a*rowShift A x y) [ZMOD d])) := by
  obtain ⟨k,W,b,v,u⟩ := A
  obtain ⟨he,hk,hb,hW,hW',_,_,_,hdiv⟩ := hA.2
  have hd₀ : 0 < d := by omega
  obtain ⟨i,hl,hr⟩ := axis_center hd₀ (a*(W*u-2*b*v))
  obtain ⟨j,hl',hr'⟩ := axis_center hd₀ (a*(W*v-2*k*u))
  let X := a*v-2*k*i-W*j
  let Y := a*u-W*i-2*b*j
  have h₁ : W*Y-2*b*X = d*i+a*(W*u-2*b*v) := by rw [he]; dsimp [X,Y]; ring
  have h₂ : W*X-2*k*Y = d*j+a*(W*v-2*k*u) := by rw [he]; dsimp [X,Y]; ring
  rw [← h₁] at hl hr
  rw [← h₂] at hl' hr'
  have hsq : 4*(W*Y-2*b*X)^2 ≤ d^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  have hdvd : d ∣ s+k*Y^2-W*Y*X+b*X^2 := scale_glue_dvd he hrs hdiv i j
  by_cases ht : 0 ≤ W*X-2*k*Y
  · have hf : fits s d (k,W,b,X,Y) := ⟨he,hk,hb,hW,hW',ht,hr',hsq,hdvd⟩
    refine ⟨_,⟨hf.in_box hd hd',hf⟩,fun _ _ => rfl,Or.inl ?_⟩
    intro x y
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(i*x+j*y),?_⟩
    dsimp [rowShift]
    rw [h₁,h₂]
    ring
  · have hf : fits s d (k,W,b,-X,-Y) := by
      refine ⟨he,hk,hb,hW,hW',?_,?_,?_,?_⟩
      · linarith only [ht]
      · linarith only [hl']
      · linarith only [hsq]
      · convert hdvd using 1
        ring
    refine ⟨_,⟨hf.in_box hd hd',hf⟩,fun _ _ => rfl,Or.inr ?_⟩
    intro x y
    apply Int.modEq_iff_dvd.mpr
    refine ⟨i*x+j*y,?_⟩
    dsimp [rowShift]
    rw [show W*(-Y)-2*b*(-X) = -(W*Y-2*b*X) by ring,
        show W*(-X)-2*k*(-Y) = -(W*X-2*k*Y) by ring,h₁,h₂]
    ring

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.recenter_scale
