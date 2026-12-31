import GrossCrossings.Directional.LensTietze37
import Mathlib.Topology.UnitInterval

/-! An invariant extension of a real height with prescribed endpoint values. -/

namespace GrossCrossings.Directional.LensHeight37

open LensSphere31

/-- Average over the two scalar groups, then correct the endpoint errors
by affine interpolation. Both errors vanish on the original closed set. -/
theorem extend {p q : ℕ} [NeZero p] {Z : Set (S q × S q)}
    (hc : IsClosed Z)
    (hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z)
    (V : Z × unitInterval → ℝ) (hv : Continuous V)
    (he : ∀ (a b : C p) x y (h : (x,y) ∈ Z) t,
      V (⟨(a • x,b • y),hs a b x y h⟩,t) = V (⟨(x,y),h⟩,t))
    (h0 : ∀ x, V (x,0) = 1) (h1 : ∀ x, V (x,1) = -1) :
    ∃ W : (S q × S q) × unitInterval → ℝ, Continuous W ∧
      (∀ (a b : C p) x y t, W ((a • x,b • y),t) = W ((x,y),t)) ∧
      (∀ x, W (x,0) = 1) ∧ (∀ x, W (x,1) = -1) ∧
      ∀ x : Z, ∀ t, W (x.val,t) = V (x,t) := by
  classical
  let A : Set ((S q × S q) × unitInterval) := Prod.fst ⁻¹' Z
  let lift : A → Z × unitInterval := fun z => (⟨z.val.1, z.property⟩, z.val.2)
  have hl : Continuous lift :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  obtain ⟨f, hf, hfZ⟩ := LensTietze37.extendReal (show IsClosed A from hc.preimage continuous_fst)
    (V ∘ lift) (hv.comp hl)
  let := Fintype.ofFinite (C p × C p)
  let w := (Fintype.card (C p × C p) : ℝ)⁻¹
  have hw : ∑ _g : C p × C p, w = 1 := by
    have hn : 0 < (Fintype.card (C p × C p) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  let H (z : (S q × S q) × unitInterval) :=
    ∑ g : C p × C p, w * f ((g.1 • z.1.1,g.2 • z.1.2),z.2)
  have hH : Continuous H := by
    apply continuous_finsetSum
    intro g _
    exact continuous_const.mul (hf.comp (((continuous_fst.fst.const_smul g.1).prodMk
      (continuous_fst.snd.const_smul g.2)).prodMk continuous_snd))
  have hI (a b : C p) (x y : S q) (t : unitInterval) :
      H ((a • x,b • y),t) = H ((x,y),t) := by
    apply Fintype.sum_equiv (Equiv.mulRight (a,b))
    intro g
    change w * f ((g.1 • a • x,g.2 • b • y),t) = w * f (((g.1*a) • x,(g.2*b) • y),t)
    rw [mul_smul, mul_smul]
  have hZ (z : Z) (t : unitInterval) : H (z.val,t) = V (z,t) := by
    obtain ⟨⟨x,y⟩, h⟩ := z
    calc
      _ = ∑ _g : C p × C p, w * V (⟨(x,y),h⟩,t) := by
        refine Finset.sum_congr rfl fun g _ => congrArg (w * ·) ?_
        exact (hfZ ⟨((g.1 • x,g.2 • y),t),hs g.1 g.2 x y h⟩).trans (he g.1 g.2 x y h t)
      _ = _ := by rw [← Finset.sum_mul, hw, one_mul]
  let W (z : (S q × S q) × unitInterval) :=
    H z + (1 - z.2.val) * (1 - H (z.1,0)) - z.2.val * (1 + H (z.1,1))
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Continuous (fun z : (S q × S q) × unitInterval => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact (hH.add ((continuous_const.sub ht).mul
      (continuous_const.sub (hH.comp (continuous_fst.prodMk continuous_const))))).sub
      (ht.mul (continuous_const.add (hH.comp (continuous_fst.prodMk continuous_const))))
  · intro a b x y t
    dsimp only [W]
    rw [hI, hI, hI]
  · intro x
    change H (x,0) + (1 - 0) * (1 - H (x,0)) - 0 * (1 + H (x,1)) = 1
    ring
  · intro x
    change H (x,1) + (1 - 1) * (1 - H (x,0)) - 1 * (1 + H (x,1)) = -1
    ring
  · intro z t
    dsimp only [W]
    rw [hZ, hZ, hZ, h0, h1]
    ring

#print axioms extend

end GrossCrossings.Directional.LensHeight37
