import GrossCrossings.Directional.LensMask39
import GrossCrossings.Directional.LensWedge39
import GrossCrossings.Directional.LensSpread39

/-! Simultaneous displacements fixed at every wedge-valued point. -/

noncomputable section

namespace GrossCrossings.Directional.LensControl39

open LensSphere31 LensPoleClass38 LensTilt37 LensWedge39 LensMask39

variable {p q n : ℕ} [NeZero p] {Z : Set (S q × S q)}
  {hs : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z}

structure Near (s : unitInterval → Sections p q n Z hs) where
  F : Space q × ℝ → E n
  smooth : ContDiff ℝ 1 F
  equiv : correct p F
  close : ∀ z : Z, ∀ t, dist (atTime F (z.val,t)) ((s t).val z).1 < 1 / 2

variable {s : unitInterval → Sections p q n Z hs}
  (D : Near s) (u : unitInterval → Sections p q n Z hs)

/-- Turn down the displacement using the smaller of the two original heights. -/
def Near.field (t : unitInterval) (z : Z) : E n :=
  move ((s t).val z) ((u t).val z).2 (atTime D.F (z.val,t))

theorem Near.cont (t : unitInterval) : Continuous (D.field u t) :=
  move_cont (s t).val.continuous (u t).val.continuous.snd
    ((evaluation D.smooth.continuous).comp (continuous_subtype_val.prodMk continuous_const))

theorem Near.joint (hc : IsClosed Z) (h : Continuous s) (h' : Continuous u) :
    Continuous (Function.uncurry (D.field u)) := by
  let : LocallyCompactSpace ↥Z := hc.locallyCompactSpace
  have ev (r : unitInterval → Sections p q n Z hs) (hr : Continuous r) :
      Continuous (fun z : unitInterval × Z => (r z.1).val z.2) :=
    ((continuous_subtype_val.comp hr).comp continuous_fst).eval continuous_snd
  exact move_cont (ev s h) (ev u h').snd ((evaluation D.smooth.continuous).comp
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst))

theorem Near.smul (t : unitInterval) (a b : C p) (x y : S q) (h : (x,y) ∈ Z) :
    D.field u t ⟨(a • x,b • y),hs a b x y h⟩ =
      ((a⁻¹*b).val:ℂ) • D.field u t ⟨(x,y),h⟩ := by
  unfold field
  simp only [(s t).property.2 a b x y h, (u t).property.2 a b x y h,
    D.equiv a b x y t, move_equiv]

theorem Near.dist_lt (t : unitInterval) (z : Z) :
    dist (D.field u t z) ((s t).val z).1 < 1 / 2 :=
  (move_close _ _ _).trans_lt (D.close z t)

theorem Near.unchanged (t : unitInterval) (h : apart (s t) (u t)) (z : Z) :
    D.field u t z = ((s t).val z).1 :=
  move_off ((h z).imp (congrArg Prod.snd) (congrArg Prod.snd)) _

theorem Near.forced (z : Z) (t : unitInterval)
    (h : 1 / 2 ≤ ((s t).val z).2) (h' : 1 / 2 ≤ ((u t).val z).2)
    (hv : D.field u t z = 0) : atTime D.F (z.val,t) = 0 :=
  (move_full h h' _).symm.trans hv

end GrossCrossings.Directional.LensControl39
