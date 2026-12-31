import GrossCrossings.Directional.LensGuard37
import GrossCrossings.Directional.LensSum37
import GrossCrossings.Directional.LensExtend37
import GrossCrossings.Directional.LensHeight37
import GrossCrossings.Directional.LensBridge37

/-! Localize the pole homotopy to a closed set containing the zero set of
an auxiliary vector. Only ordinary extensions and a projection onto the
appropriate character are used. No extension through the unit sphere is
assumed. -/

namespace GrossCrossings.Directional.LensResidual37

open LensSphere31

variable {p q n r : ℕ} [NeZero p]

/-- A local path of sections over a closed invariant region. The vector
v supplies the remaining r coordinates, protecting its complement. -/
structure Patch (p q n r : ℕ) [NeZero p] where
  Z : Set (S q × S q)
  closed : IsClosed Z
  stable : ∀ (a b : C p) x y, (x,y) ∈ Z → (a • x,b • y) ∈ Z
  v : S q × S q → E r
  hv : Continuous v
  ev : ∀ (a b : C p) x y, v (a • x,b • y) = ((a⁻¹*b).val : ℂ) • v (x,y)
  cover : ∀ x, v x = 0 → x ∈ Z
  V : Z × unitInterval → E n
  H : Z × unitInterval → ℝ
  hV : Continuous V
  hH : Continuous H
  eV : ∀ (a b : C p) x y (h : (x,y) ∈ Z) t,
    V (⟨(a • x,b • y),stable a b x y h⟩,t) = ((a⁻¹*b).val : ℂ) • V (⟨(x,y),h⟩,t)
  eH : ∀ (a b : C p) x y (h : (x,y) ∈ Z) t,
    H (⟨(a • x,b • y),stable a b x y h⟩,t) = H (⟨(x,y),h⟩,t)
  start : ∀ x, H (x,0) = 1
  finish : ∀ x, H (x,1) = -1
  guard : ∀ z, H z = 0 → V z ≠ 0

/-- The only pole homotopy required takes values in n coordinates on Z.
This includes the case in which Z is exactly the zero set of v. -/
theorem Patch.difference (D : Patch p q n r) (hk : q+2 ≤ n+r) :
    LensData31.Difference p q (n+r) := by
  obtain ⟨W,hW,eW,wZ⟩ := LensExtend37.extend D.closed D.stable D.V D.hV D.eV
  obtain ⟨F,hF,eF,f0,f1,fZ⟩ :=
    LensHeight37.extend D.closed D.stable D.H D.hH D.eH D.start D.finish
  obtain ⟨J,hJ,eJ,inj⟩ := LensSum37.pair n r
  refine LensGuard37.difference hk (fun z => J (W z,D.v z.1)) F
    (hJ.comp (hW.prodMk (D.hv.comp continuous_fst))) hF ?_ eF ?_ ?_ ?_
  · intro a b x y t
    dsimp only
    rw [eW, D.ev, eJ]
  · intro x
    rw [f0]
    exact zero_lt_one
  · intro x
    rw [f1]
    exact neg_lt_zero.mpr zero_lt_one
  · rintro ⟨z,t⟩ hz hj
    obtain ⟨hw,hv⟩ := inj _ _ hj
    let x : D.Z := ⟨z,D.cover z hv⟩
    exact D.guard (x,t) ((fZ x t).symm.trans hz) ((wZ x t).symm.trans hw)

theorem Patch.section (D : Patch p q n r) (hk : q+2 ≤ n+r) :
    LensSection36.HasSection p q (n+r) :=
  LensSection36.difference_iff.mp (D.difference hk)

end GrossCrossings.Directional.LensResidual37
