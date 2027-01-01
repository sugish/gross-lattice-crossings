import GrossCrossings.Directional.LensAddition44

/-! # A representative of the negative class with controlled support -/

namespace GrossCrossings.Directional.LensSupportNeg44

open LensSphere31 LensBased44 LensBinary44 LensClassSum44 LensAddition44

/-- Taking an additive inverse need not introduce any new nonsouth points. -/
theorem neg {p N m n s : ℕ} [Fintype (C p)] (hd : m+1 < 4*n) (f : Rep p N m n s) :
    letI := addition p N m n s hd
    ∃ u : Rep p N m n s, cls u = -cls f ∧ ∀ x, f.val x = (0,-1) → u.val x = (0,-1) := by
  let _ := addition p N m n s hd
  obtain ⟨u,v,h,hfu,hzero,hv⟩ := LensBasedInverse44.inverse_supported (by omega) f
  have W := laws p N m n s hd
  have hz : cls f + cls v = 0 := calc
    cls f + cls v = cls u + cls v := by rw [cls_eq_iff.mpr hfu]
    _ = cls (fold u v h) := (cls_fold W h).symm
    _ = cls (base p N m n s) := cls_eq_iff.mpr hzero
    _ = 0 := cls_base W
  refine ⟨v, ?_, hv⟩
  calc
    cls v = -cls f + (cls f + cls v) := by rw [← add_assoc, neg_add_cancel, zero_add]
    _ = -cls f := by rw [hz, add_zero]

#print axioms neg

end GrossCrossings.Directional.LensSupportNeg44
