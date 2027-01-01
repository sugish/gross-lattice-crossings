import GrossCrossings.Directional.LensAddition44

/-! # A sum supported in the union of two supports -/

namespace GrossCrossings.Directional.LensSupportAdd44

open LensSphere31 LensBased44 LensBinary44 LensAddition44

/-- Two classes can be added without changing a common south value. -/
theorem add {p N m n s : ℕ} [Fintype (C p)] (hd : m+1 < 4*n)
    (f g : Rep p N m n s) :
    letI := addition p N m n s hd
    ∃ u : Rep p N m n s, cls u = cls f + cls g ∧
      ∀ x, f.val x = (0,-1) → g.val x = (0,-1) → u.val x = (0,-1) := by
  let _ := addition p N m n s hd
  let F (i : Multiplicative (ZMod 2)) := if i.toAdd = 0 then f else g
  obtain ⟨G,hr,hsep,hfix⟩ := LensTripleChoice44.choose hd F
  have ha := hsep (.ofAdd 0) (.ofAdd 1) (by decide)
  refine ⟨fold _ _ ha, ?_, ?_⟩
  · have hf : cls f = cls (G (.ofAdd 0)) := cls_eq_iff.mpr (hr (.ofAdd 0))
    have hg : cls g = cls (G (.ofAdd 1)) := cls_eq_iff.mpr (hr (.ofAdd 1))
    rw [hf, hg]
    exact LensClassSum44.cls_fold (laws p N m n s hd) ha
  · intro x hx hy
    rw [fold_apply, hfix (.ofAdd 0) x hx, hfix (.ofAdd 1) x hy]
    apply Prod.ext <;> simp

#print axioms add

end GrossCrossings.Directional.LensSupportAdd44
