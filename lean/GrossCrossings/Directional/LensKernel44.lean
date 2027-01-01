import GrossCrossings.Directional.LensRestrictClass44
import GrossCrossings.Directional.LensRaiseClass44
import GrossCrossings.Directional.LensAddition44

/-! # Kernel of restriction to a product skeleton

Vanishing after restriction gives a nullhomotopy on the smaller
skeleton relative to the fixed s-skeleton. Extending it produces a
representative equal to south on the entire k-skeleton.
-/

namespace GrossCrossings.Directional.LensKernel44

open LensSphere31 LensJoinDim41 LensBased44 LensBinary44 LensAddition44
open LensRestrictClass44

variable {p N k m n s : ℕ} [Fintype (C p)]

theorem mem_ker_iff (h : k ≤ m) (hd : m+1 < 4*n) (hsk : s ≤ k)
    (f : Rep p N m n s) :
    letI := addition p N m n s hd
    letI := addition p N k n s (by omega)
    cls f ∈ (res h hd).ker ↔
      ∃ g : Rep p N m n s, cls g = cls f ∧
        ∀ x, dim x.val.1.val + dim x.val.2.val ≤ k → g.val x = (0,-1) := by
  let _ := addition p N m n s hd
  let _ := addition p N k n s (by omega)
  change res h hd (cls f) = 0 ↔ _
  rw [res_cls h hd]
  change cls (restrict h f) = cls (base p N k n s) ↔ _
  constructor
  · intro he
    obtain ⟨g,hg,hgk⟩ := LensRaiseClass44.raise_of_rel h hsk f (restrict h f)
      (restrict_val h f) (cls_eq_iff.mp he)
    exact ⟨g,(cls_eq_iff.mpr hg).symm,hgk⟩
  · rintro ⟨g,hg,hgk⟩
    have he : restrict h g = base p N k n s := by
      have hv : (restrict h g).val = (base p N k n s).val :=
        funext fun x => (restrict_val h g x).trans (hgk (incl h x) x.property)
      generalize restrict h g = a, base p N k n s = b at hv ⊢
      cases a
      cases b
      congr 1
    rw [← res_cls h hd, ← hg, res_cls h hd, he]

/-- The same criterion directly for an arbitrary class. -/
theorem mem_ker_iff_exists (h : k ≤ m) (hd : m+1 < 4*n) (hsk : s ≤ k)
    (a : Cl p N m n s) :
    letI := addition p N m n s hd
    letI := addition p N k n s (by omega)
    a ∈ (res h hd).ker ↔
      ∃ g : Rep p N m n s, cls g = a ∧
        ∀ x, dim x.val.1.val + dim x.val.2.val ≤ k → g.val x = (0,-1) := by
  obtain ⟨f,rfl⟩ := LensClassSum44.onto a
  exact mem_ker_iff h hd hsk f

#print axioms mem_ker_iff
#print axioms mem_ker_iff_exists

end GrossCrossings.Directional.LensKernel44
