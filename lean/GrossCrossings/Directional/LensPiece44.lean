import GrossCrossings.Directional.LensAddition44
import GrossCrossings.Directional.LensSupportAdd44
import GrossCrossings.Directional.LensSupportNeg44

/-! # Classes represented by maps fixed at the south pole on a prescribed set

Closure under sums and negatives uses representatives. No closedness or
invariance of the prescribed set is needed.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPiece44

open LensSphere31 LensProductDomain43 LensBased44 LensBinary44 LensAddition44

variable {p N m n s : ℕ} [Fintype (C p)]

/-- Classes admitting a representative equal to the south pole on `D`. -/
def subgroup (hd : m+1 < 4*n) (D : Set (B p N m)) :
    letI := addition p N m n s hd
    AddSubgroup (Cl p N m n s) := by
  let _ := addition p N m n s hd
  exact {
    carrier := {u | ∃ f : Rep p N m n s, cls f = u ∧ ∀ x ∈ D, f.val x = (0,-1)}
    zero_mem' := ⟨base p N m n s, LensClassSum44.cls_base (laws p N m n s hd),
      fun _ _ => rfl⟩
    add_mem' := by
      rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
      obtain ⟨u, hu, hs⟩ := LensSupportAdd44.add hd f g
      exact ⟨u, hu, fun x hx => hs x (hf x hx) (hg x hx)⟩
    neg_mem' := by
      rintro _ ⟨f, rfl, hf⟩
      obtain ⟨u, hu, hs⟩ := LensSupportNeg44.neg hd f
      exact ⟨u, hu, fun x hx => hs x (hf x hx)⟩ }

theorem mem_subgroup (hd : m+1 < 4*n) (D : Set (B p N m)) (u : Cl p N m n s) :
    letI := addition p N m n s hd
    u ∈ subgroup (s := s) hd D ↔
      ∃ f : Rep p N m n s, cls f = u ∧ ∀ x ∈ D, f.val x = (0,-1) :=
  Iff.rfl

theorem zsmul (hd : m+1 < 4*n) (f : Rep p N m n s) (a : ℤ) :
    letI := addition p N m n s hd
    ∃ u : Rep p N m n s, cls u = a • cls f ∧
      ∀ x, f.val x = (0,-1) → u.val x = (0,-1) := by
  let _ := addition p N m n s hd
  let D := {x | f.val x = (0,-1)}
  let G := subgroup (s := s) hd D
  have hf : cls f ∈ G := ⟨f, rfl, fun _ hx => hx⟩
  exact G.zsmul_mem hf a

#print axioms subgroup
#print axioms mem_subgroup
#print axioms zsmul

end GrossCrossings.Directional.LensPiece44
