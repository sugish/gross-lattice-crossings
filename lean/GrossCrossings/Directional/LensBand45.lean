import GrossCrossings.Directional.LensChart45
import GrossCrossings.Directional.LensFramed42

/-! # Pulling the radial frame back to the band of a product skeleton -/

namespace GrossCrossings.Directional.LensBand45

open LensSphere31 LensJoinModel41 LensJoinBand41 LensJoinBottom41
open LensBridge45 LensChart45 LensFramed42

variable {p N m n c : ℕ} [NeZero p] [Fintype (C p)]

/-- The same norm-preserving frame and its inverse are jointly continuous
on the complement of the lower skeleton. -/
theorem band_frame (hn : 0 < n) (hm : m ≤ 2*n+2*c-1)
    (hF : LensChart37.Frame (bandAct p N n c) n) :
    ∃ U : ↥(band p N m n) → (E n ≃ E n),
      Continuous (fun z : ↥(band p N m n) × E n => U z.1 z.2) ∧
      (∀ x v, ‖U x v‖ = ‖v‖) ∧
      (∀ (a b : C p) (x y : ↥(band p N m n)), MovesBy a b (raw x.val) (raw y.val) →
        ∀ v, U y v = ((a⁻¹*b).val : ℂ) • U x v) ∧
      Continuous (fun z : ↥(band p N m n) × E n => (U z.1).symm z.2) := by
  obtain ⟨U,hu,hi,hnorm,he,_⟩ := LensRadialFrame42.frame hF
  let row (x : ↥(band p N m n)) : ↥(lowSet p N m) := ⟨raw x.val,mem x.val⟩
  let j (x : ↥(band p N m n)) : Band p N n c := liftBand hn hm ⟨row x,x.property⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hpair : Continuous (fun z : ↥(band p N m n) × E n => (j z.1,z.2)) :=
    (hj.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun x => U (j x), hu.comp hpair, fun x => hnorm (j x), ?_, hi.comp hpair⟩
  intro a b x y h v
  have hmove : j y = bandAct p N n c a b (j x) :=
    Subtype.ext (rows_move a b (row x) (row y) h)
  exact (congrArg (fun z => U z v) hmove).trans (he a b (j x) v)

#print axioms band_frame

end GrossCrossings.Directional.LensBand45
