import GrossCrossings.Directional.LensBinary44
import GrossCrossings.Directional.LensTuple44
import Mathlib.Data.ZMod.Basic

/-! # Simultaneous choice of separated relative representatives -/

namespace GrossCrossings.Directional.LensTripleChoice44

open LensSphere31 LensProductDomain43 LensBased44 LensBinary44

/-- Use constant input paths and retain the deformation parameter. Every
original south value remains fixed, including those on the lower skeleton. -/
theorem choose {L : Type*} [Group L] [Fintype L] {p N m n s : ℕ} [Fintype (C p)]
    (hd : m+1 < 4*n) (F : L → Rep p N m n s) :
    ∃ G : L → Rep p N m n s, (∀ i, Rel (F i) (G i)) ∧
      (∀ i j, i ≠ j → Apart (G i) (G j)) ∧
      ∀ i x, (F i).val x = (0,-1) → (G i).val x = (0,-1) := by
  obtain ⟨H,hc,hu,hl,hr,h0,hfix,_,hsep⟩ :=
    LensTuple44.relative hd (fun i z => (F i).val z.1)
      (fun i => (F i).cont.comp continuous_fst) (fun i z => (F i).unit z.1)
      (fun i a x _ => (F i).left a x) (fun i a x _ => (F i).rightInv a x)
  have south (i : L) (x : B p N m) (hx : (F i).val x = (0,-1)) (t : unitInterval) :
      H i ((x,0),t) = (0,-1) := (hfix i (x,0) hx t).trans hx
  let G : L → Rep p N m n s := fun i =>
    { val := fun x => H i ((x,0),1)
      cont := (hc i).comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
      unit := fun x => hu i ((x,0),1)
      left := fun a x => hl i a x 0 1
      rightInv := fun a x => hr i a x 0 1
      low := fun x hx => south i x ((F i).low x hx) 1 }
  refine ⟨G, ?_, fun i j hij x => hsep (x,0) i j hij, fun i x hx => south i x hx 1⟩
  intro i
  exact ⟨fun z => H i ((z.1,0),z.2),
    (hc i).comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd),
    fun z => hu i ((z.1,0),z.2), fun a x t => hl i a x 0 t, fun a x t => hr i a x 0 t,
    fun x => h0 i (x,0), fun _ => rfl, fun x hx => south i x ((F i).low x hx)⟩

/-- Three classes admit representatives for which both parenthesizations
of the binary sum are defined. -/
theorem triple {p N m n s : ℕ} [Fintype (C p)]
    (hd : m+1 < 4*n) (f g h : Rep p N m n s) :
    ∃ u v w, Rel f u ∧ Rel g v ∧ Rel h w ∧ Apart u v ∧ Apart u w ∧ Apart v w := by
  let F (i : Multiplicative (ZMod 3)) :=
    if i.toAdd = 0 then f else if i.toAdd = 1 then g else h
  obtain ⟨G,hrel,hsep,_⟩ := choose hd F
  exact ⟨G (.ofAdd 0), G (.ofAdd 1), G (.ofAdd 2),
    hrel (.ofAdd 0), hrel (.ofAdd 1), hrel (.ofAdd 2),
    hsep (.ofAdd 0) (.ofAdd 1) (by decide),
    hsep (.ofAdd 0) (.ofAdd 2) (by decide),
    hsep (.ofAdd 1) (.ofAdd 2) (by decide)⟩

#print axioms choose
#print axioms triple

end GrossCrossings.Directional.LensTripleChoice44
