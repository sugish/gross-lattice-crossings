import GrossCrossings.Directional.LensAddition44

/-! # Restriction of relative classes to a smaller product skeleton

Keep the relative dimension fixed. Restriction preserves separation
of representatives and commutes with the pointwise fold.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRestrictClass44

open LensSphere31 LensProductDomain43 LensBased44 LensBinary44 LensClassSum44 LensAddition44

variable {p N m k n s : ℕ} [Fintype (C p)]

def incl (h : k ≤ m) (x : B p N k) : B p N m := ⟨x.val, x.property.trans h⟩

theorem continuous_incl (h : k ≤ m) : Continuous (incl (p := p) (N := N) h) :=
  continuous_subtype_val.subtype_mk _

def restrict (h : k ≤ m) (f : Rep p N m n s) : Rep p N k n s where
  val x := f.val (incl h x)
  cont := f.cont.comp (continuous_incl h)
  unit x := f.unit (incl h x)
  left a x := f.left a (incl h x)
  rightInv a x := f.rightInv a (incl h x)
  low x := f.low (incl h x)

@[simp] theorem restrict_val (h : k ≤ m) (f : Rep p N m n s) (x : B p N k) :
    (restrict h f).val x = f.val (incl h x) := rfl

variable {f g : Rep p N m n s}

theorem restrict_rel (h : k ≤ m) (hr : Rel f g) :
    Rel (restrict h f) (restrict h g) := by
  obtain ⟨H, hc, hu, hl, hr', h0, h1, hs⟩ := hr
  exact ⟨fun z => H (incl h z.1, z.2),
    hc.comp (((continuous_incl h).comp continuous_fst).prodMk continuous_snd),
    fun z => hu (incl h z.1,z.2), fun a x => hl a (incl h x),
    fun a x => hr' a (incl h x), fun x => h0 (incl h x),
    fun x => h1 (incl h x), fun x => hs (incl h x)⟩

theorem restrict_apart (h : k ≤ m) (ha : Apart f g) :
    Apart (restrict h f) (restrict h g) := fun x => ha (incl h x)

/-- Restriction is additive for the two group laws constructed by separation. -/
def res (h : k ≤ m) (hd : m+1 < 4*n) :
    letI := addition p N m n s hd
    letI := addition p N k n s (by omega)
    Cl p N m n s →+ Cl p N k n s := by
  let _ := addition p N m n s hd
  let _ := addition p N k n s (by omega)
  let T : Cl p N m n s → Cl p N k n s :=
    Quotient.lift (fun f => cls (restrict h f))
      (fun _ _ hr => cls_eq_iff.mpr (restrict_rel h hr))
  refine { toFun := T, map_zero' := rfl, map_add' := ?_ }
  intro a b
  obtain ⟨u, rfl⟩ := onto a
  obtain ⟨v, rfl⟩ := onto b
  obtain ⟨u', v', hu, hv, ha⟩ := (laws p N m n s hd).pair u v
  have hsum : cls (fold u' v' ha) = cls u' + cls v' := cls_fold (laws p N m n s hd) ha
  rw [cls_eq_iff.mpr hu, cls_eq_iff.mpr hv, ← hsum]
  exact cls_fold (laws p N k n s (by omega)) (restrict_apart h ha)

@[simp] theorem res_cls (h : k ≤ m) (hd : m+1 < 4*n) (f : Rep p N m n s) :
    letI := addition p N m n s hd
    letI := addition p N k n s (by omega)
    res h hd (cls f) = cls (restrict h f) := rfl

#print axioms restrict
#print axioms restrict_rel
#print axioms restrict_apart
#print axioms res
#print axioms res_cls

end GrossCrossings.Directional.LensRestrictClass44
