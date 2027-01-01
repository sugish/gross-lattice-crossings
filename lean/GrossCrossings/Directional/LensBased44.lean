import GrossCrossings.Directional.LensProductDomain43
import GrossCrossings.Directional.LensNormalize39
import GrossCrossings.Directional.LensStitch43

/-! # Relative homotopy classes on the product skeleton

Both cyclic actions preserve the representatives. Throughout a homotopy
the lower skeleton stays at the south pole.
-/

namespace GrossCrossings.Directional.LensBased44

open LensProductDomain43 LensSphere31 LensNormalize39 LensJoinDim41

structure Rep (p N m n s : ℕ) [Fintype (C p)] where
  val : B p N m → E n × ℝ
  cont : Continuous val
  unit : ∀ x, normSq (val x) = 1
  left : ∀ (a : C p) x, val (a • x) = val x
  rightInv : ∀ a x, val (right a x) = val x
  low : ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → val x = (0, -1)

variable {p N m n s : ℕ} [Fintype (C p)]

def Rel (f g : Rep p N m n s) : Prop :=
  ∃ H : B p N m × unitInterval → E n × ℝ, Continuous H ∧
    (∀ z, normSq (H z) = 1) ∧
    (∀ (a : C p) x t, H (a • x, t) = H (x, t)) ∧
    (∀ a x t, H (right a x, t) = H (x, t)) ∧
    (∀ x, H (x, 0) = f.val x) ∧ (∀ x, H (x, 1) = g.val x) ∧
    ∀ x, dim x.val.1.val + dim x.val.2.val ≤ s → ∀ t, H (x, t) = (0, -1)

theorem Rel.refl (f : Rep p N m n s) : Rel f f :=
  ⟨fun z => f.val z.1, f.cont.comp continuous_fst, fun z => f.unit z.1,
    fun a x _ => f.left a x, fun a x _ => f.rightInv a x, fun _ => rfl, fun _ => rfl,
    fun x hx _ => f.low x hx⟩

variable {f g h : Rep p N m n s}

theorem Rel.symm (h : Rel f g) : Rel g f := by
  obtain ⟨H, hc, hu, hl, hr, h0, h1, hs⟩ := h
  refine ⟨fun z => H (z.1, unitInterval.symm z.2),
    hc.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)),
    fun _ => hu _, fun a x _ => hl a x _, fun a x _ => hr a x _, ?_, ?_,
    fun x hx _ => hs x hx _⟩
  · intro x
    simp only [unitInterval.symm_zero, h1]
  · intro x
    simp only [unitInterval.symm_one, h0]

theorem Rel.trans (hf : Rel f g) (hg : Rel g h) : Rel f h := by
  obtain ⟨F, fc, fu, fl, fr, f0, f1, fs⟩ := hf
  obtain ⟨G, gc, gu, gl, gr, g0, g1, gs⟩ := hg
  obtain ⟨H, hc, h0, h1, ht⟩ := LensStitch43.stitch F G (fun z => h.val z.1)
    fc gc (h.cont.comp continuous_fst) (fun x => (f1 x).trans (g0 x).symm)
    (fun x => (g1 x).symm)
  have slice (t : unitInterval) :
      ∃ u, (∀ x, H (x, t) = F (x, u)) ∨ (∀ x, H (x, t) = G (x, u)) := by
    obtain ⟨u, he | he | he⟩ := ht t
    · exact ⟨u, Or.inl he⟩
    · exact ⟨u, Or.inr he⟩
    · exact ⟨1, Or.inr fun x => (he x).trans (g1 x).symm⟩
  refine ⟨H, hc, ?_, ?_, ?_, fun x => (h0 x).trans (f0 x), h1, ?_⟩
  · rintro ⟨x, t⟩
    obtain ⟨u, he | he⟩ := slice t
    · rw [he, fu]
    · rw [he, gu]
  · intro a x t
    obtain ⟨u, he | he⟩ := slice t
    · rw [he, he, fl]
    · rw [he, he, gl]
  · intro a x t
    obtain ⟨u, he | he⟩ := slice t
    · rw [he, he, fr]
    · rw [he, he, gr]
  · intro x hx t
    obtain ⟨u, he | he⟩ := slice t
    · exact (he x).trans (fs x hx u)
    · exact (he x).trans (gs x hx u)

instance : Setoid (Rep p N m n s) where
  r := Rel
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

abbrev Cl (p N m n s : ℕ) [Fintype (C p)] :=
  Quotient (inferInstance : Setoid (Rep p N m n s))

def cls (f : Rep p N m n s) : Cl p N m n s := Quotient.mk _ f

theorem cls_eq_iff : cls f = cls g ↔ Rel f g :=
  ⟨Quotient.exact, fun h => Quotient.sound (show f ≈ g from h)⟩

#print axioms Rel.refl
#print axioms Rel.symm
#print axioms Rel.trans
#print axioms cls_eq_iff

end GrossCrossings.Directional.LensBased44
