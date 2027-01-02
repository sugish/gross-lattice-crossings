import GrossCrossings.Directional.LensConeModel59
import GrossCrossings.Directional.LensSection36

/-! # The lens-space corner of the two disk factors

At radius one, changing either representative by a pth root of unity
induces exactly the corresponding move in the disk quotient.
-/

noncomputable section

namespace GrossCrossings.Directional.LensCone59

open LensSphere31

def corner (p n : ℕ) [NeZero p] : L p n × L p n → Disk p n :=
  fun t => Quotient.lift₂ (fun x y : S n => Quot.mk (baseRel p) (1,1,x,y)) (by
    rintro x y x' y' ⟨a, ha⟩ ⟨b, hb⟩
    symm
    apply Quot.sound
    refine ⟨(a.val : ℂ), (b.val : ℂ), rfl, rfl, norm_scalar a, norm_scalar b,
      Or.inr ⟨a, rfl⟩, Or.inr ⟨b, rfl⟩, ?_, ?_⟩
    · exact congrArg Subtype.val ha.symm
    · exact congrArg Subtype.val hb.symm) t.1 t.2

theorem corner_base (p : ℕ) [NeZero p] {n : ℕ} (z : S n × S n) :
    corner p n (LensSection36.base p z) = Quot.mk (baseRel p) (1,1,z.1,z.2) := rfl

theorem corner_mk (p : ℕ) [NeZero p] {n : ℕ} (x y : S n) :
    corner p n (LensPlan31.q x, LensPlan31.q y) = Quot.mk (baseRel p) (1,1,x,y) := rfl

theorem continuous_corner (p n : ℕ) [NeZero p] : Continuous (corner p n) := by
  apply (LensSection36.base_open p n).isQuotientMap.continuous_iff.mpr
  have h : Continuous (fun z : S n × S n => ((1,1,z) : Dom n)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact continuous_quot_mk.comp h

#print axioms corner_base
#print axioms corner_mk
#print axioms continuous_corner

end GrossCrossings.Directional.LensCone59
