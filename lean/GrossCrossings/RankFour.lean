import GrossCrossings.Ambient
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! The integral rank and trace discriminant of the embedded family orders. -/

namespace GrossCrossings.Ambient

open Orders

noncomputable def familyOrderBasis {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) :
    Module.Basis (Fin 4) ℤ (familyOrder f k hp) :=
  (integralBasis (f.c k) f.u f.v).map (familyOrderEquiv f k hp).toAddEquiv.toIntLinearEquiv

theorem familyOrderBasis_coe {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) (i : Fin 4) :
    (familyOrderBasis f k hp i : AlgebraAt p) = embed p f.u f.v (basis i) := by
  simp only [familyOrderBasis, Module.Basis.map_apply, integralBasis_eq,
    AddEquiv.coe_toIntLinearEquiv]
  rfl

theorem familyOrder_finite {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) :
    Module.Finite ℤ (familyOrder f k hp) := Module.Finite.of_basis (familyOrderBasis f k hp)

theorem familyOrder_free {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) :
    Module.Free ℤ (familyOrder f k hp) := Module.Free.of_basis (familyOrderBasis f k hp)

theorem familyOrder_finrank {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) :
    Module.finrank ℤ (familyOrder f k hp) = 4 := by
  simpa using Module.finrank_eq_card_basis (familyOrderBasis f k hp)

/-- The positive trace Gram matrix in the rational quaternion algebra. -/
noncomputable def orderTraceGram {p : ℤ} {O : Subring (AlgebraAt p)} (b : Module.Basis (Fin 4) ℤ O) :
    Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => 2 * ((b i : AlgebraAt p) * star (b j : AlgebraAt p)).re

/-- A full integral basis realizes the trace discriminant `p²`. -/
def HasReducedDiscriminant (p : ℤ) (O : Subring (AlgebraAt p)) : Prop :=
  ∃ b : Module.Basis (Fin 4) ℤ O, (orderTraceGram b).det = (p : ℚ)^2

theorem twice_re_embed (p u v : ℤ) (a : Elem) :
    2*(embed p u v a).re = (trace u v a : ℚ) := by
  simp [embed, coordinates, integralCoordinates, trace]
  ring

theorem familyOrderBasis_traceGram {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) :
    orderTraceGram (familyOrderBasis f k hp) =
    (Orders.traceGram (f.c k) f.u f.v).map (Int.castRingHom ℚ) := by
  ext i j
  change 2 * (((familyOrderBasis f k hp i : AlgebraAt p) *
    star (familyOrderBasis f k hp j : AlgebraAt p)).re) = _
  rw [familyOrderBasis_coe, familyOrderBasis_coe, ← embed_conj,
    ← embed_mul ((family_redDisc f k).trans hp), twice_re_embed]
  rfl

theorem familyOrder_reducedDiscriminant {p : ℤ} (f : Family) (k : ℤ) (hp : f.p k = p) :
    HasReducedDiscriminant p (familyOrder f k hp) := by
  refine ⟨familyOrderBasis f k hp, ?_⟩
  rw [familyOrderBasis_traceGram]
  change ((Orders.traceGram (f.c k) f.u f.v).map (fun x : ℤ => (x : ℚ))).det = _
  rw [← Int.cast_det, family_det_traceGram, hp, Int.cast_pow]

end GrossCrossings.Ambient
