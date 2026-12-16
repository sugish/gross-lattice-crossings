import GrossCrossings.Directional.PrimitiveAxis
import GrossCrossings.Directional.Related

/-!
# Retaining the isometry when marking a primitive axis

The transfer witness is an integral equivalence of the two adjugate
forms. We keep this witness through the final swap of the two coordinates.
-/

open Matrix
namespace GrossCrossings.Directional
open WitnessBridge

/-- The marked pair in the first two slots has nonnegative area.
The determinant identity then gives the sign of the last polar entry. -/
private theorem axis_last_pos {p : ℕ} {N : Mat} {V w : Point}
    {k c v b u W a : ℤ} (hp : 0 < p) (hN : Admissible p N)
    (hV : sixPrimitive V) (hr : restriction N V w a)
    (hdet : (polar k c v b u W).det = 2*(p:ℤ))
    (hm : markedGram (polar k c v b u W) = (norm N w,norm N V,a)) :
    0 < k ∧ 4*k*b-W^2 = norm N V := by
  have hf := right_of_admissible hp hN
  have hd : 0 < norm N V := by
    refine lt_of_le_of_ne (hf.nonneg V) ?_
    intro h
    exact prim_not_twice hV ⟨0, by rw [smul_zero]; exact hf.definite V h.symm⟩
  have hg : 0 ≤ norm N V * norm N w - a^2 := by
    have h := hf.nonneg ((-a) • V + norm N V • w)
    rw [hr] at h
    apply nonneg_of_mul_nonneg_right _ hd
    linarith only [h]
  have hpos : 0 ≤ 2*k*(2*(p:ℤ)) := by
    rw [← hdet,← area_polar,area]
    simp only [markedGram,Prod.mk.injEq] at hm
    rw [hm.1,hm.2.1,hm.2.2]
    exact hg
  have hk : 0 ≤ 2*k := nonneg_of_mul_nonneg_left hpos (by omega)
  rw [entries,Prod.mk.injEq,Prod.mk.injEq] at hm
  have he : 4*k*b-W^2 = norm N V := by linarith only [hm.2.1]
  refine ⟨?_,he⟩
  by_contra! hn
  rw [show k = 0 by omega] at he
  linarith only [he,hd,sq_nonneg W]

/-- Start reduction at the norm of any specified primitive vector. -/
theorem Related.primitiveAxis_of_vector {p : ℕ} {N : Mat} {V : Point}
    (hp : 0 < p) (hN : Admissible p N) (hV : sixPrimitive V) :
    ∃ c k W b v u : ℤ, (polar c k W b v u).det = 2*(p:ℤ) ∧
      Related (polar c k W b v u) N ∧ 0 < k ∧ 4*k*b-W^2 = norm N V := by
  obtain ⟨w,z,hz⟩ := primitiveAxis_basis hV
  obtain ⟨a,hr,_⟩ := restrictions_of_admissible hN V w
  obtain ⟨k,c,v,b,u,W,R,hdet,hm,hadj⟩ :=
    SaturatedExtension.of_columns (z := z) hN hr hz
  have he : Related N (polar k c v b u W) :=
    ⟨R, Int.isUnit_iff.mpr (adjugate_isometry_det hp hN.1 hdet hadj), hadj⟩
  obtain ⟨hdet',hs⟩ := Related.swap02 k c v b u W
  exact ⟨c,k,W,b,u,v,hdet'.trans hdet,hs.trans he.symm,
    axis_last_pos hp hN hV hr hdet hm⟩

/-- Primitive representation alone supplies an equivalent model with
the requested leading minor and a positive first polar coefficient. -/
theorem Related.primitiveAxis {p : ℕ} {N : Mat} {d : ℤ}
    (hp : 0 < p) (hN : Admissible p N) (ho : WitnessBridge.occurs N d) :
    ∃ c k W b v u : ℤ, (polar c k W b v u).det = 2*(p:ℤ) ∧
      Related (polar c k W b v u) N ∧ 0 < k ∧ 4*k*b-W^2 = d := by
  obtain ⟨V,hV,rfl⟩ := ho
  exact Related.primitiveAxis_of_vector hp hN hV

end GrossCrossings.Directional
