import GrossCrossings.Directional.CoarseHalf
import GrossCrossings.Directional.PrimitiveAxisRelated
import GrossCrossings.Directional.RelatedReduction
import GrossCrossings.Directional.SmallAxisRelated

/-!
# An isometry from a common short axis

The first lattice is in reduced coordinates. On the right put the
primitive representative last, reduce its complement, then compare
the two reduced blocks. At norm 15 the left block must have k = 2.
-/
namespace GrossCrossings.Directional

theorem small_axis_related {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {N : Mat} {c k W b v u : ℤ} (hn : Admissible p N)
    (hm : (polar c k W b v u).det = 2*(p:ℤ))
    (hk : 0 < k) (hb : k ≤ b) (hw : W^2 ≤ k^2)
    (he : let d := 4*k*b-W^2
          d = 3 ∨ d = 4 ∨ d = 7 ∨ d = 8 ∨ (d = 15 ∧ k = 2))
    (ho : WitnessBridge.occurs N (4*k*b-W^2)) :
    Related (polar c k W b v u) N := by
  let d := 4*k*b-W^2
  have hd : 0 < d := by
    dsimp only [d]
    nlinarith only [hw,mul_le_mul_of_nonneg_left hb hk.le,sq_pos_of_pos hk]
  obtain ⟨C₀,K₀,T₀,B₀,V₀,U₀,hdet,hrel,hK₀,he₀⟩ := Related.primitiveAxis hp.pos hn ho
  obtain ⟨C,K,T,B,V,U,hdet',hrel',hD,hK,hB,hT₀,hT,_⟩ :=
    Related.reduced_axis_polar hdet hrel hK₀ he₀ hd
  have hT' : T^2 ≤ K^2 := by nlinarith only [mul_self_le_mul_self hT₀ hT]
  exact (small_axis_reduced_related hp hp3 hk hb hw hK hB hT' hT₀ rfl hD he hm hdet').trans hrel'

theorem small_axis_rigidity_of_related {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    SmallAxisRigidity p := by
  intro N c k W b v u hn hm hk hb hw he ho
  exact (small_axis_related hp hp3 hn hm hk hb hw he ho).count

end GrossCrossings.Directional
