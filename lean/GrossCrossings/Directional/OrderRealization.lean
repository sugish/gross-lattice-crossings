import GrossCrossings.Directional.GrossBridge
import GrossCrossings.Directional.OrderProducts
import GrossCrossings.Directional.OrderTrace
import GrossCrossings.Directional.QuaternionTriple

/-! Realization of the adjugate lattice for every admissible polar matrix. -/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderPresentation OrderGram

/-- The integral span has unit, is closed under multiplication, and has
trace determinant p². This construction does not require p to be prime. -/
theorem realize {p : ℕ} {M : Mat} (hp : 0 < p) (hm : Admissible p M) :
    ∃ O : IntegralOrderBasis p, integralGram O.T = M.adjugate := by
  obtain ⟨k,a,b,c,x,y,rfl⟩ := hm.2.1
  obtain ⟨h22,h00⟩ := positive_corner hp hm
  have hd := hm.1
  have hpos : 0 < (polar k a b c x y).det := by omega
  obtain ⟨u,v,w,hu,hv,hw,huu,hvv,hww,huv,hvw,hwu⟩ := quaternion_triple h22 h00 hpos
  obtain ⟨T,hT,hdT,hG⟩ := order_trace hd hu hv hw huu hvv hww huv hvw hwu
  let f := generators (polar k a b c x y) u v w
  have hprod : ∀ i j, InSpan (columns f) (f i * f j) :=
    order_products (k := k) (a := a) (b := b) (c := c) (x := x) (y := y)
      hu hv hw huu hvv hww huv hvw hwu
  refine ⟨⟨columns f,T,hT,rfl,?_,hdT,inSpan_mul_of_table f hprod⟩,hG⟩
  intro i
  fin_cases i <;> rfl

end GrossCrossings.Directional.GrossBridge
