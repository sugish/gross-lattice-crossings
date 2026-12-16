import GrossCrossings.Directional.OrderColumns
import GrossCrossings.Directional.OrderClosure

/-!
# The integral multiplication table of the four order generators

The same two identities, applied cyclically, handle the six products
of distinct noncentral generators. We do not assume that the integral
span is an order.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel Matrix

private noncomputable def halfColumn (y : ℤ) (u : H) : H :=
  (1/2 : ℝ) • ((↑(y : ℝ) : H) + u)

private theorem column_square {y c k : ℤ} {u : H} (hu : u.re = 0)
    (hn : Quaternion.normSq u = (2*(c:ℝ))*(2*k)-y*y) :
    halfColumn y u * halfColumn y u =
      (-(c*k)) • (1 : H) + y • halfColumn y u := by
  simp [Quaternion.normSq_def',hu] at hn
  apply Quaternion.ext <;>
    simp [halfColumn, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, hu, smul_eq_mul] <;>
    linarith only [hn]

set_option maxHeartbeats 900000 in
private theorem column_pair {y x b k : ℤ} {u v w : H}
    (hu : u.re = 0) (hv : v.re = 0) (hw : w.re = 0)
    (h : u*v = (↑(2*(b:ℝ)*k-x*y) : H) +
      (x : ℝ) • u + (y : ℝ) • v + (2*(k:ℝ)) • w) :
    halfColumn y u * halfColumn x v =
      (-(x*y)) • (1 : H) + x • halfColumn y u + y • halfColumn x v + k • halfColumn b w ∧
    halfColumn x v * halfColumn y u =
      (b*k) • (1 : H) + (-k) • halfColumn b w := by
  have h0 := congrArg (fun z : H => z.re) h
  have h1 := congrArg (fun z : H => z.imI) h
  have h2 := congrArg (fun z : H => z.imJ) h
  have h3 := congrArg (fun z : H => z.imK) h
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    hu, hv, hw, smul_eq_mul] at h0 h1 h2 h3
  constructor <;> apply Quaternion.ext <;>
    simp [halfColumn, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, hu, hv, hw, smul_eq_mul] <;>
    linarith only [h0,h1,h2,h3]

set_option maxHeartbeats 1700000 in
private theorem products_of_relations {k a b c x y : ℤ} {U V W : H}
    (huu : U*U = (-(c*k)) • (1 : H) + y • U)
    (hvv : V*V = (-(a*k)) • (1 : H) + x • V)
    (hww : W*W = (-(a*c)) • (1 : H) + b • W)
    (huv : U*V = (-(x*y)) • (1 : H) + x • U + y • V + k • W ∧
      V*U = (b*k) • (1 : H) + (-k) • W)
    (hvw : V*W = (-(b*x)) • (1 : H) + b • V + x • W + a • U ∧
      W*V = (y*a) • (1 : H) + (-a) • U)
    (hwu : W*U = (-(y*b)) • (1 : H) + y • W + b • U + c • V ∧
      U*W = (x*c) • (1 : H) + (-c) • V) :
    let f : Four → H := ![1,U,V,W]
    ∀ i j, InSpan (columns f) (f i * f j) := by
  have cert (z0 z1 z2 z3 : ℤ) :
      InSpan (columns ![1,U,V,W]) (z0 • (1:H) + z1 • U + z2 • V + z3 • W) :=
    inSpan_four ![1,U,V,W] z0 z1 z2 z3
  have h0 : InSpan (columns ![1,U,V,W]) 1 := by simpa using cert 1 0 0 0
  have h1 : InSpan (columns ![1,U,V,W]) U := by simpa using cert 0 1 0 0
  have h2 : InSpan (columns ![1,U,V,W]) V := by simpa using cert 0 0 1 0
  have h3 : InSpan (columns ![1,U,V,W]) W := by simpa using cert 0 0 0 1
  dsimp only
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [huu,hvv,hww,huv.1,huv.2,hvw.1,hvw.2,hwu.1,hwu.2]
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h1
  · simpa using cert (-(c*k)) y 0 0
  · simpa using cert (-(x*y)) x y k
  · simpa using cert (x*c) 0 (-c) 0
  · exact h2
  · simpa using cert (b*k) 0 0 (-k)
  · simpa using cert (-(a*k)) 0 x 0
  · simpa [add_comm, add_assoc, add_left_comm] using cert (-(b*x)) a b x
  · exact h3
  · simpa [add_comm, add_assoc, add_left_comm] using cert (-(y*b)) b c y
  · simpa using cert (y*a) (-a) 0 0
  · simpa using cert (-(a*c)) 0 0 b

/-- All sixteen products belong to the integral span of the four generators. -/
theorem order_products {k a b c x y : ℤ} {u v w : H} :
    let M := polar k a b c x y
    let G := M.adjugate
    u.re = 0 → v.re = 0 → w.re = 0 →
    Quaternion.normSq u = (G 0 0 : ℝ) →
    Quaternion.normSq v = (G 1 1 : ℝ) →
    Quaternion.normSq w = (G 2 2 : ℝ) →
    u*v = (↑(-(G 0 1 : ℝ)) : H) +
      (M 2 0 : ℝ) • u + (M 2 1 : ℝ) • v + (M 2 2 : ℝ) • w →
    v*w = (↑(-(G 1 2 : ℝ)) : H) +
      (M 0 0 : ℝ) • u + (M 0 1 : ℝ) • v + (M 0 2 : ℝ) • w →
    w*u = (↑(-(G 2 0 : ℝ)) : H) +
      (M 1 0 : ℝ) • u + (M 1 1 : ℝ) • v + (M 1 2 : ℝ) • w →
    ∀ i j, InSpan (columns (generators M u v w))
      (generators M u v w i * generators M u v w j) := by
  intro M G hu hv hw huu hvv hww huv hvw hwu
  simp only [M,G,polar,Matrix.adjugate_fin_three,Matrix.cons_val,Matrix.of_apply,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat] at huu hvv hww huv hvw hwu
  refine products_of_relations (k := k) (a := a) (b := b) (c := c) (x := x) (y := y)
    (U := halfColumn y u) (V := halfColumn x v) (W := halfColumn b w)
    (column_square hu huu) (column_square hv hvv) (column_square hw hww)
    (column_pair hu hv hw ?_) (column_pair hv hw hu ?_) (column_pair hw hu hv ?_)
  · rw [huv, show -(-((b:ℝ)*(2*k))+x*y) = 2*b*k-x*y by ring]
  · rw [hvw, show -(-((2:ℝ)*a*y)+x*b) = 2*y*a-b*x by ring]
    ac_rfl
  · rw [hwu, show -((b:ℝ)*y-2*c*x) = 2*x*c-y*b by ring]
    ac_rfl

end GrossCrossings.Directional.GrossBridge
