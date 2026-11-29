import GrossCrossings.OrderGram
import GrossCrossings.Lemma52

/-! The amplification statement packaged for reduced-trace order bases. -/

namespace GrossCrossings.OrderPresentation

open Matrix GrossModel OrderGram Lemma52

/-- Basis columns of an embedded order, with 1 first, together with the
ordinary integral reduced trace data. The quaternion ring multiplication
on the real span specifies which integral lattices are orders. -/
structure IntegralOrderBasis (p : ℕ) where
  B : Matrix Four Four ℝ
  T : Matrix Four Four ℤ
  trace_eq : T.map (fun z => (z : ℝ)) = traceGram B
  first_real : B 0 0 = 1
  first_pure : ∀ i : Fin 3, B i.succ 0 = 0
  discriminant : T.det = (p : ℤ)^2
  mul_mem : ∀ a b, InSpan B a → InSpan B b → InSpan B (a*b)

noncomputable def IntegralOrderBasis.presentation {p : ℕ} (O : IntegralOrderBasis p)
    (hp : 0 < p) : Presentation p where
  B := O.B
  unit_mem := unit_in O.B O.first_real O.first_pure
  mul_mem := O.mul_mem
  discr := discr_real p O.B O.T O.trace_eq O.discriminant
  form := (integralGram O.T).toBilin'
  point := grossEquiv p hp O.B O.first_real O.first_pure
    (discr_real p O.B O.T O.trace_eq O.discriminant)
  point_zero := gross_lift_zero O.B
  pair x y := integralGram_pair O.B O.T O.trace_eq O.first_real O.first_pure x y

theorem IntegralOrderBasis.clifford_gram {p : ℕ} (O : IntegralOrderBasis p) (hp : 0 < p) :
    ∃ M : Plane.Mat, M.IsSymm ∧ (∀ i, Even (M i i)) ∧ M.det = 2*(p : ℤ) ∧
      M.adjugate = integralGram O.T := by
  obtain ⟨M,hM,he,hd,hG,_⟩ := quaternion_order_even_adjugate p hp O.B O.T
    O.trace_eq O.first_real O.first_pure O.discriminant O.mul_mem
  exact ⟨M,hM,he,hd,hG⟩

private theorem represented_coordinates {p d : ℕ} (O : IntegralOrderBasis p) (hp : 0 < p)
    (hz : ∃ z : GrossPoints O.B, Quaternion.normSq z.val = (d : ℝ)) :
    ∃ x, (O.presentation hp).form x x = (d : ℤ) := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨x,hx⟩ := (O.presentation hp).point.surjective z
  refine ⟨x, Int.cast_injective (α := ℝ) ?_⟩
  rw [(O.presentation hp).norm_cast, hx, hz]
  norm_cast

/-- Lemma 5.2 for arbitrary order bases with integral reduced trace
matrix of determinant p². The hypotheses and conclusion count actual
Gross quaternion vectors and give no coordinate equivalence as input. -/
theorem amplify_from_trace_bases {p d n₀ : ℕ} (O O' : IntegralOrderBasis p)
    (hp : p.Prime) (h100 : 100 < p) (hd : 0 < d) (hsmall : d^4 ≤ p)
    (hv : ∃ z : GrossPoints O.B, Quaternion.normSq z.val = (d : ℝ))
    (hv' : ∃ z : GrossPoints O'.B, Quaternion.normSq z.val = (d : ℝ))
    (hn₀ : n₀ ≤ 6*p) (h₀ : reps O'.B n₀ < reps O.B n₀) :
    (1/2 : ℝ) * Real.sqrt ((p : ℝ)/d) <
      ((Finset.Icc 1 (7*p)).filter (fun n => reps O'.B n < reps O.B n)).card := by
  obtain ⟨x,hx⟩ := represented_coordinates O hp.pos hv
  obtain ⟨y,hy⟩ := represented_coordinates O' hp.pos hv'
  exact amplify_order_shells (O.presentation hp.pos) (O'.presentation hp.pos)
    hp h100 hd hsmall x y hx hy hn₀ h₀

end GrossCrossings.OrderPresentation
