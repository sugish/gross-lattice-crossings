import GrossCrossings.AdjugateReconstruction
import GrossCrossings.GrossModel

/-! From an embedded order with integral reduced trace matrix to a ternary
even-adjugate presentation of its Gross norm. -/

namespace GrossCrossings.OrderGram

open Matrix GrossCrossings.GrossModel GrossCrossings.Plane

noncomputable section

/-- Doubling the three pure projections of the order basis (its first
vector is 1) gives the three columns of the Gross basis. -/
def projected (B : Matrix Four Four ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ) • B.submatrix Fin.succ Fin.succ

/-- Integral Gross Gram entries in the order's positive trace matrix. -/
def integralGram (T : Matrix Four Four ℤ) : Mat := fun i j =>
  2 * T i.succ j.succ - T 0 i.succ * T 0 j.succ

private def extendVec (x : Vec) : Four → ℤ := Fin.cons 0 x

/-- Order element with first integer coordinate zero. Its Gross projection
only depends on the other three coordinates. -/
def liftVec (B : Matrix Four Four ℝ) (x : Vec) : H :=
  let v := B *ᵥ fun i => (extendVec x i : ℝ)
  ⟨v 0, v 1, v 2, v 3⟩

theorem lift_in (B : Matrix Four Four ℝ) (x : Vec) : InSpan B (liftVec B x) := by
  refine ⟨extendVec x, ?_⟩
  exact ((Quaternion.equivTuple ℝ).apply_symm_apply _).symm

private theorem pure_coords (B : Matrix Four Four ℝ) (x : Vec) :
    projected B *ᵥ (fun i => (x i : ℝ)) =
      ![(gross (liftVec B x)).imI, (gross (liftVec B x)).imJ, (gross (liftVec B x)).imK] := by
  simp only [gross, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ext i
  fin_cases i <;>
    simp [projected, Matrix.mulVec, dotProduct, Matrix.submatrix, Fin.sum_univ_succ,
      liftVec, extendVec, Fin.cons] <;> ring

private theorem gram_eval (B : Matrix Four Four ℝ) (x y : Vec) :
    ((projected B).transpose * projected B).toBilin' (fun i => (x i : ℝ))
        (fun i => (y i : ℝ)) =
      (gross (liftVec B x) * star (gross (liftVec B y))).re := by
  rw [Matrix.toBilin'_apply', ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    pure_coords, pure_coords]
  simp [dotProduct, Fin.sum_univ_succ, gross, Quaternion.re_mul]
  ring

private theorem integralGram_cast (B : Matrix Four Four ℝ) (T : Matrix Four Four ℤ)
    (hT : T.map (fun z => (z : ℝ)) = traceGram B)
    (h0 : B 0 0 = 1) (hrest : ∀ i : Fin 3, B i.succ 0 = 0) :
    (integralGram T).map (fun z => (z : ℝ)) = (projected B).transpose * projected B := by
  have ht (i j : Four) : (T i j : ℝ) = traceGram B i j :=
    congrArg (fun N : Matrix Four Four ℝ => N i j) hT
  ext i j
  simp [integralGram, projected, traceGram, Matrix.mul_apply, Matrix.submatrix,
    Fin.sum_univ_succ, ht, h0, hrest]
  ring

private theorem intForm_cast (G : Mat) (x y : Vec) :
    (G.toBilin' x y : ℝ) =
      (G.map (fun z => (z : ℝ))).toBilin' (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := by
  simp [Matrix.toBilin'_apply]

private theorem pure_coords_of_witness (B : Matrix Four Four ℝ)
    (hrest : ∀ i : Fin 3, B i.succ 0 = 0) (a : H) (n : Four → ℤ)
    (hn : B *ᵥ (fun j => (n j : ℝ)) = coords a) :
    projected B *ᵥ (fun j : Fin 3 => (n j.succ : ℝ)) =
      ![(gross a).imI, (gross a).imJ, (gross a).imK] := by
  ext i
  have h := congrFun hn i.succ
  fin_cases i <;> simp [projected, Matrix.mulVec, dotProduct, Matrix.submatrix,
    Fin.sum_univ_succ, coords, gross, show B 1 0 = 0 from hrest 0,
    show B 2 0 = 0 from hrest 1, show B 3 0 = 0 from hrest 2] at h ⊢ <;> linarith

/-- Integer coordinates are in bijection with the full Gross image of the
order, so multiplicities in the matrix model count quaternion vectors. -/
noncomputable def grossEquiv (p : ℕ) (hp : 0 < p) (B : Matrix Four Four ℝ)
    (h0 : B 0 0 = 1) (hrest : ∀ i : Fin 3, B i.succ 0 = 0)
    (hd : (traceGram B).det = (p : ℝ)^2) :
    Vec ≃ {z : H // ∃ a, InSpan B a ∧ gross a = z} :=
  Equiv.ofBijective (fun x => ⟨gross (liftVec B x), liftVec B x, lift_in B x, rfl⟩) (by
    constructor
    · intro x y hxy
      have hD : (projected B).det ≠ 0 := by
        intro hz
        have h := grossGram_det p B h0 hrest hd
        change ((projected B).transpose * projected B).det = 4 * (p : ℝ)^2 at h
        rw [Matrix.det_mul, Matrix.det_transpose, hz] at h
        have hp' : (0 : ℝ) < p := by exact_mod_cast hp
        nlinarith
      have hvec : gross (liftVec B x) = gross (liftVec B y) := congrArg Subtype.val hxy
      have heq : projected B *ᵥ (fun i => (x i : ℝ)) =
          projected B *ᵥ (fun i => (y i : ℝ)) := by rw [pure_coords, pure_coords, hvec]
      have hi := Matrix.mulVec_injective_of_det_ne_zero hD heq
      ext i
      exact Int.cast_injective (α := ℝ) (congrFun hi i)
    · rintro ⟨z, a, ⟨n, hn⟩, hza⟩
      refine ⟨fun i => n i.succ, Subtype.ext ?_⟩
      change gross (liftVec B (fun i => n i.succ)) = z
      rw [← hza]
      have h := (pure_coords B (fun i => n i.succ)).symm.trans
        (pure_coords_of_witness B hrest a n hn)
      apply Quaternion.ext
      · simp [gross]
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2)

@[simp] theorem grossEquiv_apply (p : ℕ) (hp : 0 < p) (B : Matrix Four Four ℝ)
    (h0 : B 0 0 = 1) (hrest : ∀ i : Fin 3, B i.succ 0 = 0)
    (hd : (traceGram B).det = (p : ℝ)^2) (x : Vec) :
    (grossEquiv p hp B h0 hrest hd x).val = gross (liftVec B x) := rfl

@[simp] theorem gross_lift_zero (B : Matrix Four Four ℝ) : gross (liftVec B 0) = 0 := by
  have hzInt : extendVec (0 : Vec) = 0 := by
    funext i
    exact Fin.cases (by rfl) (fun _ => by rfl) i
  have hz : (fun i => (extendVec (0 : Vec) i : ℝ)) = 0 := by
    funext i
    rw [hzInt]
    exact Int.cast_zero
  have hl : liftVec B 0 = 0 := by
    unfold liftVec
    rw [hz, Matrix.mulVec_zero]
    rfl
  rw [hl, gross, star_zero, sub_zero]

theorem unit_in (B : Matrix Four Four ℝ) (h0 : B 0 0 = 1)
    (hrest : ∀ i : Fin 3, B i.succ 0 = 0) : InSpan B 1 := by
  refine ⟨![1,0,0,0], ?_⟩
  have hcol (j : Four) : B j 0 = coords (1 : H) j := by
    fin_cases j
    · exact h0
    · exact hrest 0
    · exact hrest 1
    · exact hrest 2
  ext i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using hcol i

theorem discr_real (p : ℕ) (B : Matrix Four Four ℝ) (T : Matrix Four Four ℤ)
    (hT : T.map (fun z => (z : ℝ)) = traceGram B) (hd : T.det = (p : ℤ)^2) :
    (traceGram B).det = (p : ℝ)^2 := by
  rw [← hT, ← Int.cast_det, hd]
  norm_cast

theorem integralGram_pair (B : Matrix Four Four ℝ) (T : Matrix Four Four ℤ)
    (hT : T.map (fun z => (z : ℝ)) = traceGram B)
    (h0 : B 0 0 = 1) (hrest : ∀ i : Fin 3, B i.succ 0 = 0) (x y : Vec) :
    ((integralGram T).toBilin' x y : ℝ) =
      (gross (liftVec B x) * star (gross (liftVec B y))).re := by
  rw [intForm_cast, integralGram_cast B T hT h0 hrest, gram_eval]

/-- Given a Hamilton order basis starting with 1, its integral reduced
trace matrix of determinant p², and closure under multiplication, the Gross
Gram matrix really is the adjugate of an integral even-diagonal matrix.
The final equality identifies every resulting scalar product with the
scalar product of the corresponding Gross vectors in Hamilton's algebra. -/
theorem quaternion_order_even_adjugate (p : ℕ) (hp : 0 < p)
    (B : Matrix Four Four ℝ) (T : Matrix Four Four ℤ)
    (hT : T.map (fun z => (z : ℝ)) = traceGram B)
    (h0 : B 0 0 = 1) (hrest : ∀ i : Fin 3, B i.succ 0 = 0)
    (hd : T.det = (p : ℤ)^2)
    (hmul : ∀ a b, InSpan B a → InSpan B b → InSpan B (a*b)) :
    ∃ M : Mat, M.IsSymm ∧ (∀ i, Even (M i i)) ∧ M.det = 2*(p : ℤ) ∧
      M.adjugate = integralGram T ∧
      ∀ x y : Vec, (M.adjugate.toBilin' x y : ℝ) =
        (gross (liftVec B x) * star (gross (liftVec B y))).re := by
  have hd' := discr_real p B T hT hd
  have hG := integralGram_cast B T hT h0 hrest
  have heval (x y : Vec) : ((integralGram T).toBilin' x y : ℝ) =
      (gross (liftVec B x) * star (gross (liftVec B y))).re := by
    exact integralGram_pair B T hT h0 hrest x y
  have hsym : (integralGram T).IsSymm := by
    ext i j
    apply Int.cast_injective (α := ℝ)
    have hi := congrArg (fun N : Matrix (Fin 3) (Fin 3) ℝ => N j i) hG
    have hj := congrArg (fun N : Matrix (Fin 3) (Fin 3) ℝ => N i j) hG
    exact hi.trans (((Matrix.isSymm_transpose_mul_self _).apply i j).trans hj.symm)
  have hdet : (integralGram T).det = 4*(p : ℤ)^2 := by
    exact_mod_cast (Int.cast_det (R := ℝ) (integralGram T)).trans <|
      (congrArg Matrix.det hG).trans (grossGram_det p B h0 hrest hd')
  have hplanes (x y : Vec) : 4*(p : ℤ) ∣
      (integralGram T).toBilin' x x * (integralGram T).toBilin' y y -
        ((integralGram T).toBilin' x y)^2 := by
    obtain ⟨k,hk⟩ := area_multiple p B hd' (unit_in B h0 hrest) hmul (lift_in B x) (lift_in B y)
    refine ⟨k, ?_⟩
    unfold areaSq at hk
    rw [Quaternion.normSq_def, Quaternion.normSq_def, ← heval, ← heval, ← heval] at hk
    exact_mod_cast hk
  obtain ⟨M,hM,hev,hdM,hGM⟩ := Reconstruction.exists_even_adjugate
    (integralGram T) p (by exact_mod_cast hp) hsym hdet hplanes
  exact ⟨M,hM,hev,hdM,hGM,fun x y => hGM ▸ heval x y⟩

end
end GrossCrossings.OrderGram
