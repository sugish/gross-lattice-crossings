import GrossCrossings.OrderSubring

/-!
# Recovering a Hamilton subring from its integral order basis

The four integral coordinates inject by the nonzero trace determinant.
Their image is a subring. Its basis has the original real column matrix,
so in particular its integral trace Gram matrix does not change.
-/

open Matrix
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderPresentation OrderSubring
noncomputable section

variable {p : ℕ}

/-- Evaluation of a column vector with integral coordinates. -/
def evaluate (B : Matrix Four Four ℝ) : (Four → ℤ) →+ H where
  toFun n := (QuaternionAlgebra.linearEquivTuple (-1:ℝ) 0 (-1)).symm
    (B *ᵥ fun i => (n i : ℝ))
  map_zero' := by
    have hz : (fun i => (((0 : Four → ℤ) i) : ℝ)) = 0 := by ext; simp
    rw [hz,Matrix.mulVec_zero,map_zero]
    rfl
  map_add' x y := by
    have h : (fun i => ((x+y) i : ℝ)) = (fun i => (x i : ℝ)) + fun i => (y i : ℝ) := by
      ext; simp
    rw [h,Matrix.mulVec_add,map_add]
    rfl

theorem evaluate_coords (B : Matrix Four Four ℝ) (n : Four → ℤ) :
    coords (evaluate B n) = B *ᵥ (fun i => (n i : ℝ)) :=
  (Quaternion.equivTuple ℝ).apply_symm_apply _

theorem evaluate_mem (B : Matrix Four Four ℝ) (a : H) :
    a ∈ (evaluate B).range ↔ InSpan B a := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n,(evaluate_coords B n).symm⟩
  rintro ⟨n,hn⟩
  exact ⟨n,(Quaternion.equivTuple ℝ).injective ((evaluate_coords B n).trans hn)⟩

/-- The Hamilton subring generated additively by the order basis. -/
def embedded (O : IntegralOrderBasis p) : Subring H where
  toAddSubgroup := (evaluate O.B).range
  one_mem' := (evaluate_mem _ _).mpr (unit_in O.B O.first_real O.first_pure)
  mul_mem' {x y} hx hy := (evaluate_mem _ _).mpr
    (O.mul_mem x y ((evaluate_mem _ _).mp hx) ((evaluate_mem _ _).mp hy))

private theorem eval_inj (hp : 0 < p) (O : IntegralOrderBasis p) :
    Function.Injective (evaluate O.B) := by
  have hdet := discr_real p O.B O.T O.trace_eq O.discriminant
  rw [traceGram_det] at hdet
  have hB : O.B.det ≠ 0 := by
    intro h₀
    rw [h₀,mul_zero,zero_pow (by decide)] at hdet
    exact (show (p:ℝ)^2 ≠ 0 by positivity) hdet.symm
  intro n m hnm
  have hh := congrArg coords hnm
  rw [evaluate_coords,evaluate_coords] at hh
  have he := Matrix.mulVec_injective_of_det_ne_zero hB hh
  exact funext fun i => Int.cast_injective (α := ℝ) (congrFun he i)

/-- The recovered subring is free over the integers with the prescribed basis. -/
theorem subring_realization (hp : 0 < p) (O : IntegralOrderBasis p) :
    ∃ T : TraceBasis p (embedded O), basisMatrix T.basis = O.B ∧ T.T = O.T := by
  let h : (Four → ℤ) →+ embedded O :=
    (evaluate O.B).rangeRestrict
  have hi : Function.Bijective h := by
    refine ⟨fun _ _ he => eval_inj hp O (congrArg Subtype.val he),?_⟩
    rintro ⟨x,n,hn⟩
    exact ⟨n,Subtype.ext hn⟩
  let e : (Four → ℤ) ≃ₗ[ℤ] embedded O := (AddEquiv.ofBijective h hi).toIntLinearEquiv
  let b : Module.Basis Four ℤ (embedded O) := Module.Basis.ofEquivFun e.symm
  have hb : basisMatrix b = O.B := by
    have hv (j : Four) : (b j : H) = evaluate O.B (Pi.single j 1) := by
      unfold b
      rw [Module.Basis.coe_ofEquivFun]
      rfl
    ext i j
    change coords (b j : H) i = O.B i j
    rw [hv,evaluate_coords]
    have hh : (fun i : Four => (((Pi.single j 1 : Four → ℤ) i) : ℝ)) = Pi.single j 1 := by
      ext k
      simp [Pi.single_apply]
    rw [hh, Matrix.mulVec_single_one]
    rfl
  have h₁ : (b 0 : H) = 1 := by
    apply (Quaternion.equivTuple ℝ).injective
    ext i
    change basisMatrix b i 0 = coords 1 i
    rw [hb]
    exact Fin.cases O.first_real (fun j => by fin_cases j <;> exact O.first_pure _) i
  exact ⟨⟨b,h₁,O.T,by rw [hb]; exact O.trace_eq,O.discriminant⟩,hb,rfl⟩

end
end GrossCrossings.Directional.GrossBridge
