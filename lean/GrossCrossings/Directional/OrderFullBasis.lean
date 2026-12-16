import GrossCrossings.Directional.GrossRationalRank
import GrossCrossings.Directional.OrderMaximal
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Full integral bases in a common rational algebra

Extending scalars identifies the ranks, clearing denominators gives
a nonsingular real basis, and the positive definite trace form has
integral entries. No comparison of discriminants is used here.
-/

namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderGram OrderSubring Matrix Module

variable {p : ℕ} {S T : Subring H}

/-- Extending the scalars of a finite free subring to its rational
span preserves its rank. -/
theorem finrank_subring_adjoin {T : Subring H} [Module.Finite ℤ T] [Free ℤ T] :
    finrank ℤ T = finrank ℚ (Algebra.adjoin ℚ (T : Set H)) := by
  let A := Algebra.adjoin ℚ (T : Set H)
  let f : T →ₗ[ℤ] A :=
    (Subring.inclusion (show T ≤ A.toSubring
      from fun _ hx => Algebra.subset_adjoin hx)).toAddMonoidHom.toIntLinearMap
  let b := finBasis ℤ T
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : A => (z : H)) h)
  have hl : LinearIndependent ℚ (f ∘ b) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      (b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hi))
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range (f ∘ b)) := by
    let K := Submodule.span ℚ (Set.range (f ∘ b))
    have hm (x : T) : f x ∈ K := by
      rw [← b.sum_repr x, map_sum]
      refine K.sum_mem fun i _ => ?_
      rw [map_zsmul]
      exact K.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨i,rfl⟩) _
    intro x _
    obtain ⟨n,hn,hx⟩ := rational_mem_iff.mp x.property
    have he : (n : ℚ) • x = f ⟨n • x.val, hx⟩ := by
      rw [Nat.cast_smul_eq_nsmul]
      rfl
    exact (K.smul_mem_iff (show (n : ℚ) ≠ 0 by exact_mod_cast hn.ne')).mp
      (he.symm ▸ hm _)
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hl hs)).trans
    (Fintype.card_fin _) |>.symm

/-- Rational spanning by T suffices to transfer real nonsingularity
from a reference order. Clear the four denominators separately. -/
theorem full_basis_det_ne_zero (hp : 0 < p) (O : TraceBasis p S)
    (hA : Algebra.adjoin ℚ (S : Set H) ≤ Algebra.adjoin ℚ (T : Set H))
    (b : Module.Basis Four ℤ T) : (basisMatrix b).det ≠ 0 := by
  choose n hn hv using fun i =>
    rational_mem_iff.mp (hA (Algebra.subset_adjoin (O.basis i).property))
  obtain ⟨N,hN⟩ := columns_factor (basisMatrix b)
    (fun i => n i • (O.basis i : H))
    (fun i => (inSpan_basisMatrix_iff b _).mpr (hv i))
  have hm : columns (fun i => n i • (O.basis i : H)) =
      basisMatrix O.basis * Matrix.diagonal (fun i => (n i : ℝ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    let F : H →ₗ[ℝ] (Four → ℝ) :=
      (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).toLinearMap
    change F (n j • (O.basis j : H)) i = F (O.basis j : H) i * (n j : ℝ)
    rw [map_nsmul]
    simp [mul_comm]
  have hpos : (basisMatrix O.basis).det ≠ 0 := by
    have hD := discr_real p _ _ O.trace_eq O.discriminant
    intro h
    rw [traceGram_det, h, mul_zero, zero_pow (by decide : 2 ≠ 0)] at hD
    exact (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne')) hD.symm
  rw [hm] at hN
  have he := congrArg Matrix.det hN
  rw [det_mul, det_mul, det_diagonal] at he
  intro hz
  rw [hz,zero_mul] at he
  exact (mul_ne_zero hpos (Finset.prod_ne_zero_iff.mpr fun i _ =>
    Nat.cast_ne_zero.mpr (hn i).ne')) he

/-- The trace Gram matrix is positive definite over the reals. -/
theorem full_basis_posDef (hp : 0 < p) (O : TraceBasis p S)
    (hA : Algebra.adjoin ℚ (S : Set H) ≤ Algebra.adjoin ℚ (T : Set H))
    (b : Module.Basis Four ℤ T) :
    (traceGram (basisMatrix b)).PosDef := by
  have hu : IsUnit (basisMatrix b) := (isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (full_basis_det_ne_zero hp O hA b))
  have hd := Matrix.PosDef.conjTranspose_mul_self (basisMatrix b)
    (Matrix.mulVec_injective_of_isUnit hu)
  simpa [traceGram] using hd.smul (show (0 : ℝ) < 2 by norm_num)

/-- Any order spanning the same rational algebra admits an integral
basis starting with one and has positive integral trace determinant.
This step does not use maximality of either order. -/
theorem full_basis [Module.Finite ℤ T] (hp : 0 < p) (O : TraceBasis p S)
    (hA : Algebra.adjoin ℚ (S : Set H) = Algebra.adjoin ℚ (T : Set H)) :
    ∃ (b : Module.Basis Four ℤ T) (D : Matrix Four Four ℤ),
      (b 0 : H) = 1 ∧ D.map (fun z => (z : ℝ)) = traceGram (basisMatrix b) ∧
      0 < D.det := by
  let F := (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).toLinearMap.restrictScalars ℤ
  let f := F.comp T.subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective f :=
    (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).injective.comp
      (show Function.Injective (fun t : T => (t : H)) from Subtype.val_injective)
  let : Module.IsTorsionFree ℤ T := hi.moduleIsTorsionFree f (fun r x => f.map_smul r x)
  let : Module.Free ℤ T := inferInstance
  have ht : finrank ℤ T = 4 := by
    rw [finrank_subring_adjoin, ← hA, rational_finrank O]
  obtain ⟨b,hb⟩ := unit_basis (finBasisOfFinrankEq ℤ T ht)
  obtain ⟨D,hD⟩ := trace_matrix_integral b (full_basis_det_ne_zero hp O hA.le b)
  refine ⟨b,D,hb,hD,?_⟩
  have hd := (full_basis_posDef hp O hA.le b).det_pos
  rw [← hD, ← Int.cast_det] at hd
  exact_mod_cast hd

end GrossCrossings.Directional.GrossBridge
