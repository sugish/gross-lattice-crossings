import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Completing a primitive integer column to an oriented lattice basis

An integral linear functional taking value one on a column splits
the lattice into that column and the kernel. The kernel is free over
the integers. A sign on a second column corrects the determinant.
-/

namespace GrossCrossings.Directional.HaarCompletion

open Module Matrix
open scoped MatrixGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A split integer column is a member of an integral basis. -/
theorem exists_basis (j : ι) (v : ι → ℤ) (l : (ι → ℤ) →ₗ[ℤ] ℤ) (hv : l v = 1) :
    ∃ b : Basis ι ℤ (ι → ℤ), b j = v := by
  let f : (ℤ × LinearMap.ker l) →ₗ[ℤ] (ι → ℤ) :=
    ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight v).coprod (LinearMap.ker l).subtype
  have hleft (p : ℤ × LinearMap.ker l) : l (f p) = p.1 := by
    change l (p.1 • v + (p.2 : ι → ℤ)) = p.1
    rw [map_add, map_smul, hv, smul_eq_mul, mul_one, LinearMap.mem_ker.mp p.2.property,
      add_zero]
  have hbij : Function.Bijective f := by
    constructor
    · intro p q hpq
      have he : p.1 = q.1 := by rw [← hleft p, ← hleft q, hpq]
      refine Prod.ext he (Subtype.ext ?_)
      change p.1 • v + (p.2 : ι → ℤ) = q.1 • v + (q.2 : ι → ℤ) at hpq
      rw [he] at hpq
      exact add_left_cancel hpq
    · intro x
      have hm : x - l x • v ∈ LinearMap.ker l := by
        rw [LinearMap.mem_ker, map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]
      refine ⟨(l x,⟨_,hm⟩),?_⟩
      change l x • v + (x - l x • v) = x
      exact add_sub_cancel _ _
  let u := LinearEquiv.ofBijective f hbij
  let a := (Basis.singleton Unit ℤ).prod (Free.chooseBasis ℤ (LinearMap.ker l))
  let b := a.map u
  let i : Unit ⊕ Free.ChooseBasisIndex ℤ (LinearMap.ker l) := Sum.inl ()
  have hi : b i = v := by
    rw [show b = a.map u from rfl, Basis.map_apply]
    have h : a i = (1,0) := by
      apply Prod.ext
      · exact (Basis.prod_apply_inl_fst _ _ ()).trans (Basis.singleton_apply _ _ _)
      · exact Basis.prod_apply_inl_snd _ _ ()
    rw [h]
    change (1:ℤ) • v + 0 = v
    rw [one_smul, add_zero]
  let e := b.indexEquiv (Pi.basisFun ℤ ι)
  let d := e.trans (Equiv.swap (e i) j)
  have hd : d i = j := Equiv.swap_apply_left _ _
  refine ⟨b.reindex d, ?_⟩
  rw [Basis.reindex_apply, d.symm_apply_eq.mpr hd.symm, hi]

/-- Prescribe column j and use any different column k for the sign. -/
theorem exists_column (j k : ι) (hjk : j ≠ k) (v : ι → ℤ)
    (hv : ∃ w : ι → ℤ, ∑ i, w i * v i = 1) :
    ∃ A : Matrix.SpecialLinearGroup ι ℤ, ∀ i, A i j = v i := by
  obtain ⟨w,hw⟩ := hv
  obtain ⟨b,hb⟩ := exists_basis j v (dotProductBilin ℤ ℤ w) hw
  let B := (Pi.basisFun ℤ ι).toMatrix b
  have hu : IsUnit B.det := (Pi.basisFun ℤ ι).isUnit_det b
  let d := fun i => if i = k then B.det else 1
  have hd : (∏ i, d i) = B.det := by simp [d]
  have he : (B * diagonal d).det = 1 := by
    rw [det_mul, det_diagonal, hd]
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
  refine ⟨⟨B * diagonal d,he⟩, fun i => ?_⟩
  change (B * diagonal d) i j = v i
  rw [Matrix.mul_diagonal, show d j = 1 from if_neg hjk, mul_one]
  unfold B
  rw [Basis.toMatrix_apply, Pi.basisFun_repr, hb]

/-- For n ≥ 2, every primitive vector occurs as the first column of an
integral determinant-one matrix. -/
theorem exists_first {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ)
    (hv : ∃ w : Fin n → ℤ, ∑ i, w i * v i = 1) :
    ∃ A : SL(n, ℤ), ∀ i, A i ⟨0, by omega⟩ = v i :=
  exists_column ⟨0,by omega⟩ ⟨1,by omega⟩
    (fun h => Nat.zero_ne_one (congrArg Fin.val h)) v hv

end GrossCrossings.Directional.HaarCompletion
