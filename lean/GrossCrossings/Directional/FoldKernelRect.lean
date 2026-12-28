import GrossCrossings.Directional.FoldKernel

/-! Rectangular version for the two orders appearing after the
common-factor decomposition. Both output axes may be permuted. -/
noncomputable section
namespace GrossCrossings.Directional.FoldKernel.Rect
open Finset

abbrev Box (p q : ℕ) := ZMod p × ZMod q
variable {p q : ℕ} [NeZero p] [NeZero q]

/-- Output permutation giving a positive additive phase multiplied by a unit. -/
def byUnit (s : (ZMod p)ˣ) : Equiv.Perm (ZMod p) where
  toFun x := -(↑s : ZMod p) * x
  invFun x := -(↑s⁻¹ : ZMod p) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

variable (σ : Equiv.Perm (ZMod p)) (τ : Equiv.Perm (ZMod q))

def kernel (x : Box p q) (y : Box q p) : ℂ :=
  ZMod.stdAddChar (-(x.1 * σ y.2)) * ZMod.stdAddChar (-(x.2 * τ y.1))

theorem kernel_unit (s : (ZMod p)ˣ) (t : (ZMod q)ˣ) (x : Box p q) (y : Box q p) :
    kernel (byUnit s) (byUnit t) x y =
      ZMod.stdAddChar ((↑s : ZMod p) * x.1*y.2) *
      ZMod.stdAddChar ((↑t : ZMod q) * x.2*y.1) := by
  simp only [kernel, byUnit, Equiv.coe_fn_mk]
  rw [show -(x.1 * (-(↑s : ZMod p)*y.2)) = (↑s : ZMod p)*x.1*y.2 by ring,
      show -(x.2 * (-(↑t : ZMod q)*y.1)) = (↑t : ZMod q)*x.2*y.1 by ring]

def transform (a : Box p q → ℂ) (y : Box q p) : ℂ :=
  ∑ x, kernel σ τ x y * a x

theorem split (a : Box p q → ℂ) (y : Box q p) :
    transform σ τ a y =
      ZMod.dft (fun u => ZMod.dft (fun v => a (u,v)) (τ y.1)) (σ y.2) := by
  simp only [transform, kernel, Fintype.sum_prod_type, ZMod.dft_apply, smul_eq_mul,
    mul_sum, mul_assoc]

private theorem permuted (f : ZMod p → ℂ) :
    (∑ x, ‖ZMod.dft f (σ x)‖^2) = (p:ℝ) * ∑ x, ‖f x‖^2 := by
  rw [← ReturnEnergy.parseval f]
  exact Equiv.sum_comp σ (fun x => ‖ZMod.dft f x‖^2)

/-- Both moduli may be composite, share factors, or equal one. -/
theorem parseval (a : Box p q → ℂ) :
    (∑ y, ‖transform σ τ a y‖^2) = ((p:ℝ)*q) * ∑ x, ‖a x‖^2 := by
  simp only [Fintype.sum_prod_type, split]
  simp_rw [permuted]
  rw [← mul_sum, sum_comm]
  simp_rw [permuted]
  rw [← mul_sum, mul_assoc]

theorem norm_eq (a : Box p q → ℂ) :
    Real.sqrt (∑ y, ‖transform σ τ a y‖^2) =
      Real.sqrt ((p:ℝ)*q) * Real.sqrt (∑ x, ‖a x‖^2) := by
  rw [parseval, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

theorem bilinear (a : Box p q → ℂ) (b : Box q p → ℂ) :
    ‖∑ y, transform σ τ a y * b y‖ ≤
      Real.sqrt ((p:ℝ)*q) * Real.sqrt (∑ x, ‖a x‖^2) * Real.sqrt (∑ y, ‖b y‖^2) := by
  rw [← norm_eq σ τ a]
  apply le_trans (norm_sum_le _ _)
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact sum_mul_sq_le_sq_mul_sq univ (fun y => ‖transform σ τ a y‖) (fun y => ‖b y‖)

variable {ι κ : Type*}

def bucket (I : Finset ι) (x : ι → Box p q) (a : ι → ℂ) (z : Box p q) : ℂ :=
  ∑ i ∈ I with x i = z, a i

def mass (I : Finset ι) (x : ι → Box p q) (A : ι → ℝ) : ℝ :=
  ∑ z, (∑ i ∈ I with x i = z, A i)^2

theorem linear_fold (I : Finset ι) (x : ι → Box p q) (a : ι → ℂ) (f : Box p q → ℂ) :
    (∑ z, f z * bucket I x a z) = ∑ i ∈ I, f (x i)*a i := by
  have h (z : Box p q) :
      f z * bucket I x a z = ∑ i ∈ I with x i = z, f (x i)*a i := by
    rw [bucket, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  simp_rw [h]
  exact sum_fiberwise _ _ _

theorem bucket_energy (I : Finset ι) (x : ι → Box p q) (a : ι → ℂ) (A : ι → ℝ)
    (ha : ∀ i ∈ I, ‖a i‖ ≤ A i) :
    (∑ z, ‖bucket I x a z‖^2) ≤ mass I x A := by
  apply sum_le_sum
  intro z _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => ha i (mem_filter.mp hi).1)

theorem fold_pair (I : Finset ι) (J : Finset κ)
    (x : ι → Box p q) (y : κ → Box q p) (a : ι → ℂ) (b : κ → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, kernel σ τ (x i) (y j) * a i * b j) =
      ∑ z, transform σ τ (bucket I x a) z * bucket J y b z := by
  rw [linear_fold]
  simp_rw [transform, linear_fold, sum_mul]
  exact sum_comm

theorem folded_bound (I : Finset ι) (J : Finset κ)
    (x : ι → Box p q) (y : κ → Box q p)
    (a : ι → ℂ) (b : κ → ℂ) (A : ι → ℝ) (B : κ → ℝ)
    (ha : ∀ i ∈ I, ‖a i‖ ≤ A i) (hb : ∀ j ∈ J, ‖b j‖ ≤ B j) :
    ‖∑ i ∈ I, ∑ j ∈ J, kernel σ τ (x i) (y j) * a i * b j‖ ≤
      Real.sqrt ((p:ℝ)*q) * Real.sqrt (mass I x A) * Real.sqrt (mass J y B) := by
  rw [fold_pair]
  apply le_trans (bilinear σ τ _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (bucket_energy I x a A ha)) (Real.sqrt_nonneg _))
    (Real.sqrt_le_sqrt (bucket_energy J y b B hb)) (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end GrossCrossings.Directional.FoldKernel.Rect
