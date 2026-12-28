import GrossCrossings.Directional.FoldKernel

/-! Folding arbitrary finite sets of determinant–norm labels onto the two
coordinates in (F4). The weights need not be real or have disjoint fibres. -/

noncomputable section
namespace GrossCrossings.Directional.FoldKernel
open Finset

variable {q : ℕ} [NeZero q] {ι κ : Type*}

/-- Signed folded coefficient. -/
def bucket (I : Finset ι) (x : ι → Grid q) (a : ι → ℂ) (z : Grid q) : ℂ :=
  ∑ i ∈ I with x i = z, a i

/-- Folded mass, with real weights that majorize the absolute values. -/
def mass (I : Finset ι) (x : ι → Grid q) (A : ι → ℝ) : ℝ :=
  ∑ z, (∑ i ∈ I with x i = z, A i)^2

theorem mass_nonneg (I : Finset ι) (x : ι → Grid q) (A : ι → ℝ) :
    0 ≤ mass I x A := sum_nonneg fun _ _ => sq_nonneg _

theorem linear_fold (I : Finset ι) (x : ι → Grid q) (a : ι → ℂ) (f : Grid q → ℂ) :
    (∑ z, f z * bucket I x a z) = ∑ i ∈ I, f (x i)*a i := by
  have h (z : Grid q) :
      f z * bucket I x a z = ∑ i ∈ I with x i = z, f (x i)*a i := by
    rw [bucket, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  simp_rw [h]
  exact sum_fiberwise _ _ _

theorem bucket_energy (I : Finset ι) (x : ι → Grid q) (a : ι → ℂ) (A : ι → ℝ)
    (ha : ∀ i ∈ I, ‖a i‖ ≤ A i) :
    (∑ z, ‖bucket I x a z‖^2) ≤ mass I x A := by
  apply sum_le_sum
  intro z _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => ha i (mem_filter.mp hi).1)

theorem fold_pair (s : (ZMod q)ˣ) (I : Finset ι) (J : Finset κ)
    (x : ι → Grid q) (y : κ → Grid q) (a : ι → ℂ) (b : κ → ℂ) :
    (∑ i ∈ I, ∑ j ∈ J, kernel s (x i) (y j) * a i * b j) =
      ∑ z, transform s (bucket I x a) z * bucket J y b z := by
  rw [linear_fold]
  simp_rw [transform, linear_fold, sum_mul]
  exact sum_comm

/-- Pointwise row factors can be included in a and b before applying the
bound. Only the absolute majorants appear on its right side. -/
theorem folded_bound (s : (ZMod q)ˣ) (I : Finset ι) (J : Finset κ)
    (x : ι → Grid q) (y : κ → Grid q)
    (a : ι → ℂ) (b : κ → ℂ) (A : ι → ℝ) (B : κ → ℝ)
    (ha : ∀ i ∈ I, ‖a i‖ ≤ A i) (hb : ∀ j ∈ J, ‖b j‖ ≤ B j) :
    ‖∑ i ∈ I, ∑ j ∈ J, kernel s (x i) (y j) * a i * b j‖ ≤
      (q:ℝ) * Real.sqrt (mass I x A) * Real.sqrt (mass J y B) := by
  rw [fold_pair]
  apply le_trans (bilinear s _ _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (bucket_energy I x a A ha)) (Nat.cast_nonneg _))
    (Real.sqrt_le_sqrt (bucket_energy J y b B hb)) (Real.sqrt_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

/-- The final Cauchy step over all pairs of bins. -/
theorem bins (I : Finset ι) (Z : ι → ℝ) (c : ι → ι → ℂ) (L : ℝ)
    (hL : 0 ≤ L) (hZ : ∀ i ∈ I, 0 ≤ Z i)
    (hc : ∀ i ∈ I, ∀ j ∈ I, ‖c i j‖ ≤ L * Real.sqrt (Z i) * Real.sqrt (Z j)) :
    ‖∑ i ∈ I, ∑ j ∈ I, c i j‖ ≤ L * I.card * ∑ i ∈ I, Z i := by
  have h : (∑ i ∈ I, Real.sqrt (Z i))^2 ≤ (I.card : ℝ) * ∑ i ∈ I, Z i := by
    have h₁ := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => Real.sqrt (Z i))
    have h₂ : (∑ i ∈ I, (Real.sqrt (Z i))^2) = ∑ i ∈ I, Z i :=
      sum_congr rfl fun i hi => Real.sq_sqrt (hZ i hi)
    rw [h₂] at h₁
    simpa using h₁
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, L * Real.sqrt (Z i) * Real.sqrt (Z j) := by
      exact (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans (sum_le_sum (hc i hi)))
    _ = L * (∑ i ∈ I, Real.sqrt (Z i))^2 := by
      simp_rw [← mul_sum]
      rw [← sum_mul, ← mul_sum, sq, mul_assoc]
    _ ≤ _ := by rw [mul_assoc L (I.card:ℝ)]; exact mul_le_mul_of_nonneg_left h hL

end GrossCrossings.Directional.FoldKernel
