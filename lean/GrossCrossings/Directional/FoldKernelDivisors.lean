import GrossCrossings.Directional.FoldKernelMass

/-! The cost of keeping all pairs with a common divisor, after the
folding estimate. Each label is charged at most its own divisor count. -/
noncomputable section
namespace GrossCrossings.Directional.FoldKernel
open Finset

variable {q : ℕ} [NeZero q] {ι κ : Type*}

theorem divisor_squares (S : Finset ι) (Q : Finset ℕ) (D : ι → ℕ)
    (A : ι → ℝ) (M : ℕ)
    (hA : ∀ i ∈ S, 0 ≤ A i)
    (hM : ∀ i ∈ S, (Q.filter fun r => r ∣ D i).card ≤ M) :
    (∑ r ∈ Q, (∑ i ∈ S with r ∣ D i, A i)^2) ≤ (M : ℝ) * (∑ i ∈ S, A i)^2 := by
  have h : (∑ r ∈ Q, ∑ i ∈ S with r ∣ D i, A i) ≤ (M : ℝ) * ∑ i ∈ S, A i := by
    simp_rw [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM i hi)) (hA i hi)
  calc
    _ ≤ ∑ r ∈ Q, (∑ i ∈ S with r ∣ D i, A i)*(∑ i ∈ S, A i) := by
      refine sum_le_sum fun r _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun i hi _ => hA i hi)) (sum_nonneg fun i hi => hA i (mem_filter.mp hi).1)
    _ ≤ _ := by
      rw [← sum_mul, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (sum_nonneg hA)

theorem divisor_mass (I : Finset ι) (Q : Finset ℕ) (D : ι → ℕ)
    (x : ι → Grid q) (A : ι → ℝ) (M : ℕ)
    (hA : ∀ i ∈ I, 0 ≤ A i)
    (hM : ∀ i ∈ I, (Q.filter fun r => r ∣ D i).card ≤ M) :
    (∑ r ∈ Q, mass (I.filter fun i => r ∣ D i) x A) ≤ (M : ℝ) * mass I x A := by
  unfold mass
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun z _ => ?_
  have he (r : ℕ) : ((I.filter fun i => r ∣ D i).filter fun i => x i = z) =
      ((I.filter fun i => x i = z).filter fun i => r ∣ D i) := by
    ext
    simp [and_comm, and_left_comm]
  simp_rw [he]
  exact divisor_squares _ Q D A M
    (fun i hi => hA i (mem_filter.mp hi).1) (fun i hi => hM i (mem_filter.mp hi).1)

/-- Combine the single bin-pair estimate and the common-divisor count.
The entries c may already include coefficients of absolute value at most
one, such as the Möbius weights. -/
theorem aggregate (S : Finset κ) (I : κ → Finset ι) (Q : Finset ℕ) (D : ι → ℕ)
    (x : ι → Grid q) (A : ι → ℝ) (M : ℕ) (L : ℝ) (c : ℕ → κ → κ → ℂ)
    (hL : 0 ≤ L) (hA : ∀ b ∈ S, ∀ i ∈ I b, 0 ≤ A i)
    (hM : ∀ b ∈ S, ∀ i ∈ I b, (Q.filter fun r => r ∣ D i).card ≤ M)
    (hc : ∀ r ∈ Q, ∀ b ∈ S, ∀ b' ∈ S, ‖c r b b'‖ ≤
      L * Real.sqrt (mass ((I b).filter fun i => r ∣ D i) x A) *
        Real.sqrt (mass ((I b').filter fun i => r ∣ D i) x A)) :
    ‖∑ r ∈ Q, ∑ b ∈ S, ∑ b' ∈ S, c r b b'‖ ≤
      L * S.card * M * ∑ b ∈ S, mass (I b) x A := by
  calc
    _ ≤ ∑ r ∈ Q, L * S.card * ∑ b ∈ S, mass ((I b).filter fun i => r ∣ D i) x A :=
      (norm_sum_le _ _).trans (sum_le_sum fun r hr =>
        bins S _ (c r) L hL (fun _ _ => mass_nonneg _ _ _) (hc r hr))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, mul_assoc (L * S.card)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (Nat.cast_nonneg _))
      rw [mul_sum]
      exact sum_le_sum fun b hb => divisor_mass _ Q D x A M (hA b hb) (hM b hb)

end GrossCrossings.Directional.FoldKernel
