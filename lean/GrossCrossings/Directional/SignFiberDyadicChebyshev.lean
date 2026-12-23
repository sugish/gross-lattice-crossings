import GrossCrossings.Directional.SignFiberDyadicTilt
import GrossCrossings.Directional.SignFiberDyadicLocal

/-!
# Two blocks without Fourier inversion

Chebyshev's inequality applied to either of two nearby tilts puts at
least half of that law in a block of ten standard deviations. The block
can run beyond the support. The next step transports its mass back.
-/

namespace GrossCrossings.Directional.SignFiberDyadicChebyshev

open Finset SignFiberDyadicTilt
noncomputable section

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {a : ι → ℝ}

theorem block_mass (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (hv : ∑ i ∈ I, a i * (1 - a i) ≤ 2 * σ^2)
    (s : Finset ℕ)
    (hs : ∀ j : ℕ, j ∉ s → 2 * σ ≤ |(j:ℝ) - ∑ i ∈ I, a i|) :
    1/2 ≤ ∑ j ∈ s, law I a j := by
  let R := range (I.card + 1)
  have hsmall : (∑ j ∈ R \ s, law I a j) * (2 * σ)^2 ≤ 2 * σ^2 := by
    rw [sum_mul]
    refine le_trans ?_ ((law_variance I a).le.trans hv)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset : R \ s ⊆ R) ?_)
    · apply sum_le_sum
      intro j hj
      refine mul_le_mul_of_nonneg_left ?_ (law_nonneg ha j)
      exact sq_le_sq.mpr ((abs_of_pos (by positivity : 0 < 2*σ)).le.trans
        (hs j (mem_sdiff.mp hj).2))
    · exact fun j _ _ => mul_nonneg (law_nonneg ha j) (sq_nonneg _)
  have ht : ∑ j ∈ R \ s, law I a j ≤ 1/2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2*σ)^2)
    linarith
  have he := sum_sdiff (f := law I a) (inter_subset_left : R ∩ s ⊆ R)
  have hid : R \ (R ∩ s) = R \ s := by
    ext i
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hid] at he
  change _ + _ = ∑ j ∈ range (I.card + 1), law I a j at he
  rw [law_total] at he
  have hi : ∑ j ∈ R ∩ s, law I a j ≤ ∑ j ∈ s, law I a j :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ => law_nonneg ha j)
  linarith

theorem left {σ : ℝ} {n k : ℕ} (hk : 45*n ≤ k)
    (hn : (n:ℝ) ≤ σ) (hn' : σ ≤ 101/100 * n)
    (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1) (hσ : 0 < σ)
    (hv : ∑ i ∈ I, a i * (1 - a i) ≤ 2 * σ^2)
    (hm : |(∑ i ∈ I, a i) - (k:ℝ) + 40*σ| ≤ σ) :
    1/2 ≤ ∑ j ∈ Ico (k - 45*n) (k - 45*n + 10*n), law I a j := by
  apply block_mass ha hσ hv
  intro j hj
  rw [mem_Ico] at hj
  rcases le_or_gt (k-45*n) j with h|h
  · have h' : k ≤ j + 35*n := by omega
    have h'' : (k:ℝ) ≤ j + 35*(n:ℝ) := by exact_mod_cast h'
    exact le_trans (by linarith [(abs_le.mp hm).2]) (le_abs_self _)
  · have h' : j + 45*n < k := by omega
    have h'' : (j:ℝ) + 45*(n:ℝ) < k := by exact_mod_cast h'
    exact le_trans (by linarith [(abs_le.mp hm).1]) (neg_le_abs _)

theorem right {σ : ℝ} {n k : ℕ}
    (hn : (n:ℝ) ≤ σ) (hn' : σ ≤ 101/100 * n)
    (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1) (hσ : 0 < σ)
    (hv : ∑ i ∈ I, a i * (1 - a i) ≤ 2 * σ^2)
    (hm : |(∑ i ∈ I, a i) - (k:ℝ) - 40*σ| ≤ σ) :
    1/2 ≤ ∑ j ∈ Ico (k + 35*n) (k + 35*n + 10*n), law I a j := by
  apply block_mass ha hσ hv
  intro j hj
  rw [mem_Ico] at hj
  rcases le_or_gt (k+35*n) j with h|h
  · have h' : k + 45*n ≤ j := by omega
    have h'' : (k:ℝ) + 45*(n:ℝ) ≤ j := by exact_mod_cast h'
    exact le_trans (by linarith [(abs_le.mp hm).2]) (le_abs_self _)
  · have h'' : (j:ℝ) < k + 35*(n:ℝ) := by exact_mod_cast h
    exact le_trans (by linarith [(abs_le.mp hm).1]) (neg_le_abs _)

end
end GrossCrossings.Directional.SignFiberDyadicChebyshev
