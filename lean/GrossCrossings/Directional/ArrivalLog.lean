import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries

/-!
# A logarithmic lower bound for odd squarefree reciprocal sums

Write each positive integer as `k² * (e * d)`, where `e ∈ {1,2}` and
`d` is odd and squarefree. Covering the interval by the resulting product
set suffices, since all summands are nonnegative. The cost of allowing
all squares is at most 2 and the cost of the factor at two is 3/2.
-/

namespace GrossCrossings.Directional.Arrival

open Finset

private def oddCore (Q : ℕ) : Finset ℕ :=
  (Icc 1 Q).filter (fun d => Squarefree d ∧ d.Coprime 2)

private def combine (t : ℕ × ℕ × ℕ) : ℕ := t.1 ^ 2 * (t.2.1 * t.2.2)

private theorem core_cover (Q : ℕ) :
    Icc 1 Q ⊆ ((Icc 1 Q) ×ˢ (({1,2} : Finset ℕ) ×ˢ oddCore Q)).image combine := by
  intro n hn
  obtain ⟨hn,hnQ⟩ := mem_Icc.mp hn
  obtain ⟨a,k,ha,hk,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have haQ : a ≤ Q := le_trans (Nat.le_of_dvd hn ⟨k^2,by rw [mul_comm]; exact he.symm⟩) hnQ
  have hkQ : k ≤ Q := le_trans (Nat.le_of_dvd hn ⟨k*a,by rw [← mul_assoc, ← sq]; exact he.symm⟩) hnQ
  by_cases h : 2 ∣ a
  · obtain ⟨d,rfl⟩ := h
    obtain ⟨hc,_,hd⟩ := Nat.squarefree_mul_iff.mp hs
    refine mem_image.mpr ⟨(k,2,d), mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hkQ⟩,
      mem_product.mpr ⟨by simp, mem_filter.mpr ⟨mem_Icc.mpr ?_,hd,hc.symm⟩⟩⟩,he⟩
    change 1 ≤ d ∧ d ≤ Q
    omega
  · have hc := Nat.prime_two.coprime_iff_not_dvd.mpr h
    refine mem_image.mpr ⟨(k,1,a), mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hkQ⟩,
      mem_product.mpr ⟨by simp, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,haQ⟩,hs,hc.symm⟩⟩⟩,?_⟩
    simpa only [combine,one_mul] using he

private theorem square_cost (Q : ℕ) :
    (∑ k ∈ Icc 1 Q, ((k : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have h : Icc 1 Q = Ioo 0 (Q+1) := by
    ext n
    rw [mem_Icc,mem_Ioo]
    omega
  rw [h]
  simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (Q+1)

private theorem mass_product (Q : ℕ) :
    (∑ t ∈ (Icc 1 Q) ×ˢ (({1,2} : Finset ℕ) ×ˢ oddCore Q), (combine t : ℝ)⁻¹) =
      (∑ k ∈ Icc 1 Q, ((k : ℝ) ^ 2)⁻¹) *
      ((∑ e ∈ ({1,2} : Finset ℕ), (e : ℝ)⁻¹) * ∑ d ∈ oddCore Q, (d : ℝ)⁻¹) := by
  simp only [sum_product, combine, Nat.cast_mul, Nat.cast_pow, mul_inv,
    ← mul_sum]
  simp only [← sum_mul]

/-- Uniform elementary lower bound, including the empty sum for `Q = 0`. -/
theorem log_le_squarefree_sum (Q : ℕ) :
    Real.log ((Q : ℝ) + 1) ≤
      3 * ∑ d ∈ (Icc 1 Q).filter (fun d => Squarefree d ∧ d.Coprime 2), 1 / (d : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc 1 Q, (n : ℝ)⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
        Rat.cast_natCast] using log_add_one_le_harmonic Q
    _ ≤ ∑ n ∈ ((Icc 1 Q) ×ˢ (({1,2} : Finset ℕ) ×ˢ oddCore Q)).image combine, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (core_cover Q) (by intros; positivity)
    _ ≤ ∑ t ∈ (Icc 1 Q) ×ˢ (({1,2} : Finset ℕ) ×ˢ oddCore Q), (combine t : ℝ)⁻¹ :=
      sum_image_le_of_nonneg (by intros; positivity)
    _ ≤ 2 * ((3 / 2) * ∑ d ∈ oddCore Q, (d : ℝ)⁻¹) := by
      rw [mass_product, show (∑ e ∈ ({1,2} : Finset ℕ), (e : ℝ)⁻¹) = 3 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_right (square_cost Q) (by positivity)
    _ = _ := by rw [← mul_assoc]; norm_num [oddCore, one_div]

end GrossCrossings.Directional.Arrival
