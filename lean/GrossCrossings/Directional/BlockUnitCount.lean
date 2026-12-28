import GrossCrossings.Directional.BlockUnitMobius

/-!
# The finite unit count for an odd primitive block

This proves the rectangle estimate in §3 of prime-cap-v20, with a
uniform explicit error and no restriction on the aspect ratio.
-/

namespace GrossCrossings.Directional.BlockUnit

open GrossCrossings.Directional.ReturnArithmetic Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

variable {l r s t : ℝ} {a b u i j : ℤ} {D : ℕ}

open Classical in
/-- Count both coordinates with the specified parities in (l,r] × (s,t]. -/
def unitCount (a b u : ℤ) (D : ℕ) (e f : ℤ) (l r s t : ℝ) : ℝ :=
  ∑ x ∈ progression l r 2 e, ∑ y ∈ progression s t 2 f,
    if IsCoprime (D:ℤ) (form a b u x y) then 1 else 0

theorem unit_expansion (hD : D ≠ 0) (h : LinearTest a b u i j D) (e f : ℤ) (l r s t : ℝ) :
    unitCount a b u D e f l r s t =
      ∑ d ∈ D.divisors, (μ d:ℝ) * kernelCount a b u i j d e f l r s t := by
  classical
  unfold kernelCount unitCount
  simp_rw [mul_sum]
  rw [sum_comm (s := D.divisors)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := D.divisors)]
  apply sum_congr rfl
  intro y _
  have hh : IsCoprime (D:ℤ) (form a b u x y) ↔
      IsCoprime (D:ℤ) (pairing a b u i j x y) := h.2 x y
  simp only [hh, unit_indicator hD, mul_ite, mul_zero, mul_one]

theorem unit_count_error (hl : l ≤ r) (hs : s ≤ t)
    (hc : Primitive a b u) (hD : (D:ℤ) = minor a b u) (ho : Odd D) (e f : ℤ) :
    |unitCount a b u D e f l r s t - (r-l)*(t-s)/4 * ((D.totient:ℝ)/D)| ≤
      (#D.divisors:ℝ) * ((r-l)/2+(t-s)/2+1) := by
  obtain ⟨i, j, hu⟩ := exists_unit hc ho
  have htest (d : ℤ) (hd : d ∣ (D:ℤ)) : LinearTest a b u i j d := by
    apply linear_test (hd.trans (dvd_of_eq hD))
    rw [← hD]
    exact hu
  obtain ⟨k, hk⟩ := ho
  have ho' : Odd (D:ℤ) := ⟨k, by omega⟩
  have hD₀ : D ≠ 0 := by omega
  rw [unit_expansion hD₀ (htest D (dvd_refl _)), ← totient_ratio hD₀,
    mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ D.divisors, ((r-l)/2+(t-s)/2+1) := by
      apply sum_le_sum
      intro d hd
      have hd₀ : 0 < (d:ℤ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      have hd' : (d:ℤ) ∣ (D:ℤ) := by exact_mod_cast (Nat.mem_divisors.mp hd).1
      have hn := kernel_error hl hs hd₀ (odd_divisor ho' hd') (htest d hd') e f
      have hm : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
      rw [show (r-l)*(t-s)/4 * ((μ d:ℝ)/d) =
        (μ d:ℝ)*((r-l)*(t-s)/(4*((d:ℤ):ℝ))) by push_cast; ring,
        ← mul_sub, abs_mul]
      exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans (by rwa [one_mul])
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The scaled form used in (3). B bounds half the sum of the side
lengths of the unscaled rectangle. The implicit constant is B+1. -/
theorem scaled_unit_count_error {U B : ℝ} (hU : 1 ≤ U)
    (hl : l ≤ r) (hs : s ≤ t) (hB : (r-l)/2+(t-s)/2 ≤ B)
    (hc : Primitive a b u) (hD : (D:ℤ) = minor a b u) (ho : Odd D) (e f : ℤ) :
    |unitCount a b u D e f (U*l) (U*r) (U*s) (U*t) -
      U^2*((r-l)*(t-s))/4 * ((D.totient:ℝ)/D)| ≤
      (B+1)*U*(#D.divisors:ℝ) := by
  have hU₀ : 0 ≤ U := le_trans zero_le_one hU
  have h := unit_count_error (mul_le_mul_of_nonneg_left hl hU₀)
    (mul_le_mul_of_nonneg_left hs hU₀) hc hD ho e f
  rw [show U^2*((r-l)*(t-s)) = (U*r-U*l)*(U*t-U*s) by ring]
  refine h.trans ?_
  rw [mul_comm ((B+1)*U)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hB hU₀]

end
end GrossCrossings.Directional.BlockUnit
