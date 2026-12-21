import GrossTail24

/-!
# The exponential kernel for characters of level 24

The eight units give a product of three binomials. For a nonprincipal
character at least one binomial has the minus sign, by orthogonality
at z = 1. This factor offsets the denominator on the positive real ray.
-/

noncomputable section
namespace Kernel24

open GrossTail24 Finset

def kernel (χ : Char24) (t : ℝ) : ℂ :=
  (∑ n ∈ range 24, χ (n : ℕ) * (Real.exp (-t) : ℂ)^n) /
    (1 - (Real.exp (-t) : ℂ)^24)

private def units24 : Finset ℕ := {1,5,7,11,13,17,19,23}

/-- Factorization of one complete period. -/
theorem factorization (χ : Char24) (z : ℂ) :
    (∑ n ∈ range 24, χ (n : ℕ) * z ^ n) =
      z * (1 + χ 5 * z ^ 4) * (1 + χ 7 * z ^ 6) * (1 + χ 13 * z ^ 12) := by
  have hu : units24 ⊆ range 24 := by unfold units24; decide
  have hall : ∀ n : Fin 24, n.val.Coprime 24 → n.val ∈ units24 := by
    unfold units24
    decide
  have hsmall : (∑ n ∈ units24, χ (n : ℕ) * z ^ n) =
      (∑ n ∈ range 24, χ (n : ℕ) * z ^ n) := by
    apply sum_subset hu
    intro n hn hnot
    have hnon : ¬ IsUnit (n : ZMod 24) := fun h =>
      hnot (hall ⟨n, mem_range.mp hn⟩ ((ZMod.isUnit_iff_coprime n 24).mp h))
    rw [MulChar.map_nonunit χ hnon, zero_mul]
  have h11 : χ 11 = χ 5 * χ 7 := by rw [← map_mul]; rfl
  have h17 : χ 17 = χ 5 * χ 13 := by rw [← map_mul]; rfl
  have h19 : χ 19 = χ 7 * χ 13 := by rw [← map_mul]; rfl
  have h23 : χ 23 = χ 11 * χ 13 := by rw [← map_mul]; rfl
  rw [← hsmall]
  norm_num [units24, h11, h17, h19, h23]
  ring

theorem sign (χ : Char24) (a : ZMod 24) (ha : a * a = 1) :
    χ a = 1 ∨ χ a = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq, ← map_mul, ha, map_one]

theorem negative_factor (χ : Char24) (hχ : χ ≠ 1) :
    χ 5 = -1 ∨ χ 7 = -1 ∨ χ 13 = -1 := by
  have hs : (∑ n ∈ range 24, χ (n : ℕ)) = ∑ a : ZMod 24, χ a := by
    refine sum_bij (i := fun n _ => (n : ZMod 24)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb heq
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),
        ZMod.val_natCast_of_lt (mem_range.mp hb)] using congrArg ZMod.val heq
    · exact fun b _ => ⟨b.val, mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
  have hf := factorization χ 1
  by_contra! h
  have h5 := (sign χ 5 rfl).resolve_right h.1
  have h7 := (sign χ 7 rfl).resolve_right h.2.1
  have h13 := (sign χ 13 rfl).resolve_right h.2.2
  norm_num [hs, MulChar.sum_eq_zero_of_ne_one hχ, h5, h7, h13] at hf

private def factor (χ : Char24) (a : ZMod 24) (k : ℕ) (z : ℝ) : ℝ :=
  1 + (χ a).re * z^k

private theorem factor_cast (χ : Char24) (a : ZMod 24) (k : ℕ) (z : ℝ)
    (ha : a * a = 1) :
    (factor χ a k z : ℂ) = 1 + χ a * (z : ℂ)^k := by
  rcases sign χ a ha with h|h <;> simp [factor,h]

private theorem factor_bounds (χ : Char24) (a : ZMod 24) (k : ℕ) (z : ℝ)
    (ha : a * a = 1) (hk : k ≠ 0) (h0 : 0 < z) (h1 : z < 1) :
    0 < factor χ a k z ∧ factor χ a k z ≤ 2 := by
  have hlt := pow_lt_one₀ h0.le h1 hk
  have hp := pow_pos h0 k
  rcases sign χ a ha with h|h <;> simp only [factor,h,Complex.one_re,Complex.neg_re] <;>
    constructor <;> linarith

private theorem factor_le (χ : Char24) (a : ZMod 24) (k : ℕ) (z : ℝ)
    (ha : χ a = -1) (hk : k ≤ 24) (h0 : 0 < z) (h1 : z < 1) :
    factor χ a k z ≤ 1 - z ^ 24 := by
  have hpow : z^24 ≤ z^k := pow_le_pow_of_le_one h0.le h1.le hk
  simp only [factor, ha, Complex.neg_re, Complex.one_re]
  linarith

private theorem kernel_eq (χ : Char24) (t : ℝ) :
    let z := Real.exp (-t)
    kernel χ t = ((z * factor χ 5 4 z * factor χ 7 6 z * factor χ 13 12 z /
      (1-z^24) : ℝ) : ℂ) := by
  intro z
  rw [kernel, factorization]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
    Complex.ofReal_one, factor_cast χ 5 4 _ rfl, factor_cast χ 7 6 _ rfl,
    factor_cast χ 13 12 _ rfl, z]

/-- The kernel is real, including at arguments where the denominator vanishes. -/
theorem kernel_real (χ : Char24) (t : ℝ) :
    ((kernel χ t).re : ℂ) = kernel χ t := by
  rw [kernel_eq χ t, Complex.ofReal_re]

theorem kernel_bounds (χ : Char24) (hχ : χ ≠ 1) {t : ℝ} (ht : 0 < t) :
    0 < (kernel χ t).re ∧ ‖kernel χ t‖ ≤ 4 * Real.exp (-t) := by
  let z := Real.exp (-t)
  have h0 : 0 < z := Real.exp_pos _
  have h1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - z^24 := sub_pos.mpr (pow_lt_one₀ h0.le h1 (by decide))
  have h := kernel_eq χ t
  obtain ⟨p5,b5⟩ := factor_bounds χ 5 4 z rfl (by decide) h0 h1
  obtain ⟨p7,b7⟩ := factor_bounds χ 7 6 z rfl (by decide) h0 h1
  obtain ⟨p13,b13⟩ := factor_bounds χ 13 12 z rfl (by decide) h0 h1
  have hp : 0 < z * factor χ 5 4 z * factor χ 7 6 z * factor χ 13 12 z /
      (1-z^24) := by positivity
  rw [h, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  refine ⟨hp, (div_le_iff₀ hden).mpr ?_⟩
  change _ ≤ 4 * z * (1 - z^24)
  rcases negative_factor χ hχ with h5 | h7 | h13
  · have h5' := factor_le χ _ 4 z h5 (by decide) h0 h1
    calc
      _ ≤ z * (1 - z^24) * 2 * 2 := by gcongr
      _ = _ := by ring
  · have h7' := factor_le χ _ 6 z h7 (by decide) h0 h1
    calc
      _ ≤ z * 2 * (1 - z^24) * 2 := by gcongr
      _ = _ := by ring
  · have h13' := factor_le χ _ 12 z h13 (by decide) h0 h1
    calc
      _ ≤ z * 2 * 2 * (1 - z^24) := by gcongr
      _ = _ := by ring

end Kernel24
end

#print axioms Kernel24.factorization
#print axioms Kernel24.kernel_real
#print axioms Kernel24.kernel_bounds
